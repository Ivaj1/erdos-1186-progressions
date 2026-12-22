import Mathlib

/-! # Upper bounds for the density of one-coloured `k`-term progressions (Erdős Problem 1186)

`monoCount`, `minMonoCount` and `δ` are copied from Formal Conjectures. -/

open Filter Finset

namespace Erdos1186

/-- number of one-coloured `k`-term progressions `a, a+d, …` in `{1,…,n}` under the colouring `c` -/
def monoCount (k n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1).card

/-- the least number of one-coloured `k`-term progressions -/
noncomputable def minMonoCount (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m}

/-- the constant of Problem 1186 -/
noncomputable def δ (k : ℕ) : ℝ :=
  atTop.liminf (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2)

/-! ### Counting lattice points in a triangle -/

lemma tri_sum (K : ℕ) : ∀ Y u : ℕ, 2 * K * ∑ y ∈ range Y, (u - K * y) ≤ (u + K) ^ 2 := by
  intro Y
  induction Y with
  | zero => intro u; simp
  | succ Y ih =>
    intro u
    rw [sum_range_succ']
    have e : ∀ y, u - K * (y + 1) = (u - K) - K * y := by
      intro y; rw [Nat.mul_succ, Nat.sub_sub, Nat.add_comm]
    simp only [e, Nat.mul_zero, Nat.sub_zero]
    by_cases h : K ≤ u
    · have := ih (u - K)
      rw [Nat.sub_add_cancel h] at this
      nlinarith
    · have h0 : u - K = 0 := by omega
      simp only [h0, Nat.zero_sub, sum_const_zero, Nat.zero_add]
      nlinarith

lemma tri_card (K N : ℕ) :
    2 * K * ((range (N + 1) ×ˢ range (N + 1)).filter fun p : ℕ × ℕ => p.1 + K * p.2 ≤ N).card ≤ (N + 1 + K) ^ 2 := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (tri_sum K (N + 1) (N + 1))
  rw [card_filter, sum_product_right]
  apply sum_le_sum
  intro y _
  rw [← card_filter]
  calc _ ≤ (range (N + 1 - K * y)).card := by
        apply card_le_card
        intro x hx
        have := (mem_filter.1 hx).2
        rw [mem_range]
        simp only at this
        omega
    _ = _ := card_range _

/-! ### Periodic colourings -/

/-- residue pairs of one-coloured progressions of a colouring with period `m` -/
def Q (k m : ℕ) (c : ℕ → Bool) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter fun p => ∀ i < k, c (p.1 + i * p.2) = c p.1

lemma per_mod {m : ℕ} {c : ℕ → Bool} (hc : ∀ x, c (x % m) = c x) {x y : ℕ} (h : x % m = y % m) : c x = c y := by
  rw [← hc x, h, hc y]

lemma monoCount_le {k m : ℕ} (hm : 0 < m) {c : ℕ → Bool} (hc : ∀ x, c (x % m) = c x) (n : ℕ) :
    2 * (k - 1) * monoCount k n c ≤ (Q k m c).card * (n / m + 1 + (k - 1)) ^ 2 := by
  classical
  set T := (range (n / m + 1) ×ˢ range (n / m + 1)).filter fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ n / m with hT
  have h1 : monoCount k n c ≤ (Q k m c ×ˢ T).card := by
    unfold monoCount
    apply card_le_card_of_injOn (fun p => ((p.1 % m, p.2 % m), (p.1 / m, p.2 / m)))
    · rintro ⟨a, d⟩ hp
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨⟨ha, ha'⟩, ⟨hd, hd'⟩⟩, hle, hmono⟩ := hp
      simp only [coe_product, Set.mem_prod, mem_coe]
      constructor
      · refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hm), mem_range.2 (Nat.mod_lt _ hm)⟩, ?_⟩
        intro i hi
        have e1 : c (a % m + i * (d % m)) = c (a + i * d) := by
          apply per_mod hc
          simp [Nat.add_mod, Nat.mul_mod]
        rw [e1, hc a]; exact hmono i hi
      · have h2 : a / m + (k - 1) * (d / m) ≤ n / m := by
          rw [Nat.le_div_iff_mul_le hm]
          have := Nat.div_mul_le_self a m
          have h3 := Nat.mul_le_mul_left (k - 1) (Nat.div_mul_le_self d m)
          nlinarith
        refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, h2⟩
        · exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ha'))
        · exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hd'))
    · rintro ⟨a, d⟩ _ ⟨a', d'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      rw [Prod.mk.injEq]
      exact ⟨by rw [← Nat.div_add_mod a m, ← Nat.div_add_mod a' m, h1, h3],
        by rw [← Nat.div_add_mod d m, ← Nat.div_add_mod d' m, h2, h4]⟩
  rw [card_product] at h1
  have h2 := tri_card (k - 1) (n / m)
  calc 2 * (k - 1) * monoCount k n c ≤ 2 * (k - 1) * ((Q k m c).card * T.card) := Nat.mul_le_mul_left _ h1
    _ = (Q k m c).card * (2 * (k - 1) * T.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- **Theorem 1.** A colouring with period `m` whose one-coloured progressions fall into `M` residue pairs gives
`δ k ≤ M / (2 (k-1) m²)`. -/
theorem delta_le {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) {c : ℕ → Bool} (hc : ∀ x, c (x % m) = c x) :
    δ k ≤ (Q k m c).card / (2 * ((k : ℝ) - 1) * (m : ℝ) ^ 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set M : ℝ := ((Q k m c).card : ℝ) with hM
  set g : ℕ → ℝ := fun n => M / (2 * ((k : ℝ) - 1)) * (1 / (m : ℝ) + k * (1 / (n : ℝ))) ^ 2 with hg
  have hlim : Tendsto g atTop (nhds (M / (2 * ((k : ℝ) - 1)) * (1 / (m : ℝ) + k * 0) ^ 2)) := by
    apply Tendsto.const_mul
    apply Tendsto.pow
    exact tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
  have hval : M / (2 * ((k : ℝ) - 1)) * (1 / (m : ℝ) + k * 0) ^ 2 = M / (2 * ((k : ℝ) - 1) * (m : ℝ) ^ 2) := by
    field_simp; ring
  rw [hval] at hlim
  unfold δ
  rw [← hlim.liminf_eq]
  apply liminf_le_liminf
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : minMonoCount k n ≤ monoCount k n c := Nat.sInf_le ⟨c, rfl⟩
    have h2 := monoCount_le (k := k) hm hc n
    have h3 : (2 * ((k : ℝ) - 1)) * (monoCount k n c : ℝ) ≤ M * ((n : ℝ) / m + k) ^ 2 := by
      have h4 : (((2 * (k - 1) * monoCount k n c : ℕ)) : ℝ) ≤ ((Q k m c).card * (n / m + 1 + (k - 1)) ^ 2 : ℕ) := by
        exact_mod_cast h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at h4
      refine h4.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h5 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := Nat.cast_div_le
      have h6 : (0 : ℝ) ≤ ((n / m : ℕ) : ℝ) := by positivity
      apply pow_le_pow_left₀ (by linarith)
      linarith
    have h7 : (minMonoCount k n : ℝ) ≤ monoCount k n c := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), hg]
    have h8 : M / (2 * ((k : ℝ) - 1)) * (1 / (m : ℝ) + k * (1 / (n : ℝ))) ^ 2 * (n : ℝ) ^ 2
        = M * ((n : ℝ) / m + k) ^ 2 / (2 * ((k : ℝ) - 1)) := by
      field_simp
    rw [h8, le_div_iff₀ (by positivity)]
    calc (minMonoCount k n : ℝ) * (2 * ((k : ℝ) - 1)) ≤ (monoCount k n c : ℝ) * (2 * ((k : ℝ) - 1)) := by gcongr
      _ ≤ _ := by linarith
  · exact isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => by positivity)
  · exact hlim.isCoboundedUnder_ge

/-! ### Checking a colouring given by the bits of a number -/

/-- the colouring with period `m` whose colour at `x` is bit `x % m` of `X` -/
def col (m X : ℕ) (x : ℕ) : Bool := X.testBit (x % m)

/-- bit `a` of `rot m X s` is the colour of `a + s` -/
def rot (m X s : ℕ) : ℕ := (X >>> s) ||| (X <<< (m - s))

/-- bitwise and of the rotations by `i * d`, for `i < k` -/
def runs (m X d : ℕ) : ℕ → ℕ
  | 0 => 2 ^ m - 1
  | k + 1 => runs m X d k &&& rot m X (k * d % m)

/-- no one-coloured progression with difference `1 ≤ d < D` modulo `m` -/
def chk (k m X : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (d == 0 || (Nat.beq (runs m X d k) 0 && Nat.beq (runs m (2 ^ m - 1 - X) d k) 0)) && chk k m X d

lemma rot_bit {m X s a : ℕ} (hs : s < m) (ha : a < m) (h : X.testBit ((a + s) % m) = true) :
    (rot m X s).testBit a = true := by
  unfold rot
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hlt : a + s < m
  · left; rwa [Nat.mod_eq_of_lt hlt, Nat.add_comm] at h
  · right
    have e : (a + s) % m = a - (m - s) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, h⟩

lemma runs_bit {m X d a : ℕ} (hm : 0 < m) (ha : a < m) :
    ∀ k, (∀ i < k, X.testBit ((a + i * d) % m) = true) → (runs m X d k).testBit a = true := by
  intro k
  induction k with
  | zero => intro _; simp [runs, Nat.testBit_two_pow_sub_one, ha]
  | succ k ih =>
    intro h
    unfold runs
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨ih fun i hi => h i (by omega), rot_bit (Nat.mod_lt _ hm) ha ?_⟩
    rw [Nat.add_mod_mod]; exact h k (by omega)

lemma chk_sound {k m X : ℕ} : ∀ D, chk k m X D = true → ∀ d < D, d ≠ 0 →
    runs m X d k = 0 ∧ runs m (2 ^ m - 1 - X) d k = 0 := by
  intro D
  induction D with
  | zero => intro _ d hd; omega
  | succ D ih =>
    intro h d hd h0
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hlt | rfl
    · exact ih h.2 d hlt h0
    · rcases h.1 with h1 | h1
      · exact absurd h1 h0
      · exact ⟨Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2⟩

/-- **Theorem 2.** If the colouring given by the bits of `X` has no one-coloured `k`-term progression with difference
not divisible by `m`, then `δ k ≤ 1 / (2 (k-1) m)`. -/
theorem delta_le_of_chk {k m X : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hX : X < 2 ^ m) (h : chk k m X m = true) :
    δ k ≤ 1 / (2 * ((k : ℝ) - 1) * m) := by
  have hQ : (Q k m (col m X)).card ≤ m := by
    have : (Q k m (col m X)) ⊆ (range m).image fun a => (a, 0) := by
      rintro ⟨a, d⟩ hp
      obtain ⟨hp, hmono⟩ := mem_filter.1 hp
      obtain ⟨ha, hd⟩ := mem_product.1 hp
      simp only [mem_range] at ha hd
      have hd0 : d = 0 := by
        by_contra hd0
        obtain ⟨h1, h2⟩ := chk_sound m h d hd hd0
        simp only [col] at hmono
        cases hcol : X.testBit (a % m) with
        | true =>
          have := runs_bit (X := X) (d := d) hm ha k (fun i hi => (hmono i hi).trans hcol)
          rw [h1] at this; simp at this
        | false =>
          have := runs_bit (X := 2 ^ m - 1 - X) (d := d) hm ha k (fun i hi => by
            have e := (hmono i hi).trans hcol
            have e2 : 2 ^ m - 1 - X = 2 ^ m - (X + 1) := by omega
            rw [e2, Nat.testBit_two_pow_sub_succ hX]
            simp [e, Nat.mod_lt _ hm])
          rw [h2] at this; simp at this
      subst hd0
      exact mem_image.2 ⟨a, mem_range.2 ha, rfl⟩
    exact (card_le_card this).trans (card_image_le.trans (card_range m).le)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine (delta_le hk hm (c := col m X) (fun x => by simp [col])).trans ?_
  have : ((Q k m (col m X)).card : ℝ) ≤ m := by exact_mod_cast hQ
  calc _ ≤ (m : ℝ) / (2 * ((k : ℝ) - 1) * (m : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp

/-! ### The colourings -/

set_option maxRecDepth 100000

/-- colouring with period 44 without one-coloured 5-term progressions of difference not divisible by 44 -/
def X5 : ℕ := 0x210e8b7bc5d
theorem delta_five : δ 5 ≤ 1 / 352 := by
  have h := delta_le_of_chk (k := 5) (m := 44) (X := X5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- colouring with period 226 without one-coloured 6-term progressions of difference not divisible by 226 -/
def X6 : ℕ := 0x1e417b9f6e8e94cd68e8906217d850df423048b8b5994b8bb7cef413d
theorem delta_six : δ 6 ≤ 1 / 2260 := by
  have h := delta_le_of_chk (k := 6) (m := 226) (X := X6) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- colouring with period 1642 without one-coloured 8-term progressions of difference not divisible by 1642 -/
def X8 : ℕ := 0xd0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89c7502d09ae0589fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787eb56de6437be23b1c57e97b28fd3b022c98eb7be7cd33d9814eaf85b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee084f661254a07875d01ed91d968df5ef1b59a938236ae08414dd73a859
theorem delta_eight : δ 8 ≤ 1 / 22988 := by
  have h := delta_le_of_chk (k := 8) (m := 1642) (X := X8) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- colouring with period 5158 without one-coloured 9-term progressions of difference not divisible by 5158 -/
def X9 : ℕ := 0x3bf19a69cb7eb56985f83937d220956bee839bce51eafa3b00d656ef6228bf733d9d46fbe3db8d3e806b35dd197ef1f2cee5a236809715bab6747dcd51123278f1ab6920841f39d136db23d34588f19dc6ccbdf8da01a90aeb4a19b5b8e91af52fbd3621747c721fceefe0ba6a89f377f2b6922619a9258220c0605cf8f439473a63fd5037ea5c4fe68e6b107b4b08ead03fa3fadc5baa588cab47cf32436b8386b587075b0933cf8b54c4695768ed7f17f02d5c434b782359c59fc8e95fb02aff19738a70bc7ce8180c11069256619125b53fbb3e4559741fddcfe138f8ba11b2f7d2bd625c76b6614b5d4256016c7ef4cd8ee63c468b2f136db22e73e084125b563c7931222acef8b9b576a3a405b1169dcd3e3dfa62eeb35805f2c76f1f7d8ae6f33bf4511bdda9ac03717d5e29cf6705df5aa4112fb2707e865ab5fb4e59663f7081ccb2c6902952cf40f8d905bbed52822f8c8635c2a0b89fe5352213bae811984c572083848e582ff299445cd021c1a6234bb92fed1d48a931704655ddb9b0e1ca92dbef7c18c5d9249b85974ee1cc47266840e4bfcadea296bcc948e2dca15a08593bd17071bc062203e8b2aec19101a92dbb3ccadb4fbbe7f3f460e178d718b38055f902b476032e329df0969ee2a5f80b80a4748ab4ee6a970619b7928f8f294f1f149ed9860e956772d512e2501d01fa54779690fb94c74c06e2d409faa01cd18eb1e87062fcfe7ddf2db533cddb495808983754d17c044603d8e0e8bdc9a105a853b4712933d69457b53fd27021664e2338772e9a1d9249ba3183ef7db4953870d9dbbaa620e8c9512b8b7f49dd2c46583840b3a22994ff41a7121c104ea321988175dc844aca7f91d0543ac6131f4414ab7dda09b1f02f34a9409634d33811
theorem delta_nine : δ 9 ≤ 1 / 82528 := by
  have h := delta_le_of_chk (k := 9) (m := 5158) (X := X9) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Erdos1186

#print axioms Erdos1186.delta_le
#print axioms Erdos1186.delta_five
#print axioms Erdos1186.delta_six
#print axioms Erdos1186.delta_eight
#print axioms Erdos1186.delta_nine
