"""Checks colourings.txt (Python standard library). A line is: k, period m, M, colours of 0,...,m-1.
M is the number of pairs (a,d) of residues with a, a+d, ..., a+(k-1)d of one colour.
1. bit operations on rotated bit strings, all colourings; 2. direct loop over all pairs for m < 2000; 3. for M = m the formula with Legendre symbols;
4. direct count in {1,...,n} against the bound of Theorem 1."""
import re
from fractions import Fraction
def bits(k,m,s):
    F=(1<<m)-1; X=sum(1<<i for i,c in enumerate(s) if c=='1'); M=0
    for d in range(m):
        for Y in (X,F^X):
            Z=F
            for i in range(k): t=i*d%m; Z&=(Y>>t|Y<<(m-t))&F
            M+=bin(Z).count('1')
    return M
def direct(k,m,s): return sum(all(s[(a+i*d)%m]==s[a] for i in range(1,k)) for d in range(m) for a in range(m))
def count(k,n,c): return sum(all(c[a+i*d]==c[a] for i in range(1,k)) for d in range(1,(n-1)//(k-1)+1) for a in range(1,n-(k-1)*d+1))
for l in open('colourings.txt'):
    k,m,M,s=l.split(); k,m,M=int(k),int(m),int(M); assert len(s)==m and set(s)=={'0','1'} and bits(k,m,s)==M
    if m<2000: assert direct(k,m,s)==M
    txt=''
    if M==m:
        z,p={44:(4,11),226:(2,113),1642:(2,821),5158:(2,2579)}[m]; sg=[(1,-1),(1,-1,-1,1)][z==4]; leg=lambda x: 1 if pow(x,(p-1)//2,p)==1 else -1
        v=[sg[x%z]*leg(x) for x in range(m) if x%p]; w=[1 if s[x]=='1' else -1 for x in range(m) if x%p]
        assert v==w or v==[-x for x in w]; txt='; given by the formula'
    n=700; c=[None]+[s[x%m] for x in range(1,n+1)]; q=count(k,n,c); assert 2*(k-1)*m*m*q<=M*(n+k*m)**2
    print(f'k={k} m={m}: M={M}, proportion at most {Fraction(M,m*m)} = 1/{m*m/M:.3f}, delta_{k} <= {Fraction(M,2*(k-1)*m*m)}{txt}; {q} one-coloured progressions up to n={n}')
# control: one changed colour must be noticed
k,m,M,s=open('colourings.txt').readline().split(); s=s[:7]+('1' if s[7]=='0' else '0')+s[8:]; assert bits(int(k),int(m),s)>int(M); print('control ok: ALL CHECKS PASSED')
