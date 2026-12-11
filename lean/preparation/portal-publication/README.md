# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Braun and Bruegge's facet bound for the odd-order candidate graphs

## Original statement

    For a finite simple connected graph $G$ with vertex set $[n]$, let $P_G=\operatorname{conv}\{\pm(e_i-e_j):\{i,j\}\in E(G)\}$ be its symmetric edge polytope, where $e_i$ denotes a standard basis vector in $\mathbb R^n$. Write $N(G)$ for the number of facets of $P_G$. Let $CB(a,b,c)$ be the graph made from three internally disjoint paths of lengths $a,b,c$ joining two common endpoints. Let $C_m$ denote the cycle of length $m$, and let $G\vee H$ denote the graph formed by identifying one vertex of each of the two graphs.
    
    For odd $n=2k-1\ge 10$, define the comparison count, as in Definition 3.3, by
    $$
    M(2k-1)=
    \begin{cases}
    N(C_{k+1}\vee C_{k-1}),& k\text{ even},\\
    N(C_k\vee C_k),& k\text{ odd}.
    \end{cases}
    $$
    
    Prove both of the following inequalities for every positive integer $k$ with $n=2k-1\ge 10$.
    $$
    \begin{aligned}
    N(CB(k-1,k-1,2))&\le M(2k-1) &&\text{if }k\text{ is even},\\
    N(CB(k,k-2,2))&\le M(2k-1) &&\text{if }k\text{ is odd}.
    \end{aligned}
    $$
    
    An equivalent arithmetic formulation follows from the exact counting identities in the paper. For positive integers $a\ge b\ge c$ of the same parity, set
    $$
    F(a,b,c)=\sum_{j=0}^{c}\binom cj\binom b{(b-c)/2+j}\binom a{(a-c)/2+j}.
    $$
    For odd $a\ge b\ge 3$, Corollary 4.7 gives
    $$
    N(CB(a,b,2))=2F(a,b,1)+abF(a-1,b-1,2).
    $$
    The cycle counts and their multiplicativity give
    $$
    M(2k-1)=
    \begin{cases}
    (k+1)(k-1)\binom{k}{k/2}\binom{k-2}{(k-2)/2},& k\text{ even},\\
    k^2\binom{k-1}{(k-1)/2}^{\,2},& k\text{ odd}.
    \end{cases}
    $$
    These identities yield the two binomial-sum inequalities formalized in the Lean target.

## Source or original work

    Benjamin Braun and Kaitlin Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, arXiv:2201.13303v4, July 2023. Section Five, page twenty, the paragraph beginning with Third after Conjecture Five dot Three.

## Definitions and assumptions

    The range is inherited from Conjecture 5.3 and Proposition 4.12 in the source. In the odd-order case $n=2k-1\ge 10$, equivalently $k\ge 6$. The even and odd cases of $k$ both give graphs with $n$ vertices and $n+1$ edges. All path lengths in the candidates are positive, with two odd lengths at least three and one even length two. The arguments of each occurrence of $F$ are in nonincreasing order, of the same parity, and positive. The inequalities must hold throughout this unbounded range.
