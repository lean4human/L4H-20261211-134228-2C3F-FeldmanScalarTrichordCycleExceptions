# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is nine-tone equal temperament unique in admitting only zigzag trichord cycles?

## Original statement

    Determine whether nine-tone equal temperament is the only equal temperament that admits trichord cycles but has no scalar trichord cycle. Equivalently, is it true that for every $n\ge 6$, the condition that there exists a trichord cycle and that no trichord cycle is scalar holds if and only if $n=9$?

## Source or original work

    David Victor Feldman, The Missing Zigzag: Cycles of Semitone Trichords and a Conservation Law in Equal Temperament (2026). Section Thirteen, Open Problem Thirteen dot Two, second clause, page twenty.

## Definitions and assumptions

    Let $n$ be an integer with $n\ge 6$. In $n$-tone equal temperament the pitch classes form $\mathbb Z/n\mathbb Z$. For each integer $k$ with $2\le k\le n-2$, let $T_k$ be the translation class of the unordered set $\{0,1,k\}$. Translations add a common pitch class to the three notes. The equivalence relation uses translations alone.
    
    A trichord cycle is a cyclic word $c_0,\ldots,c_{m-1}$ of pitch classes with $m=n-3$. Pitch classes may recur in the word. For every position $i$ modulo $m$, the window $\{c_i,c_{i+1},c_{i+2}\}$ is a three-element set in one of the classes $T_k$. Each class $T_k$ occurs at exactly one position.
    
    The chromatic window is the one in class $T_2$. A trichord cycle is scalar if the ordered triple in that window is $(t,t+1,t+2)$ or $(t+2,t+1,t)$ for a pitch class $t$. All other trichord cycles are zigzag.
