import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.ModTwoClasses

/-!
# The square of a cochain modulo two

A proof of the library squares a cochain modulo two of degree `n` by a sum over the sets of four
vertices that two faces of a simplex do not share.  This is the product of the cochain with itself
for Steenrod's cup product of index `n - 2`.
-/

open AlgebraicTopology Canon.ModTwoCochain

namespace Published3.Links.ModTwoSquare

open ModTwoClasses

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- **The square of a cochain modulo two** of degree `n ≥ 2` is its official cup-`(n - 2)` product
with itself, read on the singular simplicial set.  In the degrees `0` and `1`, where there is no
such product, the square is zero, by `Published3.Links.ModTwoClasses.square_eq_zero_of_lt`. -/
theorem cochainEquiv_square (hn : 2 ≤ n) (f : Cochain X n) :
    cochainEquiv X (n + 2) (square f) =
      cochainCupI (n - 2) n n (n + 2) (cochainEquiv X n f) (cochainEquiv X n f) :=
  (cochainEquiv X (n + 2)).symm.injective <|
    ((cochainEquiv X (n + 2)).symm_apply_apply (square f)).trans <|
      cupOmitting_toOtherCochain (i := n - 2) (by omega) (cochainEquiv X n f) (cochainEquiv X n f)

end Published3.Links.ModTwoSquare
