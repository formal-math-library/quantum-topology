import Canon.HigherCat.LaxArrow

/-!
# The square of an arrow tensored with an arrow

The lax Gray tensor product of an arrow `x ⟶ y` with an arrow is a square filled by a 2-cell. Its
side `0`, the source of the 2-cell, is the arrow over `x` followed by the edge at the end `1`; its
side `1` is the edge at the end `0` followed by the arrow over `y`.

## Main definitions

* `HigherCat.BasedComplex.laxSquare`: the 2-cell.
* `HigherCat.BasedComplex.laxSide j`: its side `j`, a chain of two arrows.

## Main results

* `HigherCat.BasedComplex.map_squareSide_comp_laxSquare`: the sides of the 2-cell.
* `HigherCat.BasedComplex.laxSide_object`, `HigherCat.BasedComplex.laxSide_edge`: the two arrows of
  a side.
-/

universe u

open CategoryTheory Simplicial
open HigherCat.NUpleSimplicialSpace

namespace HigherCat

namespace BasedComplex

/-- The multi-index `(1, 0)`. -/
def arrowIndex : Fin 2 → SimplexCategory := fun i => if i = 0 then ⦋1⦌ else ⦋0⦌

/-- The multi-index `(1, 1, 0)`. -/
def squareIndex : Fin 3 → SimplexCategory := fun i => if i = 2 then ⦋0⦌ else ⦋1⦌

/-- The multi-index `(2, 0, 0)`. -/
def chainIndex : Fin 3 → SimplexCategory := fun i => if i = 0 then ⦋2⦌ else ⦋0⦌

/-- The source, for `j = 0`, and the target of a 2-cell. -/
def squareSide (j : Fin 2) : (appendZero 2).obj arrowIndex ⟶ squareIndex
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.const ⦋0⦌ ⦋1⦌ j
  | 2 => 𝟙 ⦋0⦌

/-- An arrow of a chain of two. -/
def chainArrow (θ : ⦋1⦌ ⟶ ⦋2⦌) : (appendZero 2).obj arrowIndex ⟶ chainIndex
  | 0 => θ
  | 1 => 𝟙 ⦋0⦌
  | 2 => 𝟙 ⦋0⦌

/-- The object `j` of an arrow. -/
def arrowObject (j : Fin 2) : zeroIndex 2 ⟶ arrowIndex
  | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ j
  | 1 => 𝟙 ⦋0⦌

/-- The coefficients of the 2-cell of the square. -/
def laxSquareCoeff : ((pasting 3).obj squareIndex).cell →
    (withArrow.obj ((pasting 3).obj ((appendZero 2).obj arrowIndex))).cell → ℤ :=
  fun (x : Fin 2 ⊕ Fin 1 × (Fin 2 ⊕ Fin 1 × (Fin 1 ⊕ Fin 0 × Unit)))
      (p : (Fin 2 ⊕ Fin 1 × (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × Unit))) × Fin 3) =>
    match x, p with
    | Sum.inl 0, (Sum.inl 0, 0) => 1
    | Sum.inl 1, (Sum.inl 1, 1) => 1
    | Sum.inr (_, Sum.inl 0), (Sum.inl 0, 2) => 1
    | Sum.inr (_, Sum.inl 0), (Sum.inr _, 1) => 1
    | Sum.inr (_, Sum.inl 1), (Sum.inr _, 0) => 1
    | Sum.inr (_, Sum.inl 1), (Sum.inl 1, 2) => 1
    | Sum.inr (_, Sum.inr _), (Sum.inr _, 2) => 1
    | _, _ => 0

/-- The 2-cell of the square. -/
def laxSquare : (pasting 3).obj squareIndex ⟶
    withArrow.obj ((pasting 3).obj ((appendZero 2).obj arrowIndex)) := Hom.mk
  (mat := Matrix.of laxSquareCoeff)
  (nonneg := by
    change ∀ a b, 0 ≤ laxSquareCoeff a b
    decide +kernel)
  (dim_eq := by
    change ∀ a b, laxSquareCoeff a b ≠ 0 → _
    decide +kernel)
  (bdry_comm := by decide +kernel)
  (sum_eq_one := by decide +kernel)

/-- The coefficients of the side `j` of the square. -/
def laxSideCoeff (j : Fin 2) : ((pasting 3).obj chainIndex).cell →
    (withArrow.obj ((pasting 3).obj ((appendZero 2).obj arrowIndex))).cell → ℤ :=
  fun (x : Fin 3 ⊕ Fin 2 × (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × Unit)))
      (p : (Fin 2 ⊕ Fin 1 × (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × Unit))) × Fin 3) =>
    match j, x, p with
    | _, Sum.inl 0, (Sum.inl 0, 0) => 1
    | 0, Sum.inl 1, (Sum.inl 0, 1) => 1
    | 1, Sum.inl 1, (Sum.inl 1, 0) => 1
    | _, Sum.inl 2, (Sum.inl 1, 1) => 1
    | 0, Sum.inr (0, _), (Sum.inl 0, 2) => 1
    | 0, Sum.inr (1, _), (Sum.inr _, 1) => 1
    | 1, Sum.inr (0, _), (Sum.inr _, 0) => 1
    | 1, Sum.inr (1, _), (Sum.inl 1, 2) => 1
    | _, _, _ => 0

/-- The side `j` of the square, a chain of two arrows. -/
def laxSide (j : Fin 2) : (pasting 3).obj chainIndex ⟶
    withArrow.obj ((pasting 3).obj ((appendZero 2).obj arrowIndex)) := Hom.mk
  (mat := Matrix.of (laxSideCoeff j))
  (nonneg := by
    change ∀ a b, 0 ≤ laxSideCoeff j a b
    revert j
    decide +kernel)
  (dim_eq := by
    change ∀ a b, laxSideCoeff j a b ≠ 0 → _
    revert j
    decide +kernel)
  (bdry_comm := by
    revert j
    decide +kernel)
  (sum_eq_one := by
    revert j
    decide +kernel)

/-- The coefficients of the arrow over an object. -/
def laxObjectCoeff : ((pasting 3).obj ((appendZero 2).obj arrowIndex)).cell →
    (withArrow.obj ((pasting 3).obj ((appendZero 2).obj (zeroIndex 2)))).cell → ℤ :=
  fun (x : Fin 2 ⊕ Fin 1 × (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × Unit)))
      (p : (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × Unit))) × Fin 3) =>
    if p.2 = Sum.elim Fin.castSucc (fun _ => 2) x then 1 else 0

/-- The arrow over an object. -/
def laxObject : (pasting 3).obj ((appendZero 2).obj arrowIndex) ⟶
    withArrow.obj ((pasting 3).obj ((appendZero 2).obj (zeroIndex 2))) := Hom.mk
  (mat := Matrix.of laxObjectCoeff)
  (nonneg := by
    change ∀ a b, 0 ≤ laxObjectCoeff a b
    decide +kernel)
  (dim_eq := by
    change ∀ a b, laxObjectCoeff a b ≠ 0 → _
    decide +kernel)
  (bdry_comm := by decide +kernel)
  (sum_eq_one := by decide +kernel)

/-- The source and the target of the 2-cell are the composites of the two arrows of a side. -/
theorem map_squareSide_comp_laxSquare (j : Fin 2) : (pasting 3).map (squareSide j) ≫ laxSquare =
    (pasting 3).map (chainArrow (SimplexCategory.δ 1)) ≫ laxSide j := by
  refine hom_ext ?_
  revert j
  decide +kernel

/-- One arrow of the side `j`, the first for `j = 0` and the last for `j = 1`, is the arrow over
the object `j`. -/
theorem laxSide_object (j : Fin 2) :
    (pasting 3).map (chainArrow (SimplexCategory.δ (if j = 0 then 2 else 0))) ≫ laxSide j =
      laxObject ≫ withArrow.map ((pasting 3).map ((appendZero 2).map (arrowObject j))) := by
  refine hom_ext ?_
  revert j
  decide +kernel

/-- The other arrow of the side `j` is the edge at the end `1 - j`. -/
theorem laxSide_edge (j : Fin 2) :
    (pasting 3).map (chainArrow (SimplexCategory.δ (if j = 0 then 0 else 2))) ≫ laxSide j =
      (pasting 3).map (𝟙 _) ≫ (endInclusion j.rev).app _ := by
  refine hom_ext ?_
  revert j
  decide +kernel

end BasedComplex

end HigherCat
