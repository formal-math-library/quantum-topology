import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.IntegralTransform.Surface.Families

/-!
# The simplicial directions act on pieces by weak equivalences

The singular map of the map of pieces along a map of extended simplices is a weak homotopy
equivalence, so a simplex of a level of the bordism category is a diagram of spaces that is
constant up to weak equivalence in the directions of the simplex.

## Main results

* `IntegralTransform.Surface.isWeakEquivalence_pieceMap`
-/

open CategoryTheory HigherBord

noncomputable section

namespace IntegralTransform.Surface

variable {n m l l' : ℕ} {K : Fin 1 → ℕ}

/-- The singular map of the map of pieces along a map of extended simplices is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_pieceMap (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {i j : Fin (K 0 + 1)} (h : i ≤ j) (f : Fin (l' + 1) → Fin (l + 1))
    (φ : C(↥(piece (p.spatial f) S i j), ↥(piece p S i j)))
    (hφ : ∀ x, (φ x).1 = TotalInf.map f x.1) :
    HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)) :=
  CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _
    (isHomotopyEquiv_pieceMap p S h f φ hφ)

end IntegralTransform.Surface
