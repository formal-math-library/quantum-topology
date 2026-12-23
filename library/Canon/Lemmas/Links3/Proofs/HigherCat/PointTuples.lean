/-
Tuples of strings in the proofs on the Morita 3-category.
-/
import Canon.Lemmas.Links3.Proofs.SegalSpace.GammaObject
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.StringTuples

/-!
# Tuples of strings

In the proofs on the Morita 3-category the strings on `m` points are compared with the iterated
fibre product, over the strings on no point, of those on one point. This fibre product maps to the
power of the strings on one point, by a weak equivalence where the proofs use it, and the composite
is the official Segal map. So the one comparison is a weak equivalence exactly when the other is.

## Main results

* `Published3.Links.PointTuples.tupleMap_comp_tuplePower`
* `Published3.Links.PointTuples.isWeakEquivalence_tupleMap_iff`
-/

open CategoryTheory Limits Opposite Simplicial HigherCat.Bridge
open Canon Canon.MultiSimplicialSpace Canon.TensorMoritaDiagram

namespace Published3.Links.PointTuples

variable (a : ℕ) (c : SimplexCategory) (X : Canon.GammaSpace.{0} 3) (m b : ℕ)

/-- The multi-index of the strings of length `b` on `[a]`. -/
abbrev stringIndex : (Canon.MultiSimplex 3)ᵒᵖ :=
  op ((directionFunctor 1 ![⦋a⦌, ⦋0⦌, c]).obj ⦋b⦌)

/-- A map of finite pointed sets alone acts on the strings as on the levels of the diagram. -/
theorem directionFamily_map {m m' : ℕ} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m') :
    ((X.directionFamily 1).map (pointsIndex g a c)).app (op ⦋b⦌) =
      (X.levelMap g).app (stringIndex a c b) := by
  have h : firstIndexMap (𝟙 (⦋a⦌ : SimplexCategory)) c = 𝟙 _ := by
    funext i
    fin_cases i <;> rfl
  have e : (X.directionFamily 1).map (pointsIndex g a c) =
      ((X.levels ⋙ directions 1).map g).app (op ![⦋a⦌, ⦋0⦌, c]) := by
    refine (congrArg (fun u => ((X.levels ⋙ directions 1).map g).app (op ![⦋a⦌, ⦋0⦌, c]) ≫
      ((X.levels ⋙ directions 1).obj _).map u) (congrArg Quiver.Hom.op h)).trans ?_
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  exact congrArg (fun t => t.app (op ⦋b⦌)) e

/-- **The comparison with the iterated fibre product**, followed by the map to the power, is the
official Segal map. -/
theorem tupleMap_comp_tuplePower :
    (tupleMap a c X m).1.app (op ⦋b⦌) ≫ tuplePower a c X m b =
      (GammaObject.segalMap (ofGammaSpace X) m).app (stringIndex a c b) ≫
        piComparison ((evaluation _ _).obj (stringIndex a c b))
          (fun _ : Fin m => (ofGammaSpace X).obj (1 : ℕ)) :=
  (tupleMap_tuplePower a c m b).trans
    ((congrArg Pi.lift (funext fun _ => directionFamily_map a c X b _)).trans
      (GammaObject.segalMap_app_comp X m (stringIndex a c b)).2.symm)

/-- In the fibrant diagrams of the proofs the comparison with the iterated fibre product is a weak
equivalence exactly when the official Segal map is. -/
theorem isWeakEquivalence_tupleMap_iff (hX : IsInjectivelyFibrant X) {P : TensorMoritaDiagram}
    {η : P.stringSpace ⟶ X} (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (hη : IsLevelwiseWeakEquivalence η) :
    IsWeakEquivalence ((tupleMap a c X m).1.app (op ⦋b⦌)) ↔
      IsWeakEquivalence ((GammaObject.segalMap (ofGammaSpace X) m).app (stringIndex a c b)) := by
  have h1 := (GammaObject.segalMap_app_comp X m (stringIndex a c b)).1
  exact (IsWeakEquivalence.comp_iff_left
    (isWeakEquivalence_tuplePower a c hX hs h hη m b)).symm.trans
      ((iff_of_eq (congrArg IsWeakEquivalence (tupleMap_comp_tuplePower a c X m b))).trans
        (IsWeakEquivalence.comp_iff_left (@IsWeakEquivalence.of_isIso _ _ _ h1)))

end Published3.Links.PointTuples
