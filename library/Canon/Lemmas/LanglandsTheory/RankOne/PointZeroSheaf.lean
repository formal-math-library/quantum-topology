import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.PerfectExamples.ZeroStack
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit

/-!
# Zero objects among the sheaves on the point

The sheaves on the point have a zero object, and over a nontrivial ring it is not the unit.

## Main results

* `LanglandsTheory.RankOne.exists_isZeroVertex_point`: a zero sheaf on the point.
* `LanglandsTheory.RankOne.not_isZeroVertex_of_iso_structureSheaf`: the unit is not one.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaves on the point have a zero object, of value a module without generators. -/
theorem exists_isZeroVertex_point :
    ∃ z : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      IsZeroVertex (QCoh (point k) : SSet.{u + 1}) z := by
  let R := groundSemifree k
  have := quasicategory_sheaves (point k)
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    quasicategory_of_iso (moduleNerveIso R).symm
  obtain ⟨hA, hB, G, h₁, h₂⟩ := isEquivalence_pointValue_groundPoint (k := k)
  have hG : InfinityCat.IsEquivalence G := ⟨hB, hA, _, h₂.symm, h₁.symm⟩
  have : IsEmpty (zeroSemifree R).basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  exact ⟨_, hG.isZeroVertex_app
    (isZeroVertex_app_iso (moduleNerveIso R) (isZeroVertex_vertexOf_of_isEmpty (zeroSemifree R)))⟩

/-- The unit of the sheaves on the point is not a zero object. -/
theorem not_isZeroVertex_of_iso_structureSheaf [Nontrivial k]
    {z : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} (i : hoObj z ≅ hoObj (structureSheaf (point k))) :
    ¬ IsZeroVertex (QCoh (point k) : SSet.{u + 1}) z := fun hz => by
  have := quasicategory_sheaves (point k)
  have := quasicategory_moduleCategory (groundSemifree k)
  have hzero := isZero_hoObj ((isEquivalence_pointValue_groundPoint (k := k)).isZeroVertex_app hz)
  obtain ⟨j⟩ := ZeroOnPoint.map_iso (pointValue (rfl : (dgPoints.algebra (point k)).app _
    (groundPoint k) = algebraVertex (groundSemifree k))) ⟨i⟩
  let j' := j ≪≫ eqToIso (congrArg hoObj (pointValue_app_structureSheaf
    (rfl : (dgPoints.algebra (point k)).app _ (groundPoint k) = algebraVertex (groundSemifree k))))
  exact ZeroOnPoint.not_subsingleton_end_ground (k := k)
    ⟨(hzero.of_iso j'.symm).eq_of_src⟩

end LanglandsTheory.RankOne

end
