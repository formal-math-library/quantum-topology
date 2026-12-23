import Canon.InfinityCat.UnitAdjointValue
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# Maps of stacks with perfect direct images

A map of stacks has perfect direct images if every perfect complex on its source has a direct image
on its target and this is a perfect complex.  The direct image of the structure sheaf is one of
them.

## Main definitions and results

* `FurtherTheorems.PerfectStacks.PerfectDirectImages f`
* `FurtherTheorems.PerfectStacks.exists_isDualisable_structureSheaf`
* `FurtherTheorems.PerfectStacks.PerfectDirectImages.exists_isUnitAdjointValue`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- Every perfect complex on `X` has a direct image under `f` that is a perfect complex. -/
def PerfectDirectImages (f : X ⟶ Y) : Prop :=
  ∀ M, IsDualisable (qcProj X) M → ∃ N, IsDualisable (qcProj Y) N ∧
    IsRightAdjointValueAt (fibreMap (qcPullback f) (qcPullback_proj f) (NFin.pt.{u + 1} 1)) M N

variable (X) in
/-- The structure sheaf is a perfect complex. -/
theorem exists_isDualisable_structureSheaf : ∃ O : (QC X : SSet.{u + 1}) _⦋0⦌,
    IsUnitVertex (qcProj X) O.1 ∧ IsDualisable (qcProj X) O := by
  have hO : IsUnitVertex (qcProj X) (SimplicialModuleTuple.freeSheaf PUnit.{u + 1} X).1 :=
    SimplicialModuleTuple.isUnitVertex_freeSheaves X
  have hq := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) X
  exact ⟨_, hO, Operators.isDualisable_of_isUnitObject (C := ⟨_, qcProj X, hq⟩)
    (hO.isUnitObject hq)⟩

/-- If direct images of perfect complexes are perfect, so is that of the structure sheaf. -/
theorem PerfectDirectImages.exists_isUnitAdjointValue {f : X ⟶ Y} (h : PerfectDirectImages f) :
    ∃ P, IsUnitAdjointValue (qcPullback f) (qcPullback_proj f) P ∧ IsDualisable (qcProj Y) P :=
  have ⟨O, hO, hO'⟩ := exists_isDualisable_structureSheaf X
  have ⟨P, hP, hP'⟩ := h O hO'
  ⟨P, ⟨O, hO, hP'⟩, hP⟩

end FurtherTheorems.PerfectStacks
