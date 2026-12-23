import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Cohomology
import Canon.Lemmas.FurtherNotions.StableMap.AxesChart
import Canon.Lemmas.FurtherNotions.StableMap.Genus

/-!
# Isomorphisms onto the projective line

The source of an isomorphism onto the complex projective line is a connected smooth curve of genus
zero, and it has no other automorphism over the line than the identity.

## Main results

* `FurtherNotions.StableMap.connectedSpace_of_isIso`, `FurtherNotions.StableMap.hasAxesChart_of_isIso`
* `FurtherNotions.StableMap.finrank_cohomology_of_isIso`
* `FurtherNotions.StableMap.finite_automorphisms_of_mono`
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe w u

namespace FurtherNotions.StableMap

/-- A monomorphism has no automorphism over its target but the identity. -/
theorem finite_automorphisms_of_mono {C S : Scheme.{u}} (φ : C ⟶ S) [Mono φ] :
    Finite {e : C ≅ C // e.hom ≫ φ = φ} :=
  have : Subsingleton {e : C ≅ C // e.hom ≫ φ = φ} :=
    ⟨fun a b => Subtype.ext (Iso.ext ((cancel_mono φ).1 (a.2.trans b.2.symm)))⟩
  inferInstance

variable {C : Scheme.{0}} (φ : C ⟶ (projectiveLine ℂ).left) [IsIso φ]

include φ in
/-- A scheme isomorphic to the projective line is connected. -/
theorem connectedSpace_of_isIso : ConnectedSpace C :=
  have := (projectiveLine.isSmoothProjectiveCurve_hom ℂ).connectedSpace
  (asIso φ).schemeIsoToHomeo.symm.surjective.connectedSpace
    (asIso φ).schemeIsoToHomeo.symm.continuous

/-- A scheme isomorphic to the projective line has étale charts to the union of the axes. -/
theorem hasAxesChart_of_isIso (x : C) : HasAxesChart (φ ≫ (projectiveLine ℂ).hom) x := by
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  have := HasAxesChart.map (p := φ ≫ (projectiveLine ℂ).hom) (inv φ) (y := φ x)
    (by rw [IsIso.inv_hom_id_assoc]; exact hasAxesChart_of_smooth _ _)
  rwa [← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at this

/-- A scheme isomorphic to the projective line has genus zero. -/
theorem finrank_cohomology_of_isIso [HasDerivedCategory.{1} C.Modules]
    [HasDerivedCategory.{w} (ModuleCat.{0} ℂ)] :
    Module.finrank ℂ (cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
      (SheafOfModules.unit C.ringCatSheaf) 1) = 0 := by
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  let : HasDerivedCategory.{1} (projectiveLine ℂ).left.Modules := HasDerivedCategory.standard _
  have := projectiveLine.subsingleton_cohomology_one_unit ℂ
  exact (finrank_cohomology_of_iso (projectiveLine ℂ).hom (asIso φ) 1).trans
    Module.finrank_zero_of_subsingleton

end FurtherNotions.StableMap
