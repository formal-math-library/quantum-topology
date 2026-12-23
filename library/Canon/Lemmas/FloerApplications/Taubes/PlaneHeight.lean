/-
The height at the origin frames the normal operator of the hyperboloid plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneBorders

/-!
# The height at the origin of the plane

The normal operator of the plane in the hyperboloid is onto with a kernel of dimension one, and the
height at the origin frames it.  Its complex linear part is bijective, and the empty border frames
it.  So a framing of the first has one equation more than it has unknowns, and a framing of the
second equally many.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.isFraming_heightBorder`: the height at the origin.
* `FarFloer.Taubes.HyperboloidPlane.IsFraming.eq_add_one`, `IsFraming.eq_of_complex`: the numbers
  of equations and unknowns.
-/

open scoped Manifold ContDiff
open EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)
open SingularInstanton (Border)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The plane, as a family of one curve. -/
abbrev planeCurve (_ : Unit) : Parametrisation Space3 := plane

/-- The border that reads the height of a section at the origin of the plane. -/
abbrev heightBorder : Border (SectionAlong planeCurve) (FormAlong planeCurve) :=
  ⟨0, 1, Fin.elim0, fun η _ => (η () ((0 : ℂ) : OnePoint ℂ)).1, 0⟩

/-- A global coordinate of the plane. -/
theorem nonempty_planeChart_plane : Nonempty (PlaneChart plane) := by
  refine nonempty_planeChart (a := 0) (isCurve_plane.congr_structure ?_) (by simp [image_plane])
    fun p hp => ⟨_, _, Finset.mem_singleton.1 hp ▸ isEnd_plane⟩
  rintro q ⟨x, hx, rfl⟩
  obtain ⟨w, rfl⟩ := Hyperboloid.mem_interior_iff.1 hx
  exact (adaptedStructure_eq (discMap_two w)).symm

/-- The origin of the coordinate is the origin of the plane. -/
theorem point_zero (P : PlaneChart plane) : P.point 0 = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨w, hw⟩ := Hyperboloid.mem_interior_iff.1 (P.point_mem 0)
  have h : (plane.map (P.point 0)).2 = discMap 0 := congrArg Prod.snd (P.map_point 0)
  rw [← hw] at h ⊢
  exact congrArg _ (discMap_injective h)

theorem heightBorder_eq (P : PlaneChart plane) :
    heightBorder = originBorder (u := planeCurve) fun _ => P := by
  rw [originBorder, point_zero]

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphere_isManifold

/-- **The height at the origin frames the normal operator.** -/
theorem isFraming_heightBorder :
    heightBorder.IsFraming (normalOperator form adaptedStructure planeCurve 0)
      (normalSections form adaptedStructure planeCurve)
      (normalTargets form adaptedStructure planeCurve) (normalForms planeCurve) := by
  obtain ⟨P⟩ := nonempty_planeChart_plane
  rw [heightBorder_eq P]
  exact isFraming_originBorder_of_radial (fun _ => P) 0
    ⟨contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩, le_rfl, fun _ _ _ => rfl⟩ fun _ _ => rfl

variable {b : Border (SectionAlong planeCurve) (FormAlong planeCurve)}

/-- The framings of the normal operator have one equation more than unknowns. -/
theorem IsFraming.eq_add_one
    (hb : b.IsFraming (normalOperator form adaptedStructure planeCurve 0)
      (normalSections form adaptedStructure planeCurve)
      (normalTargets form adaptedStructure planeCurve) (normalForms planeCurve)) :
    b.n = b.m + 1 := by
  obtain ⟨P⟩ := nonempty_planeChart_plane
  have h := SingularInstanton.Border.IsFraming.index_eq (U0 := sectionSpace fun _ => P)
    (T0 := targetSpace fun _ => P) (isLinearMap_normalOperator (fun _ => P) 0) hb
      isFraming_heightBorder
  change b.n + 0 = 1 + b.m at h
  omega

/-- The framings of the complex linear part have as many equations as unknowns. -/
theorem IsFraming.eq_of_complex
    (hb : b.IsFraming (normalOperator form adaptedStructure planeCurve 1)
      (normalSections form adaptedStructure planeCurve)
      (normalTargets form adaptedStructure planeCurve) (normalForms planeCurve)) :
    b.n = b.m := by
  obtain ⟨P⟩ := nonempty_planeChart_plane
  have h := SingularInstanton.Border.IsFraming.index_eq (U0 := sectionSpace fun _ => P)
    (T0 := targetSpace fun _ => P) (isLinearMap_normalOperator (fun _ => P) 1) hb
      (isFraming_empty fun _ => P)
  change b.n + 0 = 0 + b.m at h
  omega

end FarFloer.Taubes.HyperboloidPlane

end
