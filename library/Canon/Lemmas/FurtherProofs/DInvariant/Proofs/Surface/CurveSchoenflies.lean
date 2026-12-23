import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Simple closed curves of the plane, the punctured plane and the torus

The Schoenflies theorem of `Canon.Lemmas.Jordan` and its consequences, read for the notions of
`Canon.Surface.Curve` and `Canon.Surface.Multicurve`.

* In the plane every simple closed curve bounds a disc
  (`FurtherProofs.DInvariant.Surface.IsSimpleClosedCurve.boundsDisk_complex`), so the only
  multicurve of the plane is the empty one
  (`FurtherProofs.DInvariant.Surface.isMulticurve_complex_iff`).
* On the torus `Circle × Circle` a simple closed curve bounds a disc exactly when it is
  null-homotopic (`FurtherProofs.DInvariant.Surface.boundsDisk_torus_iff`). A simple closed curve
  of the torus that does not bound a disc is the image of the circle `Circle × {1}` under a
  homeomorphism of the torus
  (`FurtherProofs.DInvariant.Surface.IsSimpleClosedCurve.exists_homeomorph_image_torus`), and two
  disjoint such curves are ambient isotopic
  (`FurtherProofs.DInvariant.Surface.ambientIsotopic_torus_of_disjoint`).
* In the punctured plane `{z : ℂ // z ≠ 0}`, an open annulus, a simple closed curve that does not
  bound a disc goes around the puncture and is ambient isotopic to the unit circle
  (`FurtherProofs.DInvariant.Surface.IsSimpleClosedCurve.ambientIsotopic_punctured_plane_unit_circle`).
  Every multicurve is ambient isotopic to the concentric circles of radii `1`, `2`, …, `2 ^ (n -
  1)`, where `n` is the number of its connected components
  (`FurtherProofs.DInvariant.Surface.IsMulticurve.ambientIsotopic_concentric`); so two multicurves
  are isotopic exactly when they have the same number of components
  (`FurtherProofs.DInvariant.Surface.isotopic_punctured_plane_iff`) and the isotopy classes of
  multicurves correspond to the natural numbers
  (`FurtherProofs.DInvariant.Surface.bijective_mk_concentric`).

The last point rests on `FurtherProofs.DInvariant.Surface.exists_isotopy_concentric`: finitely
many pairwise disjoint Jordan curves around the origin are made round and concentric, the outermost
one first, by an isotopy of the plane that fixes the origin. -/

open Topology Set

namespace FurtherProofs.DInvariant.Surface

/-! ### Nested curves around the origin -/

section Nested

open Metric Jordan

/-- A homeomorphism of the plane that fixes every point outside a closed disc about the origin
fixes the points of the boundary circle as well. -/
theorem eq_self_of_le_norm (e : ℂ ≃ₜ ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ z, z ∉ closedBall (0 : ℂ) b → e z = z) {z : ℂ} (hz : b ≤ ‖z‖) : e z = z := by
  have hcl : IsClosed {w : ℂ | e w = w} := isClosed_eq e.continuous continuous_id
  have hsub : (closedBall (0 : ℂ) b)ᶜ ⊆ {w : ℂ | e w = w} := fun w hw => h w hw
  have hz' : z ∈ closure (closedBall (0 : ℂ) b)ᶜ := by
    rw [closure_compl, interior_closedBall (0 : ℂ) hb.ne']
    simpa using hz
  exact hcl.closure_subset_iff.2 hsub hz'

/-- **Moving a Jordan curve around the origin onto a small round circle.** A Jordan curve `J`
that goes around the closed disc of radius `a` and lies in the open disc of radius `b` is carried
onto the circle of radius `17 a / 18` by an isotopy of the plane that fixes the points of norm
less than `a / 2` and the points of norm at least `b`. -/
theorem exists_isotopy_sphere_of_isJordanCurve {J : Set ℂ} (hJ : IsJordanCurve J) {a b : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside J) (hb : J ⊆ ball 0 b) :
    ∃ K : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => K p.1 p.2) ∧
      K 0 = Homeomorph.refl ℂ ∧ K 1 '' J = sphere 0 (17 * a / 18) ∧
      (∀ t z, ‖z‖ < a / 2 → K t z = z) ∧ ∀ t z, b ≤ ‖z‖ → K t z = z := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨K, hK, h0, h1, hfix⟩ := exists_isotopy_sphere hγ hinj ha hball hb
  have hb0 : 0 < b := (norm_nonneg (γ 1)).trans_lt (mem_ball_zero_iff.1 (hb (mem_range_self 1)))
  refine ⟨K, hK, h0, h1, fun t z hz => hfix t z fun hmem => hmem.2 (mem_ball_zero_iff.2 hz),
    fun t z hz => eq_self_of_le_norm (K t) hb0 (fun w hw => hfix t w fun hmem => hw hmem.1) hz⟩

/-- The inside of a Jordan curve lies in the open disc whose radius is the largest norm of a
point of the curve. -/
theorem norm_lt_of_mem_inside {J : Set ℂ} (hJ : IsJordanCurve J) {M : ℝ}
    (hM : ∀ w ∈ J, ‖w‖ ≤ M) {z : ℂ} (hz : z ∈ inside J) : ‖z‖ < M := by
  have hsub : inside J ⊆ closedBall (0 : ℂ) M := by
    intro w hw
    by_contra hcon
    exact (disjoint_inside_outside J).le_bot
      ⟨hw, compl_closedBall_subset_outside (fun u hu => mem_closedBall_zero_iff.2 (hM u hu)) hcon⟩
  have hM0 : M ≠ 0 := by
    rintro rfl
    have hz0 : z = 0 := by simpa using hsub hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside z hz
    have : ((ε / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 0 := hsub (hball (by
      rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith))
    rw [closedBall_zero, mem_singleton_iff, Complex.ofReal_eq_zero] at this
    linarith
  have := interior_maximal hsub hJ.isOpen_inside hz
  rwa [interior_closedBall (0 : ℂ) hM0, mem_ball_zero_iff] at this

end Nested

end FurtherProofs.DInvariant.Surface
