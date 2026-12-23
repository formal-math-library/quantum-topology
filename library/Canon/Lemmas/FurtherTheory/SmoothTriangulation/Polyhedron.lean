/-
Images of compact polyhedra under injective piecewise affine maps, and patches from polyhedra.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Patch
import Canon.Lemmas.HandleCalculus.Collapse.Trail
import Canon.Lemmas.PiecewiseLinear.AffineSelection
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine
import Canon.Lemmas.SimplicialComplex.PLInverse
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Patches from polyhedra

Compact polyhedra are closed under unions and under injective continuous maps that select among
finitely many affine maps.  A compact polyhedron in any finite-dimensional space with an expanding
map of class `C¹` into `M` gives a patch of `M`.

## Main results

* `FurtherTheory.SmoothTriangulation.isCompactPolyhedron_image`,
  `FurtherTheory.SmoothTriangulation.isCompactPolyhedron_union`
* `FurtherTheory.SmoothTriangulation.exists_isPatch`
-/

open Set Geometry Geometry.SimplicialComplex PiecewiseLinear

namespace FurtherTheory.SmoothTriangulation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The image of a compact polyhedron under an injective continuous map that selects among finitely
many affine maps is a compact polyhedron. -/
theorem isCompactPolyhedron_image {P : Set E} (hP : IsCompactPolyhedron P) {j : E → F}
    (hj : ContinuousOn j P) (hsel : IsAffineSelectionOn j P) (hinj : InjOn j P) :
    IsCompactPolyhedron (j '' P) := by
  classical
  obtain ⟨K, hK, rfl⟩ := hP
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨A, hA⟩ := hsel.affine_comp e.toLinearMap.toAffineMap
  obtain ⟨-, T, hT, hTK, hTaff⟩ := isPLMap_of_forall_exists_mem hK
    (f := fun x => e (j x)) (e.continuous.comp_continuousOn hj) hA
  obtain ⟨T', hT', hT'j, -⟩ := exists_subdivision_inverse_image
    (Equiv.Set.imageOfInjOn j K.space hinj) ⟨T, hT, hTK, fun s hs => by
      obtain ⟨a, ha⟩ := hTaff s hs
      exact ⟨e.symm.toLinearMap.toAffineMap.comp a, fun x hx =>
        (e.symm_apply_apply (j x)).symm.trans (congrArg e.symm (ha x hx))⟩⟩
  exact ⟨T', hT', hT'j⟩

omit [FiniteDimensional ℝ E] in
/-- The union of two compact polyhedra is one. -/
theorem isCompactPolyhedron_union {P Q : Set E} (hP : IsCompactPolyhedron P)
    (hQ : IsCompactPolyhedron Q) : IsCompactPolyhedron (P ∪ Q) := by
  obtain ⟨K, hK, rfl⟩ := hP
  obtain ⟨L, hL, rfl⟩ := hQ
  obtain ⟨B, hB⟩ := ((hK.union hL).image Finset.card).bddAbove
  obtain ⟨T, hT, hTs, -⟩ := HandleCalculus.exists_union_triangulation_card_le hK hL (n := B)
    (fun s hs => hB (mem_image_of_mem _ (Or.inl hs)))
    fun s hs => hB (mem_image_of_mem _ (Or.inr hs))
  exact ⟨T, hT, hTs⟩

omit [FiniteDimensional ℝ F] in
/-- A compact polyhedron with an expanding map of class `C¹` into `M`, read in coordinates, is a
patch. -/
theorem exists_isPatch {M : Set F} {P : Set E} (hP : IsCompactPolyhedron P) {h : E → F}
    (hh : ContDiff ℝ 1 h) (hM : MapsTo h P M) {c : ℝ} (hc : 0 < c)
    (hexp : ∀ x ∈ P, ∀ y ∈ P, c * ‖x - y‖ ≤ ‖h x - h y‖) :
    ∃ (q : ℕ) (K : SimplicialComplex ℝ (Fin q → ℝ)) (e : (Fin q → ℝ) ≃L[ℝ] E),
      IsPatch M K (h ∘ e) ∧ e '' K.space = P := by
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨K, hK, hKP⟩ := isCompactPolyhedron_image hP e.symm.continuous.continuousOn
    (isAffineSelectionOn_affine e.symm.toLinearMap.toAffineMap P) e.symm.injective.injOn
  have hKe : ∀ x ∈ K.space, e x ∈ P := by
    rw [hKP]
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  refine ⟨_, K, e, ⟨hK, hh.comp e.contDiff, fun x hx => hM (hKe x hx), ?_⟩, ?_⟩
  · have hs : 0 < ‖(e.symm : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ)‖ + 1 := by positivity
    refine ⟨c / _, div_pos hc hs, fun x hx y hy => ?_⟩
    refine le_trans ?_ (hexp _ (hKe x hx) _ (hKe y hy))
    rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h := (e.symm : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ).le_opNorm (e x - e y)
    rw [map_sub] at h
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
    nlinarith [norm_nonneg (e x - e y)]
  · rw [hKP, ← image_comp]
    simp

end FurtherTheory.SmoothTriangulation
