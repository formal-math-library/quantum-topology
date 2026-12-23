/-
The contact volume of the forms `dz₂ - v dz₁` on space.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.MollifyForm
import Canon.Manifold.Orientation.Euclidean

/-!
# The contact volume of twisted forms

On space, the form `dz₂ - v dz₁` with a Lipschitz function `v` has a non-negative contact volume if
`v` decreases in the direction of `z₀`.  The volume is positive where `v` decreases at a positive
rate.

## Main results

* `FurtherProofs.TautFoliation.hasNonnegVolumeAt_twist`,
  `FurtherProofs.TautFoliation.hasPositiveVolumeAt_twist`.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 frame)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The differentials of the coordinates of space. -/
def coordForm (i : Fin 3) : Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1) (EuclideanSpace.proj i)

@[simp]
theorem coordForm_apply (i : Fin 3) (v : Fin 1 → Space3) : coordForm i v = v 0 i := rfl

/-- A positive basis of the tangent space of space at each point, as a frame the standard one. -/
theorem exists_standard_basis (z : Space3) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) z),
      b.orientation = (Manifold.Orientation.euclidean 3).toFun z ∧
        frame b = fun i => EuclideanSpace.single i (1 : ℝ) := by
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm), ?_, funext fun i => ?_⟩
  · exact Basis.orientation_reindex _ _
  · refine (Basis.reindex_apply (M := Space3) _ _ _).trans ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp

variable {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {v : Space3 → ℝ} {z : Space3}

/-- The contact volume of `dz₂ - v dz₁` is minus the derivative of `v` in the direction of `z₀`. -/
theorem wedgeOneAt_extDeriv_twist (hv : DifferentiableAt ℝ v z)
    (h : a =ᶠ[𝓝 z] fun w => coordForm 2 - v w • coordForm 1) :
    Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a z) (extDeriv a z)
      (fun i => EuclideanSpace.single i 1) = -fderiv ℝ v z (EuclideanSpace.single 0 1) := by
  have hd : HasFDerivAt a (-(fderiv ℝ v z).smulRight (coordForm 1)) z :=
    ((hv.hasFDerivAt.smul_const (coordForm 1)).const_sub (coordForm 2)).congr_of_eventuallyEq h
  rw [extDeriv, hd.fderiv, h.self_of_nhds, Manifold.wedgeOneAt_apply]
  simp [Fin.sum_univ_succ, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.removeNth]

/-- The contact volume of a form on space, compared with its value on the standard frame. -/
theorem exists_pos_volumeInChart_eq {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) z)}
    (hb : b.orientation = (Manifold.Orientation.euclidean 3).toFun z) :
    ∃ c > 0, ∀ w, volumeInChart (M := Space3) z a w (frame b) =
      c * Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a w) (extDeriv a w)
        fun i => EuclideanSpace.single i 1 := by
  obtain ⟨b₀, hb₀, hf⟩ := exists_standard_basis z
  refine ⟨b₀.det b, (Basis.orientation_eq_iff_det_pos b₀ b).1 (hb₀.trans hb.symm), fun w => ?_⟩
  rw [volumeInChart_space3, ← hf]
  exact GaugeAnalysis.ContactExistence.apply_frame_eq (M := Space3) (x := z)
    (fun _ => Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a w) (extDeriv a w)) b b₀

/-- The derivative of a function that decreases at a given rate in some direction. -/
theorem fderiv_le_of_eventually_le (hv : DifferentiableAt ℝ v z) {e : Space3} {δ : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), v (z + t • e) ≤ v z - δ * t) : fderiv ℝ v z e ≤ -δ := by
  have h1 : HasDerivAt (fun t : ℝ => v (z + t • e)) (fderiv ℝ v z e) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h2
    rw [zero_smul, add_zero]
    exact hv.hasFDerivAt
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ))
    (h1.tendsto_slope.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ ht0]
  linarith

/-- Almost everywhere the contact volume of `dz₂ - v dz₁` is at least the rate at which `v`
decreases in the direction of `z₀`. -/
theorem eventually_le_wedgeOneAt_twist (hv : ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K v U)
    (h : ∀ᶠ w in 𝓝 z, a w = coordForm 2 - v w • coordForm 1) {δ : ℝ}
    (hδ : ∀ᶠ w in 𝓝 z, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      v (w + t • EuclideanSpace.single 0 1) ≤ v w - δ * t) :
    ∀ᶠ w in 𝓝 z ⊓ ae volume, δ ≤ Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a w)
      (extDeriv a w) fun i => EuclideanSpace.single i 1 := by
  obtain ⟨K, U, hU, hL⟩ := hv
  have hd : ∀ᶠ w in 𝓝 z ⊓ ae volume, DifferentiableAt ℝ v w := by
    refine eventually_inf.2 ⟨_, interior_mem_nhds.2 hU, _,
      hL.ae_differentiableWithinAt_of_mem (μ := volume), fun w hw => ?_⟩
    exact (hw.2 (interior_subset hw.1)).differentiableAt (mem_interior_iff_mem_nhds.1 hw.1)
  filter_upwards [hd, h.eventually_nhds.filter_mono inf_le_left, hδ.filter_mono inf_le_left]
    with w h1 h2 h3
  rw [wedgeOneAt_extDeriv_twist h1 h2]
  exact le_neg.1 (fderiv_le_of_eventually_le h1 h3)

/-- The form `dz₂ - v dz₁` has a non-negative contact volume if `v` decreases in the direction of
`z₀`. -/
theorem hasNonnegVolumeAt_twist (hv : ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K v U)
    (h : ∀ᶠ w in 𝓝 z, a w = coordForm 2 - v w • coordForm 1)
    (hδ : ∀ᶠ w in 𝓝 z, ∀ᶠ t in 𝓝[>] (0 : ℝ), v (w + t • EuclideanSpace.single 0 1) ≤ v w) :
    HasNonnegVolumeAt (M := Space3) (Manifold.Orientation.euclidean 3) a z := fun b hb => by
  obtain ⟨c, hc, he⟩ := exists_pos_volumeInChart_eq (a := a) hb
  refine (eventually_le_wedgeOneAt_twist hv h (δ := 0) (by simpa using hδ)).mono fun w hw => ?_
  rw [he]
  exact mul_nonneg hc.le hw

/-- The form `dz₂ - v dz₁` has a positive contact volume if `v` decreases in the direction of `z₀`
at a positive rate. -/
theorem hasPositiveVolumeAt_twist (hv : ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K v U)
    (h : ∀ᶠ w in 𝓝 z, a w = coordForm 2 - v w • coordForm 1) {δ : ℝ} (h0 : 0 < δ)
    (hδ : ∀ᶠ w in 𝓝 z, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      v (w + t • EuclideanSpace.single 0 1) ≤ v w - δ * t) :
    HasPositiveVolumeAt (M := Space3) (Manifold.Orientation.euclidean 3) a z := fun b hb => by
  obtain ⟨c, hc, he⟩ := exists_pos_volumeInChart_eq (a := a) hb
  refine ⟨c * δ, mul_pos hc h0, (eventually_le_wedgeOneAt_twist hv h hδ).mono fun w hw => ?_⟩
  rw [he]
  exact mul_le_mul_of_nonneg_left hw hc.le

end FurtherProofs.TautFoliation
