/-
The coordinate of the covering near the ordinary points.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverForm

/-!
# The coordinate of the covering

The function `x` is a coordinate of the covering of the curve of genus two near every ordinary
point.  The inverse is smooth, and the twisted holomorphic forms depend holomorphically on the
coordinate.

## Main results

* `FurtherProofs.PropertyP.exists_coverCoord_section`: the inverse.
* `FurtherProofs.PropertyP.differentiableOn_sheetForm`: the holomorphic forms.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

/-- The function `x` is holomorphic at the finite points. -/
theorem contMDiffAt_coverCoord {p : curveRoots.Cover} (hp : curveRoots.proj p ∈ piece false) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω coverCoord p := by
  have := RootData.isLocalHomeomorph_proj (a := curveRoots).isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  refine contMDiffAt_of_eventually_mdifferentiableAt ?_
  filter_upwards [((isOpen_piece false).preimage RootData.continuous_proj).mem_nhds hp] with q hq
    using mdifferentiableAt_coverCoord hq

/-- **The inverse of the coordinate** near an ordinary point. -/
theorem exists_coverCoord_section {p₀ : curveRoots.Cover} (hp₀ : curveRoots.proj p₀ ∈ ordinary 2)
    {V : Set curveRoots.Cover} (hV : V ∈ 𝓝 p₀) : ∃ (D : Set ℂ) (ψ : ℂ → curveRoots.Cover),
      IsOpen D ∧ coverCoord p₀ ∈ D ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ D ∧
      (∀ ξ ∈ D, ψ ξ ∈ V ∧ curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ) ∧
      ∀ᶠ p in 𝓝 p₀, ψ (coverCoord p) = p := by
  have hO := (isOpen_ordinary 2).preimage (RootData.continuous_proj (a := curveRoots))
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ coverCoord p₀ := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      ?_ ?_
    · filter_upwards [hO.mem_nhds hp₀] with q hq
        using contMDiffAt_restrictScalars (contMDiffAt_coverCoord hq.1)
    · have h2 := mfderiv_coverCoord_ne_zero hp₀
      rw [(hasMFDerivAt_restrictScalars (mdifferentiableAt_coverCoord hp₀.1)).mfderiv]
      have h3 : ∀ T : ℂ →L[ℂ] ℂ, T ≠ 0 → Function.Bijective T := fun T hT => by
        have h4 : T 1 ≠ 0 := fun h => hT (ContinuousLinearMap.ext_ring h)
        have h5 : ⇑T = fun z => z * T 1 := funext fun z => by
          rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        rw [h5]
        exact mulRight_bijective₀ _ h4
      exact h3 _ h2
  set ψ := h1.localInverse
  set ψ' := ψ.toOpenPartialHomeomorph
  have h2 : ψ (coverCoord p₀) = p₀ := h1.localInverse_left_inv h1.localInverse_mem_target
  have h3 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source := h1.localInverse_contMDiffOn
  have h4 : coverCoord p₀ ∈ ψ.source := h1.localInverse_mem_source
  have h5 : ψ.source ∩ ψ ⁻¹' (interior V ∩ curveRoots.proj ⁻¹' ordinary 2) ∈ 𝓝 (coverCoord p₀) := by
    refine inter_mem (ψ.open_source.mem_nhds h4) ((ψ'.continuousAt h4).preimage_mem_nhds ?_)
    rw [show ψ' (coverCoord p₀) = p₀ from h2]
    exact inter_mem (interior_mem_nhds.2 hV) (hO.mem_nhds hp₀)
  refine ⟨_, ψ, ψ'.isOpen_inter_preimage (isOpen_interior.inter hO), mem_of_mem_nhds h5,
    h3.mono inter_subset_left, fun ξ hξ => ⟨interior_subset hξ.2.1, hξ.2.2,
      h1.localInverse_right_inv hξ.1⟩, ?_⟩
  exact h1.localInverse_eventuallyEq_left

/-- The product `coverForm` is continuous at the finite points. -/
theorem continuousAt_sheetForm {p : curveRoots.Cover} (hp : curveRoots.proj p ∈ piece false)
    (l : Fin 3) : ContinuousAt (sheetForm l) p := by
  obtain ⟨v, hv, hvl⟩ := exists_isCoverLift p
  have h1 := (hvl.self_of_nhds.1.exists_ne_zero hp).1
  have h2 : ∀ m, ContinuousAt (fun p : curveRoots.Cover => v (curveRoots.proj p) m) p := fun m =>
    (continuousAt_pi.1 hv.continuousAt m).comp RootData.continuous_proj.continuousAt
  refine ContinuousAt.congr (f := fun p => coverForm l (v (curveRoots.proj p))) ?_
    (hvl.mono fun q hq => hq.coverForm_eq_sheetForm l)
  unfold coverForm
  exact ((h2 _).mul (h2 _)).div (((((h2 0).pow 2).const_mul 5).div_const 21 |>.sub
    ((h2 1).pow 2)).div_const 2 |>.pow 2) (pow_ne_zero 2 h1)

/-- The product `coverForm` **depends holomorphically on the coordinate**. -/
theorem differentiableOn_sheetForm {D : Set ℂ} {ψ : ℂ → curveRoots.Cover} (hD : IsOpen D)
    (hψ : ContinuousOn ψ D)
    (hψ' : ∀ ξ ∈ D, curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ) (l : Fin 3) :
    DifferentiableOn ℂ (fun ξ => sheetForm l (ψ ξ)) D := fun ξ hξ => by
  set f := fun ξ => sheetForm l (ψ ξ)
  set Q := fun ξ : ℂ => curveFactor ξ 1 l.castSucc * curveFactor ξ 1 3
  have h1 : ∀ η ∈ D, f η ^ 2 = Q η ∧ f η ≠ 0 := fun η hη => by
    obtain ⟨v, hv⟩ := IsCoverLift.exists_eq (ψ η)
    have h2 := (hv.1.exists_ne_zero (hψ' η hη).1.1).2 l
    have h3 := hv.coverForm_ne_zero (hψ' η hη).1 l
    rw [hv.coverForm_eq_sheetForm] at h2 h3
    refine ⟨h2.trans ?_, h3⟩
    have h4 : (coords false (curveRoots.proj (ψ η))).1 = η := (hψ' η hη).2
    rw [h4]
  have hQ : DifferentiableAt ℂ Q ξ := by
    have h2 : ∀ j : Fin 4, DifferentiableAt ℂ (fun ξ : ℂ => curveFactor ξ 1 j) ξ := fun j => by
      fin_cases j <;> simp only [curveFactor] <;> simp <;> fun_prop
    exact (h2 _).mul (h2 _)
  have hf : ContinuousAt f ξ := (continuousAt_sheetForm (hψ' ξ hξ).1.1 l).comp
    (hψ.continuousAt (hD.mem_nhds hξ))
  have h2 : HasDerivAt f (deriv Q ξ / (f ξ + f ξ)) ξ := by
    have h3 : f ξ + f ξ ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero (h1 ξ hξ).2
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hasDerivAt_iff_tendsto_slope.1 hQ.hasDerivAt).div
      ((hf.add_const (f ξ)).tendsto.mono_left nhdsWithin_le_nhds) h3).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hD.mem_nhds hξ), nhdsWithin_le_nhds
      ((hf.add_const (f ξ)).eventually_ne h3)] with η hη h4
    rw [Pi.div_apply, slope_def_field, slope_def_field, ← (h1 η hη).1, ← (h1 ξ hξ).1,
      div_right_comm, sq_sub_sq, mul_div_cancel_left₀ _ h4]
  exact h2.differentiableAt.differentiableWithinAt

end FurtherProofs.PropertyP
