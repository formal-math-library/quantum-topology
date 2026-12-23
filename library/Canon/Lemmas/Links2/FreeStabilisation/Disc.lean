import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Mathlib.Analysis.Complex.Circle

/-!
# Small discs on a Riemann surface

Every point of an open subset of a Riemann surface is the centre of a smooth disc in it.

## Main statements

* `Published2.Links.exists_disc`.
-/

namespace Published2.Links

open Set Metric Topology Function
open scoped Manifold ContDiff

/-- A point of an open subset `U` of a Riemann surface is the centre of a smoothly embedded open
disc in `U`, here of radius `2`. -/
theorem exists_disc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {U : Set S} (hU : IsOpen U) {p : S} (hp : p ∈ U) :
    ∃ φ : ℂ → S, φ 0 = p ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (ball 0 2) ∧
      (∀ z ∈ ball (0 : ℂ) 2, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z)) ∧ InjOn φ (ball 0 2) ∧
      (∀ B ⊆ ball (0 : ℂ) 2, IsOpen B → IsOpen (φ '' B)) ∧ φ '' ball 0 2 ⊆ U := by
  set e := chartAt ℂ p
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.symm.isOpen_inter_preimage hU
  have hpV : e p ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨mem_chart_target ℂ p, by rwa [mem_preimage, e.left_inv (mem_chart_source ℂ p)]⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hV _ hpV
  set r : ℂ := ((R / 2 : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hR).ne'
  set A : ℂ → ℂ := fun z => e p + r * z
  have hAinj : Injective A := fun z w h => mul_left_cancel₀ hr (add_left_cancel h)
  have hAmem : ∀ z ∈ ball (0 : ℂ) 2, A z ∈ e.target ∩ e.symm ⁻¹' U := fun z hz => hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hR)]
    rw [mem_ball_zero_iff] at hz
    nlinarith)
  have hAs : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hAo : IsOpenMap A :=
    (Homeomorph.addLeft (e p)).isOpenMap.comp (Homeomorph.mulLeft₀ r hr).isOpenMap
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e.symm ∘ A) (ball 0 2) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).comp hAs.contMDiff.contMDiffOn
      fun z hz => (hAmem z hz).1
  refine ⟨e.symm ∘ A, ?_, hsm, fun z hz => ?_, fun z hz w hw h => ?_, fun B hB hBo => ?_, ?_⟩
  · simp [A, e.left_inv (mem_chart_source ℂ p)]
  · have h1 : e ∘ (e.symm ∘ A) =ᶠ[𝓝 z] A := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact e.right_inv (hAmem w hw).1
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ A) z :=
      (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e ((e.symm ∘ A) z) :=
      (contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
        (e.map_target (hAmem z hz).1))).mdifferentiableAt (n := ∞) (by simp)
    have h4 := mfderiv_comp z h3 h2
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv] at h4
    have h5 : Injective (fderiv ℝ A z) := by
      have : HasFDerivAt A (r • ContinuousLinearMap.id ℝ ℂ) z :=
        ((hasFDerivAt_id z).const_mul r).const_add _
      rw [this.fderiv]
      exact fun x y h => mul_left_cancel₀ hr h
    rw [h4] at h5
    exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e ((e.symm ∘ A) z)) h5
  · exact hAinj (e.symm.injOn (hAmem z hz).1 (hAmem w hw).1 h)
  · rw [image_comp]
    refine e.symm.isOpen_image_of_subset_source (hAo B hBo) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hAmem z (hB hz)).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hAmem z hz).2

end Published2.Links
