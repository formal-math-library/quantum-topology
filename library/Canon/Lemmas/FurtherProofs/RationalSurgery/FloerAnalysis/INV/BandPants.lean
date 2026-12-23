/-
A round pair of pants between the core of a band and a translate, with a narrow hole.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc

/-!
# Pants in a band

The round annulus between the radii `1 / 4` and `3` is wrapped round a band, the angle squeezed
towards the positive axis, so that the outer circle covers the core and the inner one a translate.
The round hole about `1` then lies in an arbitrarily narrow sector, and is the image of the left
circle of a disc in that sector whose centre lies over the angle zero.

## Main results

* `FloerAnalysis.INV.exists_isDisc_of_immersion`: an immersed disc or its mirror is a disc.
-/

open Set Function Metric Topology Filter Complex
open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open _root_.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- An injective immersion of a connected open set symmetric about the real axis is a disc,
directly or after conjugation. -/
theorem exists_isDisc_of_immersion {Q : ℂ → S} {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O)
    (hsym : ∀ z ∈ O, conj z ∈ O) (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q O) (hinj : InjOn Q O)
    (hd : ∀ z ∈ O, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z)) :
    ∃ κ : ℂ → ℂ, (κ = id ∨ κ = fun z => conj z) ∧ BP.IsDisc (Q ∘ κ) O := by
  set D : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z : ℂ →L[ℝ] ℂ).det with hD
  have hne : ∀ z ∈ O, D z ≠ 0 := fun z hz h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hd z hz (hv.trans (map_zero _).symm))
  set Op : Set ℂ := {z ∈ O | 0 < D z}
  set Om : Set ℂ := {z ∈ O | D z < 0}
  have hopen : IsOpen Op ∧ IsOpen Om := by
    refine ⟨isOpen_iff_mem_nhds.2 fun z hz => ?_, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · filter_upwards [HS.eventually_det_sign hO hQ hd hz.1, hO.mem_nhds hz.1] with w hw hwO
      exact ⟨hwO, hw.2 hz.2⟩
    · filter_upwards [HS.eventually_det_sign hO hQ hd hz.1, hO.mem_nhds hz.1] with w hw hwO
      exact ⟨hwO, (hne w hwO).lt_or_gt.resolve_right fun h => not_lt.2 (hw.1 h).le hz.2⟩
  have hcases : O ⊆ Op ∨ O ⊆ Om := hc.subset_or_subset hopen.1 hopen.2
    (disjoint_left.2 fun z hz hz' => not_lt.2 hz.2.le hz'.2)
    fun z hz => (hne z hz).lt_or_gt.symm.imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  rcases hcases with hp | hm
  · exact ⟨id, Or.inl rfl, ⟨hO, hQ, hinj, fun z hz => (hp hz).2⟩⟩
  · set κ : ℂ → ℂ := fun z => conj z
    have hlin : κ = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) := rfl
    refine ⟨κ, Or.inr rfl, ⟨hO, hQ.comp ?_ hsym,
      hinj.comp (fun a _ b _ h => RingHom.injective _ h) hsym, fun z hz => ?_⟩⟩
    · rw [hlin]
      exact (ContinuousLinearMap.contMDiff _).contMDiffOn
    · have hm1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q (κ z) :=
        (hQ.contMDiffAt (hO.mem_nhds (hsym z hz))).mdifferentiableAt (by simp)
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ z := by
        rw [hlin]; exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt
      rw [mfderiv_comp z hm1 hm2, mfderiv_eq_fderiv, hlin, ContinuousLinearMap.fderiv]
      have key : ∀ f : ℂ →ₗ[ℝ] ℂ, LinearMap.det f < 0 →
          0 < LinearMap.det (f ∘ₗ Complex.conjAe.toLinearMap) := fun f hf => by
        rw [LinearMap.det_comp, Complex.det_conjAe]
        linarith
      exact key _ (hm (hsym z hz)).2

end FurtherProofs.RationalSurgery.FloerAnalysis.INV

end
