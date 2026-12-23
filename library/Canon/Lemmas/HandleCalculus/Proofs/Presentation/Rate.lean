/-
The rate of a function of class one along a flow, and its sign at invariant sets.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Rates along a flow

The rate along a smooth field of a function of class `C¹` on an open set is continuous there, and
at a point where the function is largest on an invariant set it is not positive.

## Main results

* `HandleCalculus.hasDerivAt_comp_flow`, `HandleCalculus.continuousOn_rate`;
* `HandleCalculus.rate_nonpos_of_mapsTo`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {f : M → ℝ}

/-- The derivative of a function along an orbit, the function differentiable at the point. -/
theorem hasDerivAt_comp_flow (hφ : IsFlowOf φ X) (x : M) (t : ℝ)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (φ t x)) :
    HasDerivAt (fun s => f (φ s x)) (differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ t x) (X (φ t x))) t := by
  have h := hf.hasMFDerivAt.comp t (hφ.isIntegralCurve x t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h1 : HasFDerivAt (fun s => f (φ s x))
      ((differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x)))) t := h
  simpa using h1.hasDerivAt

/-- The rate of a function of class `C¹` on an open set is continuous there. -/
theorem continuousOn_rate {s : Set M}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hs : IsOpen s) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 f s) :
    ContinuousOn (fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)) s := by
  have h := ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp_continuousOn
    ((hf.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn).comp hX.continuous.continuousOn
      fun x hx => hx))
  refine h.congr fun x hx => ?_
  show differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x) = (tangentMapWithin (𝓡 n) 𝓘(ℝ) f s ⟨x, X x⟩).2
  rw [tangentMapWithin_eq_tangentMap (p := ⟨x, X x⟩) (hs.uniqueMDiffOn x hx)
    (((hf x hx).contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt one_ne_zero)]
  rfl

/-- Where a function is largest on a set that the flow keeps forwards, its rate is not
positive. -/
theorem rate_nonpos_of_mapsTo (hφ : IsFlowOf φ X) {C : Set M}
    (hC : ∀ s, 0 < s → MapsTo (φ s) C C) {x : M} (hx : x ∈ C)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) (hmax : ∀ᶠ y in 𝓝 x, y ∈ C → f y ≤ f x) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x) ≤ 0 := by
  have hd : HasDerivAt (fun s => f (φ s x)) (differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)) 0 := by
    have h := hasDerivAt_comp_flow hφ x 0 (f := f) (by rwa [hφ.map_zero])
    rwa [hφ.map_zero] at h
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), f (φ s x) ≤ f x := by
    have hc : Tendsto (fun s => φ s x) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        have h : ContinuousAt (fun p : ℝ × M => φ p.1 p.2) (0, x) :=
          hφ.contMDiff.continuous.continuousAt
        have h2 := h.tendsto.comp
          ((tendsto_id (x := 𝓝 (0 : ℝ))).prodMk_nhds (tendsto_const_nhds (x := x)))
        simpa [Function.comp_def, hφ.map_zero] using h2
    filter_upwards [hc.eventually hmax, self_mem_nhdsWithin] with s hs hs0
    exact hs (hC s hs0 hx)
  refine le_of_tendsto (hd.tendsto_slope_zero_right) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  simp only [zero_add, hφ.map_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs0.le) (sub_nonpos.2 hs)

end HandleCalculus

end
