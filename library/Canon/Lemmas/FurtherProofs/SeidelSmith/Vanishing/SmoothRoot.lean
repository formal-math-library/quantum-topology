/-
Smooth solutions of equations.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smooth solutions of equations

The implicit function theorem gives, for an equation that is smooth near a point, a solution that is
smooth near the point.

## Main results

* `FurtherProofs.SeidelSmith.exists_smooth_root`
-/

open Filter
open scoped ContDiff Topology

namespace FurtherProofs.SeidelSmith

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- **The implicit function theorem for smooth functions**, with smoothness near the point. -/
theorem exists_smooth_root {Φ : P × E → F} {x₀ : P} {e₀ : E}
    (hΦ : ∀ᶠ z in 𝓝 (x₀, e₀), ContDiffAt ℝ ∞ Φ z) (h₀ : Φ (x₀, e₀) = 0)
    (hD : (fderiv ℝ Φ (x₀, e₀) ∘L .inr ℝ P E).IsInvertible) :
    ∃ g : P → E, g x₀ = e₀ ∧ (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ g x ∧ Φ (x, g x) = 0) ∧
      ∀ᶠ z in 𝓝 (x₀, e₀), Φ z = 0 → z.2 = g z.1 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := hΦ.self_of_nhds
  set g := h1.implicitFunction hn hD with hg
  have hg₀ : g x₀ = e₀ := h1.implicitFunction_apply_self hn hD
  have hgs : ContDiffAt ℝ ∞ g x₀ := h1.contDiffAt_implicitFunction hn hD
  have hzero := h1.eventually_apply_implicitFunction hn hD
  have hcont : ∀ᶠ x in 𝓝 x₀, ContinuousAt g x :=
    ((hgs.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx => hx.continuousAt
  have ht : Tendsto (fun x => (x, g x)) (𝓝 x₀) (𝓝 (x₀, e₀)) := by
    have := (continuousAt_id (x := x₀)).prodMk hgs.continuousAt
    rwa [ContinuousAt, hg₀] at this
  have hopen : ∀ᶠ z in 𝓝 (x₀, e₀), (fderiv ℝ Φ z ∘L .inr ℝ P E).IsInvertible := by
    have hc : Tendsto (fun z => fderiv ℝ Φ z ∘L .inr ℝ P E) (𝓝 (x₀, e₀))
        (𝓝 (fderiv ℝ Φ (x₀, e₀) ∘L .inr ℝ P E)) :=
      ((h1.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
    obtain ⟨e, he⟩ := hD
    rw [← he] at hc
    exact hc.eventually e.nhds
  refine ⟨g, hg₀, ?_, (h1.eventually_apply_eq_iff_implicitFunction hn hD).mono fun z hz h =>
    (hz.1 (h.trans h₀.symm)).symm⟩
  filter_upwards [hcont, hzero.eventually_nhds, ht.eventually hΦ, ht.eventually hopen]
    with x hxc hx0 hxs hxi
  refine ⟨(hxs.contDiffAt_implicitFunction hn hxi).congr_of_eventuallyEq ?_,
    hx0.self_of_nhds.trans h₀⟩
  filter_upwards [((continuousAt_id (x := x)).prodMk hxc).eventually
    (hxs.eventually_apply_eq_iff_implicitFunction hn hxi), hx0] with y hy hy0
  exact (hy.1 (hy0.trans hx0.self_of_nhds.symm)).symm

end FurtherProofs.SeidelSmith
