/-
Coefficients of systems on relatively compact domains.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Terms

/-!
# Coefficients on relatively compact domains

A function which is smooth on an open neighbourhood of a compact set has bounded derivatives of
every order on it, so it is uniformly smooth on an open subset of the compact set.

## Main results

* `Gauge.CurvatureEstimates.unifSmooth_of_isCompact`: one smooth function as a uniformly smooth
  family.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Gauge.CurvatureEstimates

variable {n : ℕ} {ι : Type*} {U K Ω : Set (Space n)}

/-- Iterated partial derivatives of a function smooth on an open set are smooth there. -/
theorem contDiffOn_pdList (hΩ : IsOpen Ω) : ∀ (l : List (Fin n)) {f : Space n → ℝ},
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ (pdList l f) Ω
  | [], _, hf => hf
  | i :: l, _, hf => contDiffOn_pdList hΩ l (contDiffOn_pd hΩ hf i)

/-- A function smooth near a compact set is, as a constant family, uniformly smooth on subsets of
that compact set. -/
theorem unifSmooth_of_isCompact (hK : IsCompact K) (hUK : U ⊆ K) (hKΩ : K ⊆ Ω) (hΩ : IsOpen Ω)
    {f : Space n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) : UnifSmooth U fun _ : ι => f := by
  refine ⟨fun _ => hf.mono (hUK.trans hKΩ), fun l => ?_⟩
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn ((contDiffOn_pdList hΩ l hf).continuousOn.mono hKΩ)
  exact ⟨C, fun _ x hx => hC x (hUK hx)⟩

end Gauge.CurvatureEstimates

end
