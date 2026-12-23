/-
Elementary laws of the renormalisation group flow.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique

/-!
# Laws of the renormalisation group flow

The flow with a given propagator has one end point, and it is undone by the flow with the
opposite propagator.

## Main results

* `BVTheory.IsRGFlow.unique`: the end point of a flow is unique.
* `BVTheory.IsRGFlow.neg`: the flow with the opposite propagator is the inverse.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory.IsRGFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2} {A B B' : Series E}

/-- **The flow has one end point.** -/
theorem unique (h : IsRGFlow P A B) (h' : IsRGFlow P A B') : B = B' := by
  obtain ⟨γ, h0, h1, hγ, hd⟩ := h
  obtain ⟨γ', h0', h1', hγ', hd'⟩ := h'
  rw [← h1, ← h1', interactionPath_unique hγ hγ' hd hd' (h0.trans h0'.symm) 1]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The flow with the opposite propagator undoes the flow.** -/
theorem neg (h : IsRGFlow P A B) : IsRGFlow ((-1 : ℝ) • P) B A := by
  obtain ⟨γ, h0, h1, hγ, hd⟩ := h
  refine ⟨fun t => γ (1 - t), by simpa using h1, by simpa using h0, fun t => hγ _,
    fun i m hm w hw t => ?_⟩
  refine ((hd i m hm w hw (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
  rw [seriesCross_smul_kernel _ P (hγ _).isDistribution (hγ _).isDistribution]
  rcases i with _ | i
  · simp [hbarShift]
  · simp only [hbarShift, contract_smul_kernel _ P ((hγ _).isDistribution _ _)]
    ring

end BVTheory.IsRGFlow
