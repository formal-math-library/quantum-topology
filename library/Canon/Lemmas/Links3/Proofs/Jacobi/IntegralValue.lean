import Canon.Lemmas.Jacobi.Vacuum.LogConnected

/-!
# Configuration space integrals, with the value zero where there is none

A trivalent graph has at most one configuration space integral.  The proofs on series of such
integrals give the graphs without an integral the value zero.

## Main result

* `Published3.Links.IntegralValue.integralValue_eq_iff`: the value in terms of the integral.
-/

open scoped Manifold ContDiff

namespace Published3.Links.IntegralValue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The value of a graph** is its configuration space integral, and zero if there is none. -/
theorem integralValue_eq_iff (o : Manifold.Orientation (𝓡 3) M)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) {n : ℕ}
    (D : Jacobi.Diagram (Fin n) Empty) (r : ℝ) :
    Jacobi.Vacuum.integralValue o η n D = r ↔
      D.IsConfigurationIntegral o η r ∨ r = 0 ∧ ∀ s, ¬ D.IsConfigurationIntegral o η s := by
  by_cases h : ∃ s, D.IsConfigurationIntegral o η s
  · obtain ⟨s, hs⟩ := h
    rw [Jacobi.Vacuum.integralValue_eq o hs]
    refine ⟨fun e => .inl (e ▸ hs), ?_⟩
    rintro (hr | ⟨-, h0⟩)
    exacts [Jacobi.Vacuum.configurationIntegral_unique o hs hr, absurd hs (h0 s)]
  · rw [Jacobi.Vacuum.integralValue, dif_neg h]
    push Not at h
    exact ⟨fun e => .inr ⟨e.symm, h⟩, fun hr => (hr.resolve_left (h r)).1.symm⟩

end Published3.Links.IntegralValue
