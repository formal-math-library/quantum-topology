/-
Meromorphic differentials on the projective line with simple zeros.
-/
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Zeros of differentials on the projective line

## Main results

* `FurtherNotions.TopologicalRecursion.finite_zeros`: a meromorphic differential whose zeros are simple
  and do not lie at infinity has finitely many of them.
-/

namespace FurtherNotions.TopologicalRecursion

open Filter
open scoped Topology

/-- A differential `f ds` on the projective line, meromorphic there, whose zeros are simple and do not
lie at infinity has finitely many zeros. -/
theorem finite_zeros {f : ℂ → ℂ} (hf : ∀ a, MeromorphicAt f a)
    (hi : MeromorphicAt (fun w => f w⁻¹) 0) (h0 : ∀ a, AnalyticAt ℂ f a → f a = 0 → deriv f a ≠ 0)
    (h1 : ¬ Tendsto (fun s => s ^ 2 * f s) (Bornology.cobounded ℂ) (𝓝 0)) :
    {a | AnalyticAt ℂ f a ∧ f a = 0}.Finite := by
  have h2 : ∀ᶠ s in Bornology.cobounded ℂ, f s ≠ 0 := by
    rcases hi.eventually_eq_zero_or_eventually_ne_zero with h | h
    · refine absurd (tendsto_const_nhds.congr' ?_) h1
      filter_upwards [(tendsto_inv₀_cobounded' (α := ℂ)).eventually h] with s hs
      rw [inv_inv] at hs
      rw [hs, mul_zero]
    · filter_upwards [(tendsto_inv₀_cobounded' (α := ℂ)).eventually h] with s hs
      rwa [inv_inv] at hs
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h2
  by_contra hinf
  obtain ⟨a, -, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0 : ℂ) r) fun a ha => by_contra fun h => hr h ha.2
  rw [accPt_iff_frequently_nhdsNE] at ha
  rcases (hf a).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨z, hz, hz', hza⟩ := (ha.and_eventually
      ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin)).exists
    rw [isOpen_compl_singleton.nhdsWithin_eq hza] at hz'
    exact h0 z hz.1 hz.2 ((EventuallyEq.deriv_eq hz').trans (deriv_const _ _))
  · exact ha (h.mono fun z hz hz' => hz hz'.2)

end FurtherNotions.TopologicalRecursion
