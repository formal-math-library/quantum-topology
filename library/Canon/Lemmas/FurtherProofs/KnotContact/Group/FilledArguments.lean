/-
Arguments of maps to the circle on filled sets.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.TietzeExtension

/-!
# Arguments on filled sets

A map from a compact subset of `M` to the circle that has an argument on the frontier has an
argument, if the maps from `M` to the circle with compact support have.

## Main results

* `Manifold3.exists_argument_of_frontier_subset`
-/

open Set Topology

namespace Manifold3

/-- If maps of `M` to the circle with compact support have arguments, then a map on a compact set
`P` with an argument on a closed subset that contains the frontier of `P` has an argument. -/
theorem exists_argument_of_frontier_subset {M : Type*} [TopologicalSpace M] [T2Space M]
    (hM : ∀ u : C(M, Circle), HasCompactMulSupport u → ∃ g : C(M, ℝ), ∀ x, Circle.exp (g x) = u x)
    {D P : Set M} (hP : IsCompact P) (hD : IsClosed D) (hDP : D ⊆ P) (hf : frontier P ⊆ D)
    (u : C(P, Circle)) (g : C(D, ℝ)) (hg : ∀ x : D, Circle.exp (g x) = u ⟨x, hDP x.2⟩) :
    ∃ h : C(P, ℝ), ∀ x, Circle.exp (h x) = u x := by
  have := isCompact_iff_compactSpace.1 hP
  -- the argument on `D` extended to `P`
  obtain ⟨w, hw⟩ := ContinuousMap.exists_extension (Y := ℝ) (X := P)
    (e := inclusion hDP) ⟨IsEmbedding.inclusion hDP, by
      rw [range_inclusion]
      exact hD.preimage continuous_subtype_val⟩ g
  classical
  set v : M → Circle := fun x => if h : x ∈ P then u ⟨x, h⟩ * (Circle.exp (w ⟨x, h⟩))⁻¹ else 1
  have hvP (x : P) : v x = u x * (Circle.exp (w x))⁻¹ := dif_pos x.2
  have hvD : ∀ x ∈ D, v x = 1 := fun x hx => by
    rw [hvP ⟨x, hDP hx⟩, ← hg ⟨x, hx⟩, ← hw]
    exact mul_inv_cancel _
  have hv : Continuous v := by
    have h1 : ContinuousOn v P := continuousOn_iff_continuous_domRestrict.2 (by
      convert (by fun_prop : Continuous fun x => u x * (Circle.exp (w x))⁻¹) using 1
      exact funext hvP)
    have h2 : ContinuousOn v (closure Pᶜ) := continuousOn_const.congr fun x hx => by
      by_cases h : x ∈ P
      · exact hvD x (hf ⟨subset_closure h, by rwa [← mem_compl_iff, ← closure_compl]⟩)
      · exact dif_neg h
    rw [← continuousOn_univ]
    refine (h1.union_of_isClosed h2 hP.isClosed isClosed_closure).mono fun x _ => ?_
    exact or_iff_not_imp_left.2 fun h => subset_closure h
  obtain ⟨k, hk⟩ := hM ⟨v, hv⟩ (HasCompactMulSupport.intro hP fun x hx => dif_neg hx)
  refine ⟨⟨fun x => k x + w x, by fun_prop⟩, fun x => ?_⟩
  have h1 : Circle.exp (k x) = u x * (Circle.exp (w x))⁻¹ := (hk x).trans (hvP x)
  simp [Circle.exp_add, h1]

end Manifold3
