/-
Smooth partitions of unity which a finite group of diffeomorphisms preserves.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Invariant partitions of unity

## Main results

* `FurtherProofs.PropertyP.exists_invariant_partition`: a partition of unity on an invariant
  closed set by functions which a finite group of diffeomorphisms preserves.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {G : Type*} [Group G] [Finite G] [MulAction G M]

/-- **An invariant partition of unity** on an invariant closed set, subordinate to finitely many
invariant open sets. -/
theorem exists_invariant_partition (h : ∀ g : G, ContMDiff I I ∞ fun x : M => g • x) {L : Set M}
    (hL : IsClosed L) (hLG : ∀ (g : G), ∀ x ∈ L, g • x ∈ L) {ν : Type*} [Fintype ν] {U : ν → Set M}
    (hU : ∀ k, IsOpen (U k)) (hUG : ∀ k (g : G), ∀ x ∈ U k, g • x ∈ U k) (hLU : L ⊆ ⋃ k, U k) :
    ∃ w : ν → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (w k) ∧ (∀ x, 0 ≤ w k x) ∧
      (∀ (g : G) (x : M), w k (g • x) = w k x) ∧ tsupport (w k) ⊆ U k) ∧
      ∀ x ∈ L, ∑ k, w k x = 1 := by
  have := Fintype.ofFinite G
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hL U hU hLU
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun k x => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, f k (g • x),
    fun k => ⟨?_, fun x => ?_, fun g x => ?_, ?_⟩, fun x hx => ?_⟩
  · exact contMDiff_const.mul (ContMDiff.sum fun g _ => (f k).contMDiff.comp (h g))
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => f.nonneg k _)
  · refine congrArg _ ((Finset.sum_congr rfl fun g' _ => ?_).trans
      (Equiv.sum_comp (Equiv.mulRight g) fun g' => f k (g' • x)))
    rw [Equiv.coe_mulRight, mul_smul]
  · have hcl : IsClosed (⋃ g : G, (fun x => g • x) ⁻¹' tsupport (f k)) :=
      isClosed_iUnion_of_finite fun g => (isClosed_tsupport _).preimage (h g).continuous
    refine (closure_minimal (fun x hx => ?_) hcl).trans (iUnion_subset fun g x hx => ?_)
    · by_contra hn
      refine hx ?_
      have h1 : ∑ g : G, f k (g • x) = 0 := Finset.sum_eq_zero fun g _ =>
        image_eq_zero_of_notMem_tsupport fun hg => hn (mem_iUnion.2 ⟨g, hg⟩)
      simp only [h1, mul_zero]
    · have h1 := hUG k g⁻¹ _ (hf k hx)
      rwa [inv_smul_smul] at h1
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ g : G, ∑ k, f k (g • x) = 1 := fun g => by
      rw [← finsum_eq_sum_of_fintype]
      exact f.sum_eq_one (hLG g x hx)
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hc

end FurtherProofs.PropertyP
