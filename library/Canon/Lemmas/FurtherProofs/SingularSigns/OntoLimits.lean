/-
Operators which gain regularity are onto between the limits in all sizes if they are onto.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.Limits

/-!
# Onto operators in all orders

An operator which gains regularity is onto exactly when it is so between the limits of good elements
in stronger sizes.

## Main results

* `FurtherProofs.Orbifold.IsGaining.mem_limitSpace`: solutions are regular.
* `FurtherProofs.Orbifold.IsGaining.surjective_iff`: **onto operators.**
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.Orbifold

variable {U V W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : U →ₗ[ℝ] W} {j : V →ₗ[ℝ] E}

/-- Good elements are limits of good elements in every size. -/
theorem mem_limitSpace (μ : Seminorm ℝ V) (v : V) : j v ∈ limitSpace j μ :=
  ⟨fun _ => v, tendsto_const_nhds, by simp⟩

variable [CompleteSpace W] [CompleteSpace E] {ν : ℕ → Seminorm ℝ U} {μ : ℕ → Seminorm ℝ V}
  {L : W →L[ℝ] E}

/-- **Solutions are regular.** -/
theorem IsGaining.mem_limitSpace (h : IsGaining i j ν μ L) {k : ℕ} {x : W}
    (hx : L x ∈ limitSpace j (μ k)) : x ∈ limitSpace i (ν (k + 1)) := by
  obtain ⟨C, hC⟩ := h.exists_limitSize_le k 0
  exact (hC 0 (fun u => ⟨0, by simp, fun m _ => by simp⟩) x (by simpa using hx)).1

/-- **The operator is onto** exactly when it is so from the limits of good elements in the size of
order `k + 1` to those in the size of order `k`. -/
theorem IsGaining.surjective_iff (h : IsGaining i j ν μ L) (k : ℕ) : Function.Surjective L ↔
    ∀ y ∈ limitSpace j (μ k), ∃ x ∈ limitSpace i (ν (k + 1)), L x = y := by
  refine ⟨fun hL y hy => ?_, fun hL => ?_⟩
  · obtain ⟨x, rfl⟩ := hL y
    exact ⟨x, h.mem_limitSpace hy, rfl⟩
  · refine Set.range_eq_univ.1 (h.isFredholm.isClosed_range.closure_eq.symm.trans
      (Dense.closure_eq (h.denseRange_right.mono ?_)))
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, -, hx⟩ := hL _ (FurtherProofs.Orbifold.mem_limitSpace (μ k) v)
    exact ⟨x, hx⟩

end FurtherProofs.Orbifold
