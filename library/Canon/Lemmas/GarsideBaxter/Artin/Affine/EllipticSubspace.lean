import Canon.Lemmas.GarsideBaxter.Artin.Affine.Basic

/-!
# Subspaces avoiding the null vector

For an irreducible affine Coxeter matrix a subspace that avoids `δ` is annihilated by a form in
the interior of the Tits cone, and the radical of the form is a line.

* `GarsideBaxter.exists_mem_interior_dotProduct_eq_zero`: the form.
* `GarsideBaxter.finrank_ker_cartanForm_le_one_of_isIrreducibleAffine`: the radical is a line.
-/

namespace GarsideBaxter

open Matrix Module

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- A subspace that avoids `δ` is annihilated by a form in the interior of the Tits cone. -/
theorem exists_mem_interior_dotProduct_eq_zero (hM : M.IsIrreducibleAffine)
    {S : Submodule ℝ (B → ℝ)} (hS : nullVector M ∉ S) :
    ∃ ξ ∈ interior M.titsCone, ∀ x ∈ S, ∑ r, x r * ξ r = 0 := by
  obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hS inferInstance
  have hφ0 : ∀ x ∈ S, φ x = 0 := fun x hx =>
    (Submodule.eq_bot_iff _).1 hφS _ (Submodule.mem_map_of_mem hx)
  have key : ∀ x, φ x = ∑ r, x r * φ (Pi.single r 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum]
  refine ⟨fun r => (φ (nullVector M))⁻¹ * φ (Pi.single r 1),
    (mem_interior_titsCone_iff_pos hM).2 ?_, fun x hx => ?_⟩
  · have h : (fun r => (φ (nullVector M))⁻¹ * φ (Pi.single r 1)) ⬝ᵥ nullVector M =
        (φ (nullVector M))⁻¹ * φ (nullVector M) := by
      rw [key (nullVector M), Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [h, inv_mul_cancel₀ hφ]
    exact one_pos
  · calc ∑ r, x r * ((φ (nullVector M))⁻¹ * φ (Pi.single r 1))
        = (φ (nullVector M))⁻¹ * φ x := by
          rw [key x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [hφ0 x hx, mul_zero]

/-- The radical of the form is at most a line. -/
theorem finrank_ker_cartanForm_le_one_of_isIrreducibleAffine (hM : M.IsIrreducibleAffine) :
    finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1 := by
  rw [ker_cartanForm_eq_span_nullVector hM]
  simpa using finrank_span_le_card (R := ℝ) ({nullVector M} : Set (B → ℝ))

end GarsideBaxter
