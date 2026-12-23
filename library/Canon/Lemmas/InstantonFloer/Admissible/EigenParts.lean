/-
The summands of an operator that vanishes, and the Euler characteristic of an odd space.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology

/-!
# Summands where the operator vanishes

Where an operator is zero all of the space has the eigenvalue zero.  Where everything is odd the
graded dimension is the dimension with the sign `-1`.

## Main results

* `InstantonFloer.Admissible.doubledEigenPart_zero`,
  `InstantonFloer.Admissible.doubledEigenPart_of_ne`: the summands of the operator zero.
* `InstantonFloer.Admissible.gradedDifference_eq`,
  `InstantonFloer.Admissible.gradedDifference_eq_neg`: the graded dimension of a space that is even,
  or odd.
-/

open Module

namespace InstantonFloer.Admissible

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The operator zero has the eigenvalue zero everywhere. -/
theorem maxGenEigenspace_zero : End.maxGenEigenspace (0 : End ℂ V) 0 = ⊤ :=
  eq_top_iff.2 fun _ _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩

/-- The operator zero has no other eigenvalue. -/
theorem maxGenEigenspace_zero_of_ne {c : ℂ} (hc : c ≠ 0) :
    End.maxGenEigenspace (0 : End ℂ V) c = ⊥ :=
  eq_bot_iff.2 fun v hv => by
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hv
    have h : (0 : End ℂ V) - c • 1 = (-c) • 1 := by rw [zero_sub, neg_smul]
    rw [h, smul_pow, one_pow, LinearMap.smul_apply, End.one_apply] at hk
    exact (smul_eq_zero.1 hk).resolve_left (pow_ne_zero k (neg_ne_zero.2 hc))

variable {S : Submodule ℂ V} {T : V →ₗ[ℂ] V}

/-- Where the operator is zero the part for the eigenvalue zero is everything. -/
theorem doubledEigenPart_zero (hT : T = 0) : doubledEigenPart S T 0 = S := by
  rw [doubledEigenPart, hT, Int.cast_zero, mul_zero, maxGenEigenspace_zero, inf_top_eq]

/-- The other parts are zero. -/
theorem doubledEigenPart_of_ne (hT : T = 0) {i : ℤ} (hi : i ≠ 0) : doubledEigenPart S T i = ⊥ := by
  rw [doubledEigenPart, hT, maxGenEigenspace_zero_of_ne (by simpa using hi), inf_bot_eq]

/-- Where everything is even the graded dimension is the dimension. -/
theorem gradedDifference_eq {P : ZMod 2 → Submodule ℂ V} (h0 : P 0 = ⊤) (h1 : P 1 = ⊥) :
    gradedDifference S P = finrank ℂ S := by
  rw [gradedDifference, h0, h1, inf_bot_eq, inf_top_eq, finrank_bot, Nat.cast_zero, sub_zero]

/-- Where everything is odd it is the dimension with the sign `-1`. -/
theorem gradedDifference_eq_neg {P : ZMod 2 → Submodule ℂ V} (h0 : P 0 = ⊥) (h1 : P 1 = ⊤) :
    gradedDifference S P = -finrank ℂ S := by
  rw [gradedDifference, h0, h1, inf_bot_eq, inf_top_eq, finrank_bot, Nat.cast_zero, zero_sub]

end InstantonFloer.Admissible
