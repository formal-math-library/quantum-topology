/-
The trace of a separating tracial vector.
-/
import Canon.Published2.TracialVector
import Canon.Subfactor.Factor

/-!
# The trace of a separating tracial vector

A vector is a separating tracial vector of a von Neumann algebra exactly when its vector functional
is a faithful normal tracial state.
-/

open scoped InnerProductSpace

namespace Published2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A vector is a separating tracial vector exactly when its vector functional is a normal faithful
tracial state. -/
theorem isSeparatingTracialVector_iff_isTrace (M : VonNeumannAlgebra H) (ξ : H) :
    IsSeparatingTracialVector M ξ ↔ M.IsTrace fun x => ⟪ξ, x ξ⟫_ℂ := by
  have hn : ⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ = 1 ↔ ‖ξ‖ = 1 := by
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg ξ) two_ne_zero, ← RCLike.ofReal_pow]
    exact Complex.ofReal_eq_one
  have hs : ∀ x : H →L[ℂ] H, ⟪ξ, (star x * x) ξ⟫_ℂ = 0 ↔ x ξ = 0 := fun x => by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero]
  constructor
  · intro h
    refine ⟨⟨fun n => if n = 0 then ξ else 0, ?_, fun x _ => ?_⟩, hn.mpr h.norm_eq_one,
      h.inner_mul_comm, fun x hx e => h.eq_zero x hx ((hs x).mp e)⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp_all
    · rw [tsum_eq_single 0 fun n hn => by simp [hn]]
      simp
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨hn.mp h1, h2, fun x hx e => h3 x hx ((hs x).mpr e)⟩

end Published2
