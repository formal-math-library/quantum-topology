import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.HalfPlaneBraids

/-!
# The permutation of a loop

A loop of a braid can be followed so that at its end the points are in the order of the permutation
of the braid.

## Main result

* `SeidelSmith.exists_isBraidLoop_toPerm`
-/

open Braid Function Set SymplecticKhovanov

namespace SeidelSmith

/-- **Loops with the permutation of their braid.** -/
theorem exists_isBraidLoop_toPerm {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) (h0 : ∑ k, t k = 0)
    (β : BraidGroup m) :
    ∃ γ, IsBraidLoop t β γ ∧ γ 1 = fun k => (t (BraidGroup.toPerm m β k) : ℂ) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective β
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  change ∃ γ, IsBraidLoop t (BraidGroup.mk m (FreeGroup.mk w)) γ ∧
    γ 1 = fun k => (t (BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk w)) k) : ℂ)
  induction w with
  | nil =>
    refine ⟨_, isBraidLoop_one ht h0, funext fun k => ?_⟩
    have h : BraidGroup.mk m (FreeGroup.mk []) = 1 := rfl
    rw [h, map_one, Equiv.Perm.one_apply]
  | cons x w ih =>
    obtain ⟨γ', h', h1⟩ := ih
    obtain ⟨i, b⟩ := x
    have hij : (⟨i.val, by omega⟩ : Fin m).val + 1 = (⟨i.val + 1, by omega⟩ : Fin m).val := rfl
    obtain ⟨κ, τ, hκ, hτ, -, k2⟩ := exists_isBraidLoop_mul ht (isBraidLoop_turn ht h0 hij (b := b))
      h'
    have hσ : BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk [(i, b)])) =
        Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
      cases b
      · exact (BraidGroup.toPerm_σ_inv i).trans (BraidGroup.toPerm_σ_eq_swap i)
      · exact BraidGroup.toPerm_σ_eq_swap i
    have e : BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk w)) = τ :=
      Equiv.ext fun k => ht.injective (Complex.ofReal_injective (congrFun (h1.symm.trans hτ) k))
    rw [← map_mul, FreeGroup.mul_mk] at hκ
    refine ⟨κ, hκ, ?_⟩
    have hc : BraidGroup.mk m (FreeGroup.mk ((i, b) :: w)) =
        BraidGroup.mk m (FreeGroup.mk [(i, b)]) * BraidGroup.mk m (FreeGroup.mk w) := by
      rw [← map_mul, FreeGroup.mul_mk]
      rfl
    rw [k2 1 (by norm_num), show (2 * 1 - 1 : ℝ) = 1 by norm_num, Real.smoothTransition.one,
      turn_one (by simp [Fin.ext_iff]), hc, map_mul, hσ, e]
    rfl

end SeidelSmith
