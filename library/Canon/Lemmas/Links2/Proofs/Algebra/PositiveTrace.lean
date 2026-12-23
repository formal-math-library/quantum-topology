import Canon.Algebra.Star.PositiveTrace
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteSystem.Moments

/-!
# Positive traces

The proofs about subfactors use tracial functionals `Canon.PositiveTrace` on a `⋆`-algebra with
`φ (a⋆ a) ≥ 0`.  The official positive traces `LinearMap.IsPositiveTrace` are positive definite.

## Main results

* `isPositiveTrace_iff`: a functional with `φ (a⋆ a) ≥ 0` is an official positive trace exactly when
  it is faithful.
* `faithfulEquiv`: the official positive traces are the faithful ones among the others.
* `exists_not_isPositiveTrace`: faithfulness does not follow.
-/

open scoped ComplexOrder ComplexConjugate

namespace Published2.Links.PositiveTrace

universe u

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A positive tracial functional `φ` on a `⋆`-algebra is an official positive trace exactly when it
is faithful, that is, when `φ (a⋆ a) = 0` only for `a = 0`. -/
theorem isPositiveTrace_iff [StarModule ℂ A] (φ : Canon.PositiveTrace A) :
    φ.toLinearMap.IsPositiveTrace ↔ ∀ a, φ.toLinearMap (star a * a) = 0 → a = 0 := by
  refine ⟨fun h a ha => by_contra fun h0 => ?_, fun h => ⟨φ.tracial, φ.map_star, fun a ha => ?_⟩⟩
  · have := h.pos a h0
    rw [h.map_mul_comm, ha] at this
    exact this.false
  · rw [φ.tracial]
    exact lt_of_le_of_ne (φ.nonneg a) fun h0 => ha (h a h0.symm)

/-- The official positive traces on a `⋆`-algebra are the faithful positive tracial functionals:
both have the same underlying linear functional. -/
def faithfulEquiv [StarModule ℂ A] :
    {l : A →ₗ[ℂ] ℂ // l.IsPositiveTrace} ≃
      {φ : Canon.PositiveTrace A // ∀ a, φ.toLinearMap (star a * a) = 0 → a = 0} where
  toFun l := ⟨⟨l.1, l.2.map_mul_comm, fun a => by
      rcases eq_or_ne a 0 with rfl | ha
      · rw [mul_zero, map_zero]
      · rw [l.2.map_mul_comm]
        exact (l.2.pos a ha).le⟩,
    fun a ha => by_contra fun h0 => (ha ▸ l.2.map_mul_comm a (star a) ▸ l.2.pos a h0).false⟩
  invFun φ := ⟨φ.1.toLinearMap, (isPositiveTrace_iff φ.1).2 φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Some positive tracial functional is no official positive trace: the first coordinate on the
`⋆`-algebra `ℂ × ℂ` vanishes at `(0, 1)⋆ (0, 1)`. -/
theorem exists_not_isPositiveTrace :
    ∃ φ : Canon.PositiveTrace (ℂ × ℂ), ¬ φ.toLinearMap.IsPositiveTrace := by
  refine ⟨⟨LinearMap.fst ℂ ℂ ℂ, fun a b => mul_comm a.1 b.1, fun a => star_mul_self_nonneg a.1⟩,
    fun h => ?_⟩
  have := h.pos (0, 1) (by simp)
  simp at this

end Published2.Links.PositiveTrace
