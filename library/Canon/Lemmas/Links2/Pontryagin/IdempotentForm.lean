/-
The universal Pontryagin form on idempotents is the official form of degree four.
-/
import Canon.Lemmas.Manifold.Pontryagin.UniversalForm
import Canon.Published2.ChernCharacter.IdempotentForm

/-!
# The Pontryagin form on idempotents

The proofs about the first Pontryagin class use the four-form `T(a (da)⁴)` on a finite-dimensional
real algebra. It is the official form for `k = 2`.

## Main results

* `Published2.Links.Pontryagin.idemForm_eq`
-/

namespace Published2.Links.Pontryagin

/-- **The universal Pontryagin form** is the official form `T(a (da)²ᵏ)` for `k = 2`. -/
theorem idemForm_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (T : A →L[ℝ] ℝ) (a : A) :
    Manifold.idemForm T a = Published2.ChernCharacter.idempotentForm T 2 a := by
  ext h
  rw [Manifold.idemForm_apply, Published2.ChernCharacter.idempotentForm,
    ContinuousMultilinearMap.alternatization_apply_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Units.smul_def, List.ofFn_succ, mul_assoc]

end Published2.Links.Pontryagin
