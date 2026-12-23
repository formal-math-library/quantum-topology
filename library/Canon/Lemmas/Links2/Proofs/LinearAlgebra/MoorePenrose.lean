import Canon.Lemmas.EulerStructure.Vect.LeftInverse
import Canon.Published2.LinearAlgebra.MoorePenrose

/-!
# The orthogonal left inverse as a Moore–Penrose inverse

`EulerVect.pinv A` is the map `(A* A)⁻¹ A*`, with the value `0` where `A* A` is not invertible. It
is the Moore–Penrose inverse of `A` exactly when `A` is injective or zero.

## Main results

* `Published2.Links.LinearAlgebra.isMoorePenroseInverse_iff_eq_pinv`: injective maps.
* `Published2.Links.LinearAlgebra.isMoorePenroseInverse_pinv_iff`: all maps.
-/

open ContinuousLinearMap EulerVect

open scoped InnerProductSpace

namespace Published2.Links.LinearAlgebra

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {A : V →L[ℝ] W}

/-- **Injective maps.** For every injective linear map `A` between finite-dimensional real inner
product spaces, `EulerVect.pinv A` is the one Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_iff_eq_pinv (hA : Function.Injective A) {B : W →L[ℝ] V} :
    Published2.LinearAlgebra.IsMoorePenroseInverse A B ↔ B = pinv A := by
  constructor
  · rintro ⟨h, -, hs, -⟩
    ext w
    refine (pinv_eq_of_inner_eq_zero hA fun v => ?_).symm
    have h1 : A (B (A v)) = A v := DFunLike.congr_fun h v
    have h2 : ⟪A v, A (B w)⟫_ℝ = ⟪A (B (A v)), w⟫_ℝ := by
      rw [← comp_apply A B w, ← adjoint_inner_left, hs, comp_apply]
    rw [inner_sub_right, h2, h1, sub_self]
  · rintro rfl
    have h1 : pinv A ∘L A = ContinuousLinearMap.id ℝ V := by
      ext v
      rw [comp_apply, pinv_apply hA, id_apply]
    have h2 (x y : W) : ⟪A (pinv A x), y⟫_ℝ = ⟪A (pinv A x), A (pinv A y)⟫_ℝ := by
      rw [← sub_eq_zero, ← inner_sub_right, inner_sub_apply_pinv hA]
    refine ⟨by rw [h1, comp_id], by rw [← comp_assoc, h1, id_comp], ?_, ?_⟩
    · refine ((eq_adjoint_iff _ _).2 fun x y => ?_).symm
      rw [comp_apply, comp_apply, h2, real_inner_comm, ← h2, real_inner_comm]
    · rw [h1]
      exact (eq_adjoint_iff _ _).2 (fun _ _ => rfl) |>.symm

/-- **All maps.** For every linear map `A` between finite-dimensional real inner product spaces,
`EulerVect.pinv A` is the Moore–Penrose inverse of `A` exactly when `A` is injective or zero. -/
theorem isMoorePenroseInverse_pinv_iff :
    Published2.LinearAlgebra.IsMoorePenroseInverse A (pinv A) ↔ Function.Injective A ∨ A = 0 := by
  by_cases hA : Function.Injective A
  · simp [hA, isMoorePenroseInverse_iff_eq_pinv hA]
  have h : pinv A = 0 := by
    rw [pinv, Ring.inverse_non_unit, zero_comp]
    refine fun hu => hA (Function.Injective.of_comp (f := adjoint A) ?_)
    exact (isUnit_iff_bijective.1 hu).1
  rw [h, or_iff_right hA]
  refine ⟨fun h' => ?_, ?_⟩
  · simpa using h'.1.symm
  · rintro rfl
    simp [Published2.LinearAlgebra.IsMoorePenroseInverse]

end Published2.Links.LinearAlgebra
