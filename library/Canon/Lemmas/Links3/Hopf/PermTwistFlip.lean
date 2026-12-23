/-
The twist of the group algebra of the symmetric group is not symmetric.
-/
import Canon.Lemmas.Hopf.PermTwist

/-!
# The flip of a twist of a group algebra

The twist `J = 1 + (σ - 1) ⊗ (τ - 1)` of the group algebra `ℚ[S₃]`, for the transpositions `σ = (0
1)` and `τ = (1 2)`, is not fixed by the exchange of the two tensor factors, and neither is its
square.
-/

open scoped TensorProduct

namespace Published3

namespace PermTwistFlip

open AdicAlgebra

/-- The flip of the two tensor factors of `ℚ[S₃] ⊗ ℚ[S₃]`. -/
noncomputable abbrev flip :
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐ[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  (Algebra.TensorProduct.comm ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
    (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toAlgHom

/-- The element `(σ - 1) ⊗ (τ - 1)` is not fixed by the flip. -/
theorem flip_elt_ne : flip Hopf.PermTwist.elt ≠ Hopf.PermTwist.elt := by
  intro h
  have h' := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (Hopf.PermTwist.coeffAt Hopf.PermTwist.σ)
      (Hopf.PermTwist.coeffAt Hopf.PermTwist.τ)) h
  change TensorProduct.lid ℚ ℚ (TensorProduct.map _ _
      ((Hopf.PermTwist.t - 1) ⊗ₜ[ℚ] (Hopf.PermTwist.s - 1))) =
    TensorProduct.lid ℚ ℚ (TensorProduct.map _ _
      ((Hopf.PermTwist.s - 1) ⊗ₜ[ℚ] (Hopf.PermTwist.t - 1))) at h'
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_sub, Hopf.PermTwist.coeffAt_s,
    Hopf.PermTwist.coeffAt_t, Hopf.PermTwist.coeffAt_one] at h'
  simp +decide at h'

/-- For `c ≠ 0` the element `1 + c (σ - 1) ⊗ (τ - 1)` is not fixed by the flip. -/
theorem flip_one_add_smul_elt_ne {c : ℚ} (hc : c ≠ 0) :
    flip (1 + c • Hopf.PermTwist.elt) ≠ 1 + c • Hopf.PermTwist.elt := by
  intro h
  rw [map_add, map_one, map_smul] at h
  exact flip_elt_ne (smul_right_injective _ hc (add_left_cancel h))

/-- The twist `J` is not fixed by the flip. -/
theorem flip_twist_ne : flip Hopf.PermTwist.twist.val ≠ Hopf.PermTwist.twist.val := by
  have h := flip_one_add_smul_elt_ne (c := 1) one_ne_zero
  rwa [one_smul] at h

/-- The square of the twist `J` is not fixed by the flip. -/
theorem flip_twist_mul_twist_ne :
    flip (Hopf.PermTwist.twist.val * Hopf.PermTwist.twist.val) ≠
      Hopf.PermTwist.twist.val * Hopf.PermTwist.twist.val := by
  have e : Hopf.PermTwist.twist.val * Hopf.PermTwist.twist.val =
      1 + (6 : ℚ) • Hopf.PermTwist.elt := by
    change (1 + Hopf.PermTwist.elt) * (1 + Hopf.PermTwist.elt) = _
    rw [mul_add, mul_one, add_mul, one_mul, Hopf.PermTwist.elt_mul_self]
    module
  rw [e]
  exact flip_one_add_smul_elt_ne (by norm_num)

/-- The twist `J` of `ℚ[S₃]`, as an invertible element of the completion at the zero ideal. -/
noncomputable def twist :
    (completion (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))ˣ :=
  Units.map (of (⊥ : Ideal ℚ) _).toMonoidHom Hopf.PermTwist.twist

/-- In the completion at the zero ideal the twist `J` is not fixed by the flip. -/
theorem map_flip_twist_ne : map ⊥ flip twist.val ≠ twist.val := by
  intro h
  exact flip_twist_ne (of_injective ⊥ _ ((map_of ⊥ flip Hopf.PermTwist.twist.val).symm.trans h))

/-- In the completion at the zero ideal the square of the twist `J` is not fixed by the flip. -/
theorem map_flip_twist_mul_twist_ne :
    map ⊥ flip (twist.val * twist.val) ≠ twist.val * twist.val := by
  intro h
  have e : twist.val * twist.val =
      of ⊥ _ (Hopf.PermTwist.twist.val * Hopf.PermTwist.twist.val) := (map_mul _ _ _).symm
  rw [e, map_of] at h
  exact flip_twist_mul_twist_ne (of_injective ⊥ _ h)

end PermTwistFlip

end Published3
