/-
A twist of the group algebra of the symmetric group on three letters.
-/
import Canon.Lemmas.Hopf.AdicExamples
import Canon.Lemmas.Hopf.TensorCubeForm
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# A twist of a group algebra that does not commute with the comultiplication

The group algebra `ℚ[S₃]` of the symmetric group on three letters is a cocommutative bialgebra
that is not commutative. For the transpositions `σ = (0 1)` and `τ = (1 2)` the element
`J = 1 + (σ - 1) ⊗ (τ - 1)` of `ℚ[S₃] ⊗ ℚ[S₃]` is invertible, with inverse
`1 - (σ - 1) ⊗ (τ - 1) / 5`, and is normalised by the counit on both sides, so it is a twist.
It does not commute with `Δ σ = σ ⊗ σ`, and neither does its square: conjugating the
comultiplication by `J` changes it, and conjugating by `J` and by `J⁻¹` give different results.
-/

open scoped TensorProduct

namespace Hopf

namespace PermTwist

/-- The transposition `(0 1)` of three letters. -/
def σ : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

/-- The transposition `(1 2)` of three letters. -/
def τ : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

/-- The element `σ` of the group algebra `ℚ[S₃]`. -/
noncomputable def s : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) σ

/-- The element `τ` of the group algebra `ℚ[S₃]`. -/
noncomputable def t : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) τ

/-- The square of `σ` is `1`. -/
theorem s_mul_s : s * s = 1 := by
  rw [s, ← map_mul, σ, Equiv.swap_mul_self, map_one]

/-- The square of `τ` is `1`. -/
theorem t_mul_t : t * t = 1 := by
  rw [t, ← map_mul, τ, Equiv.swap_mul_self, map_one]

/-- The square of `σ - 1` is `-2 (σ - 1)`. -/
theorem s_sub_one_mul_self : (s - 1) * (s - 1) = (-2 : ℚ) • (s - 1) := by
  have e : (s - 1) * (s - 1) = s * s - s - s + 1 := by noncomm_ring
  rw [e, s_mul_s]
  module

/-- The square of `τ - 1` is `-2 (τ - 1)`. -/
theorem t_sub_one_mul_self : (t - 1) * (t - 1) = (-2 : ℚ) • (t - 1) := by
  have e : (t - 1) * (t - 1) = t * t - t - t + 1 := by noncomm_ring
  rw [e, t_mul_t]
  module

/-- The element `(σ - 1) ⊗ (τ - 1)` of `ℚ[S₃] ⊗ ℚ[S₃]`. -/
noncomputable def elt :
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  (s - 1) ⊗ₜ[ℚ] (t - 1)

/-- The square of `(σ - 1) ⊗ (τ - 1)` is four times itself. -/
theorem elt_mul_self : elt * elt = (4 : ℚ) • elt := by
  rw [elt, Algebra.TensorProduct.tmul_mul_tmul, s_sub_one_mul_self, t_sub_one_mul_self,
    TensorProduct.smul_tmul_smul]
  norm_num

/-- The invertible element `J = 1 + (σ - 1) ⊗ (τ - 1)` of `ℚ[S₃] ⊗ ℚ[S₃]`, with inverse
`1 - (σ - 1) ⊗ (τ - 1) / 5`. -/
noncomputable def twist :
    (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))ˣ where
  val := 1 + elt
  inv := 1 - (1 / 5 : ℚ) • elt
  val_inv := by
    have e : (1 + elt) * (1 - (1 / 5 : ℚ) • elt) =
        1 + elt - (1 / 5 : ℚ) • elt - (1 / 5 : ℚ) • (elt * elt) := by
      rw [mul_sub, mul_one, add_mul, one_mul, mul_smul_comm, ← sub_sub]
    rw [e, elt_mul_self]
    module
  inv_val := by
    have e : (1 - (1 / 5 : ℚ) • elt) * (1 + elt) =
        1 + elt - (1 / 5 : ℚ) • elt - (1 / 5 : ℚ) • (elt * elt) := by
      rw [mul_add, mul_one, sub_mul, one_mul, smul_mul_assoc]
      abel
    rw [e, elt_mul_self]
    module

/-- The counit of `ℚ[S₃]` sends `σ - 1` to `0`. -/
theorem counit_s_sub_one :
    Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) (s - 1) = 0 := by
  rw [map_sub, map_one, s, MonoidAlgebra.of_apply]
  change Coalgebra.counit (MonoidAlgebra.single σ (1 : ℚ)) - 1 = 0
  rw [MonoidAlgebra.counit_single]
  simp

/-- The counit of `ℚ[S₃]` sends `τ - 1` to `0`. -/
theorem counit_t_sub_one :
    Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) (t - 1) = 0 := by
  rw [map_sub, map_one, t, MonoidAlgebra.of_apply]
  change Coalgebra.counit (MonoidAlgebra.single τ (1 : ℚ)) - 1 = 0
  rw [MonoidAlgebra.counit_single]
  simp

/-- The element `J` is normalised on the left: `(ε ⊗ id)(J) = 1`. -/
theorem lid_map_counit_twist :
    Algebra.TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) twist.val) = 1 := by
  change Algebra.TensorProduct.lid ℚ _ (Algebra.TensorProduct.map _ _ (1 + elt)) = 1
  rw [map_add, map_add, map_one, map_one, elt, Algebra.TensorProduct.map_tmul,
    counit_s_sub_one, TensorProduct.zero_tmul, map_zero, add_zero]

/-- The element `J` is normalised on the right: `(id ⊗ ε)(J) = 1`. -/
theorem rid_map_counit_twist :
    Algebra.TensorProduct.rid ℚ ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (Algebra.TensorProduct.map (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) twist.val) = 1 := by
  change Algebra.TensorProduct.rid ℚ ℚ _ (Algebra.TensorProduct.map _ _ (1 + elt)) = 1
  rw [map_add, map_add, map_one, map_one, elt, Algebra.TensorProduct.map_tmul,
    counit_t_sub_one, TensorProduct.tmul_zero, map_zero, add_zero]

/-- The comultiplication of `ℚ[S₃]` sends `σ` to `σ ⊗ σ`. -/
theorem comul_s :
    Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) s = s ⊗ₜ[ℚ] s :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℚ) (A := ℚ) σ).comul_eq_tmul_self

/-- The linear form on `ℚ[S₃]` that takes the coefficient of the permutation `x`. -/
noncomputable def coeffAt (x : Equiv.Perm (Fin 3)) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₗ[ℚ] ℚ :=
  Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The coefficient of `x` in the permutation `y` is `1` when `y = x` and `0` otherwise. -/
theorem coeffAt_of (x y : Equiv.Perm (Fin 3)) :
    coeffAt x (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) y) = if y = x then 1 else 0 := by
  rw [MonoidAlgebra.of_apply]
  change Finsupp.single y (1 : ℚ) x = _
  rw [Finsupp.single_apply]

/-- The element `(σ - 1) ⊗ (τ - 1)` does not commute with `σ ⊗ σ`. -/
theorem elt_mul_ne : elt * s ⊗ₜ[ℚ] s ≠ s ⊗ₜ[ℚ] s * elt := by
  intro h
  have h' := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (coeffAt 1) (coeffAt (τ * σ))) h
  have e1 : (s - 1) * s = 1 - s := by
    rw [sub_mul, s_mul_s, one_mul]
  have e2 : s * (s - 1) = 1 - s := by
    rw [mul_sub, s_mul_s, mul_one]
  have e3 : (t - 1) * s = MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (τ * σ) - s := by
    rw [sub_mul, one_mul, map_mul]
    rfl
  have e4 : s * (t - 1) = MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (σ * τ) - s := by
    rw [mul_sub, mul_one, map_mul]
    rfl
  have c1 : coeffAt 1 (1 - s) = 1 := by
    rw [map_sub, ← map_one (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3))), s, coeffAt_of,
      coeffAt_of, if_pos rfl, if_neg (by decide), sub_zero]
  have c2 : coeffAt (τ * σ) (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (τ * σ) - s) = 1 := by
    rw [map_sub, s, coeffAt_of, coeffAt_of, if_pos rfl, if_neg (by decide), sub_zero]
  have c3 : coeffAt (τ * σ) (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (σ * τ) - s) = 0 := by
    rw [map_sub, s, coeffAt_of, coeffAt_of, if_neg (by decide), if_neg (by decide), sub_zero]
  rw [elt, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, e1, e2, e3,
    e4, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    TensorProduct.lid_tmul, c1, c2, c3] at h'
  norm_num at h'

/-- For `c ≠ 0` the element `1 + c (σ - 1) ⊗ (τ - 1)` does not commute with `σ ⊗ σ`. -/
theorem one_add_smul_elt_mul_ne {c : ℚ} (hc : c ≠ 0) :
    (1 + c • elt) * s ⊗ₜ[ℚ] s ≠ s ⊗ₜ[ℚ] s * (1 + c • elt) := by
  intro h
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at h
  exact elt_mul_ne (smul_right_injective _ hc (add_left_cancel h))

/-- The element `J` does not commute with `Δ σ = σ ⊗ σ`. -/
theorem twist_mul_ne : twist.val * s ⊗ₜ[ℚ] s ≠ s ⊗ₜ[ℚ] s * twist.val := by
  have h := one_add_smul_elt_mul_ne (c := 1) one_ne_zero
  rwa [one_smul] at h

/-- The square of `J` does not commute with `Δ σ = σ ⊗ σ`. -/
theorem twist_mul_twist_mul_ne :
    twist.val * twist.val * s ⊗ₜ[ℚ] s ≠ s ⊗ₜ[ℚ] s * (twist.val * twist.val) := by
  have e : twist.val * twist.val = 1 + (6 : ℚ) • elt := by
    change (1 + elt) * (1 + elt) = _
    rw [mul_add, mul_one, add_mul, one_mul, elt_mul_self]
    module
  rw [e]
  exact one_add_smul_elt_mul_ne (by norm_num)

/-- The element `σ` of the group algebra is not `1`. -/
theorem s_ne_one : s ≠ 1 := by
  intro h
  have h' := congrArg (coeffAt 1) h
  rw [← map_one (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3))), s, coeffAt_of, coeffAt_of,
    if_neg (by decide), if_pos rfl] at h'
  exact zero_ne_one h'

/-- The counit of `ℚ[S₃]` sends `σ` to `1`. -/
theorem counit_s : Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) s = 1 := by
  have h := counit_s_sub_one
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- The invertible element `1 ⊗ σ` of `ℚ[S₃] ⊗ ℚ[S₃]`, its own inverse. It is normalised by
the counit on the right but not on the left. -/
noncomputable def oneTmul :
    (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))ˣ where
  val := 1 ⊗ₜ[ℚ] s
  inv := 1 ⊗ₜ[ℚ] s
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, s_mul_s]
    rfl
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, s_mul_s]
    rfl

/-- The invertible element `σ ⊗ 1` of `ℚ[S₃] ⊗ ℚ[S₃]`, its own inverse. It is normalised by
the counit on the left but not on the right. -/
noncomputable def tmulOne :
    (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))ˣ where
  val := s ⊗ₜ[ℚ] 1
  inv := s ⊗ₜ[ℚ] 1
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, s_mul_s]
    rfl
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, s_mul_s]
    rfl

/-- `(ε ⊗ id)(1 ⊗ σ) = σ`. -/
theorem lid_map_counit_oneTmul :
    Algebra.TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) oneTmul.val) = s := by
  change Algebra.TensorProduct.lid ℚ _ (Algebra.TensorProduct.map _ _ (1 ⊗ₜ[ℚ] s)) = s
  rw [Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.lid_tmul, one_smul]
  rfl

/-- `(id ⊗ ε)(1 ⊗ σ) = 1`. -/
theorem rid_map_counit_oneTmul :
    Algebra.TensorProduct.rid ℚ ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (Algebra.TensorProduct.map (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) oneTmul.val) = 1 := by
  change Algebra.TensorProduct.rid ℚ ℚ _ (Algebra.TensorProduct.map _ _ (1 ⊗ₜ[ℚ] s)) = 1
  rw [Algebra.TensorProduct.map_tmul, counit_s, Algebra.TensorProduct.rid_tmul, one_smul]
  rfl

/-- `(ε ⊗ id)(σ ⊗ 1) = 1`. -/
theorem lid_map_counit_tmulOne :
    Algebra.TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) tmulOne.val) = 1 := by
  change Algebra.TensorProduct.lid ℚ _ (Algebra.TensorProduct.map _ _ (s ⊗ₜ[ℚ] 1)) = 1
  rw [Algebra.TensorProduct.map_tmul, counit_s, Algebra.TensorProduct.lid_tmul, one_smul]
  rfl

/-- `(id ⊗ ε)(σ ⊗ 1) = σ`. -/
theorem rid_map_counit_tmulOne :
    Algebra.TensorProduct.rid ℚ ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (Algebra.TensorProduct.map (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) tmulOne.val) = s := by
  change Algebra.TensorProduct.rid ℚ ℚ _ (Algebra.TensorProduct.map _ _ (s ⊗ₜ[ℚ] 1)) = s
  rw [Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.rid_tmul, one_smul]
  rfl

/-- The comultiplication of `ℚ[S₃]` sends `τ` to `τ ⊗ τ`. -/
theorem comul_t :
    Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) t = t ⊗ₜ[ℚ] t :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℚ) (A := ℚ) τ).comul_eq_tmul_self

/-- The coefficient of `x` in `1` is `1` when `x = 1` and `0` otherwise. -/
theorem coeffAt_one (x : Equiv.Perm (Fin 3)) :
    coeffAt x (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = if 1 = x then 1 else 0 := by
  rw [← map_one (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3))), coeffAt_of]

/-- The coefficient of `x` in `σ`. -/
theorem coeffAt_s (x : Equiv.Perm (Fin 3)) : coeffAt x s = if σ = x then 1 else 0 :=
  coeffAt_of x σ

/-- The coefficient of `x` in `τ`. -/
theorem coeffAt_t (x : Equiv.Perm (Fin 3)) : coeffAt x t = if τ = x then 1 else 0 :=
  coeffAt_of x τ

/-- The coefficient of `x` in `τ σ`. -/
theorem coeffAt_t_mul_s (x : Equiv.Perm (Fin 3)) :
    coeffAt x (t * s) = if τ * σ = x then 1 else 0 := by
  rw [t, s, ← map_mul, coeffAt_of]

/-- The coefficient of `x` in `σ τ`. -/
theorem coeffAt_s_mul_t (x : Equiv.Perm (Fin 3)) :
    coeffAt x (s * t) = if σ * τ = x then 1 else 0 := by
  rw [t, s, ← map_mul, coeffAt_of]

/-- The element `J` is not a cocycle: `(id ⊗ Δ)(J) (1 ⊗ J) ≠ (Δ ⊗ id)(J) (J ⊗ 1)` in the
threefold tensor power of `ℚ[S₃]`. -/
theorem comulLast_twist_mul_ne_map_comul_twist_mul :
    comulLast (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
          (Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) twist.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
          MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐ[ℚ]
            MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
          (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) twist.val ≠
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
          (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) twist.val *
        (Algebra.TensorProduct.includeLeft :
          MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐ[ℚ]
            (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ]
              MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) twist.val := by
  intro h
  have h' := formThree_eq_of_comulLast_mul_eq_map_comul_mul
    (Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) comul_t comul_s h
    (coeffAt σ) (coeffAt (σ * τ)) (coeffAt τ)
  simp only [mul_sub, sub_mul, mul_one, map_sub, s_mul_s, t_mul_t, coeffAt_s, coeffAt_t,
    coeffAt_one, coeffAt_t_mul_s, coeffAt_s_mul_t] at h'
  simp +decide at h'

section Completion

open AdicAlgebra

variable (I : Ideal ℚ)

/-- In the completion, the image of `J` is normalised on the left for the counit of the group
algebra. -/
theorem map_lid_counit_of_twist :
    map I ((Algebra.TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toAlgHom.comp
      (Algebra.TensorProduct.map
        (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).counit
        (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))))
      (Units.map (of I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val = 1 :=
  (map_of I _ twist.val).trans ((congrArg (of I _) lid_map_counit_twist).trans (map_one _))

/-- In the completion, the image of `J` is normalised on the right for the counit of the group
algebra. -/
theorem map_rid_counit_of_twist :
    map I ((Algebra.TensorProduct.rid ℚ ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).counit))
      (Units.map (of I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val = 1 :=
  (map_of I _ twist.val).trans ((congrArg (of I _) rid_map_counit_twist).trans (map_one _))

/-- The comultiplication of the group algebra, read in the completion, sends `σ` to the image
of `σ ⊗ σ`. -/
theorem ofBialgebra_comul_s :
    (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul s =
      of I _ (s ⊗ₜ[ℚ] s) :=
  congrArg (of I _) comul_s

/-- For the algebraic tensor product, the image of `J` does not commute with `Δ σ`. -/
theorem of_twist_mul_ne :
    (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val *
      (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul s ≠
    (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul s *
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val := by
  rw [ofBialgebra_comul_s, coe_units_map_of, ← map_mul, ← map_mul]
  exact fun h => twist_mul_ne (of_injective ⊥ _ h)

/-- For the algebraic tensor product, the square of the image of `J` does not commute with
`Δ σ`. -/
theorem of_twist_mul_of_twist_mul_ne :
    (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val *
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val *
      (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul s ≠
    (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul s *
      ((Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val *
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val) := by
  rw [ofBialgebra_comul_s, coe_units_map_of, ← map_mul, ← map_mul, ← map_mul]
  exact fun h => twist_mul_twist_mul_ne (of_injective ⊥ _ h)

/-- In the completion, the image of `1 ⊗ σ` is normalised on the right. -/
theorem map_rid_counit_of_oneTmul :
    map I ((Algebra.TensorProduct.rid ℚ ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
        (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).counit))
      (Units.map (of I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom oneTmul).val = 1 :=
  (map_of I _ oneTmul.val).trans ((congrArg (of I _) rid_map_counit_oneTmul).trans (map_one _))

/-- For the algebraic tensor product, the image of `1 ⊗ σ` is not normalised on the left. -/
theorem map_lid_counit_of_oneTmul_ne :
    map (⊥ : Ideal ℚ)
        ((Algebra.TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toAlgHom.comp
          (Algebra.TensorProduct.map (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
            (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).counit
          (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))))
        (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
          MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom oneTmul).val ≠ 1 := by
  intro h
  have h' := (map_of ⊥ _ oneTmul.val).symm.trans (h.trans (map_one (of ⊥ _)).symm)
  exact s_ne_one (lid_map_counit_oneTmul.symm.trans (of_injective ⊥ _ h'))

/-- In the completion, the image of `σ ⊗ 1` is normalised on the left. -/
theorem map_lid_counit_of_tmulOne :
    map I ((Algebra.TensorProduct.lid ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toAlgHom.comp
      (Algebra.TensorProduct.map
        (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).counit
        (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))))
      (Units.map (of I (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom tmulOne).val = 1 :=
  (map_of I _ tmulOne.val).trans ((congrArg (of I _) lid_map_counit_tmulOne).trans (map_one _))

/-- For the algebraic tensor product, the image of `σ ⊗ 1` is not normalised on the right. -/
theorem map_rid_counit_of_tmulOne_ne :
    map (⊥ : Ideal ℚ)
        ((Algebra.TensorProduct.rid ℚ ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
            (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
              (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).counit))
        (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
          MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom tmulOne).val ≠ 1 := by
  intro h
  have h' := (map_of ⊥ _ tmulOne.val).symm.trans (h.trans (map_one (of ⊥ _)).symm)
  exact s_ne_one (rid_map_counit_tmulOne.symm.trans (of_injective ⊥ _ h'))

/-- For the algebraic tensor product, the image of `J` is not a cocycle: the images of
`(id ⊗ Δ)(J) (1 ⊗ J)` and of `(Δ ⊗ id)(J) (J ⊗ 1)` in the threefold tensor power differ. -/
theorem of_comulRight_twist_mul_ne_of_comulLeft_twist_mul :
    comulRight (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
          (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
            (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul
          (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
            MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val *
        oneTensor (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
          (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
            MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val ≠
      comulLeft (⊥ : Ideal ℚ)
          (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
            (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul
          (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
            MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val *
        tensorOne (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
          (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
            MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val := by
  intro h
  rw [AdicQuasiBialgebra.ofBialgebra_comul] at h
  simp only [comulRight_of_comp, comulLeft_of_comp, oneTensor, tensorOne, coe_units_map_of,
    map_of, ← map_mul] at h
  exact comulLast_twist_mul_ne_map_comul_twist_mul (of_injective ⊥ _ h)

end Completion

end PermTwist

end Hopf
