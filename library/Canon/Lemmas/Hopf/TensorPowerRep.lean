import Canon.Hopf.TensorPowerRep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Tensor powers of a representation: values at special elements

The action of a bialgebra on the tensor power of a representation, at a group-like element and at
elements with `Δ x = x ⊗ g + 1 ⊗ x` or `Δ y = y ⊗ 1 + h ⊗ y` for a group-like `g` or `h`.

* `Hopf.tensorPowerRep_eq_map`: a group-like element acts in every factor.
* `Hopf.tensorPowerRep_eq_sum_right`, `Hopf.tensorPowerRep_eq_sum_left`: a skew-primitive element
  acts as a sum over the factors.
-/

open scoped TensorProduct

namespace Hopf

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] (ρ : A →ₐ[R] Module.End R V) {n : ℕ}

/-- The splitting of the last factor of a tensor power. -/
noncomputable def lastFactorEquiv (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]
    (n : ℕ) : (⨂[R]^n V) ⊗[R] V ≃ₗ[R] ⨂[R]^(n + 1) V :=
  (TensorProduct.congr (LinearEquiv.refl R _)
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm).trans TensorPower.mulEquiv

/-- The splitting puts the vector last. -/
theorem lastFactorEquiv_tmul (f : Fin n → V) (v : V) :
    lastFactorEquiv R V n (PiTensorProduct.tprod R f ⊗ₜ[R] v) =
      PiTensorProduct.tprod R (Fin.snoc f v) := by
  have h : (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm v =
      (PiTensorProduct.tprod R (fun _ => v) : ⨂[R]^1 V) := by
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rw [lastFactorEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, h,
    ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, Fin.append_right_eq_snoc]

/-- The action on one more factor. -/
theorem tensorPowerRep_succ_apply (a : A) (f : Fin n → V) (v : V) :
    tensorPowerRep ρ (n + 1) a (PiTensorProduct.tprod R (Fin.snoc f v)) =
      lastFactorEquiv R V n
        (tensorRep (tensorPowerRep ρ n) ρ a (PiTensorProduct.tprod R f ⊗ₜ[R] v)) := by
  rw [← lastFactorEquiv_tmul]
  simp [tensorPowerRep, lastFactorEquiv, LinearEquiv.conjAlgEquiv_apply]

/-- The action on no factor is by the counit. -/
theorem tensorPowerRep_zero_apply (a : A) (f : Fin 0 → V) :
    tensorPowerRep ρ 0 a (PiTensorProduct.tprod R f) =
      Bialgebra.counitAlgHom R A a • PiTensorProduct.tprod R f := by
  have h : (PiTensorProduct.tprod R f : ⨂[R]^0 V) =
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1 :=
    (LinearEquiv.eq_symm_apply _).2 (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) f)
  rw [h]
  simp [tensorPowerRep, trivialRep, LinearEquiv.conjAlgEquiv_apply]

/-- A group-like element acts in every factor. -/
theorem tensorPowerRep_eq_map {g : A} (hε : Bialgebra.counitAlgHom R A g = 1)
    (hΔ : Bialgebra.comulAlgHom R A g = g ⊗ₜ[R] g) :
    tensorPowerRep ρ n g = PiTensorProduct.map fun _ : Fin n => ρ g := by
  induction n with
  | zero =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, tensorPowerRep_zero_apply, hε, one_smul,
      PiTensorProduct.map_tprod]
    congr 1
    exact funext fun i => i.elim0
  | succ n ih =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    induction f using Fin.snocCases with
    | _ f v =>
      simp only [LinearMap.compMultilinearMap_apply, tensorPowerRep_succ_apply, tensorRep,
        AlgHom.comp_apply, hΔ, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, ih,
        PiTensorProduct.map_tprod, lastFactorEquiv_tmul]
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp

/-- An element with `Δ x = x ⊗ g + 1 ⊗ x`, on a pure tensor. -/
theorem tensorPowerRep_right_tprod {x g : A} (hxε : Bialgebra.counitAlgHom R A x = 0)
    (hxΔ : Bialgebra.comulAlgHom R A x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) (f : Fin n → V) :
    tensorPowerRep ρ n x (PiTensorProduct.tprod R f) = ∑ m : Fin n, PiTensorProduct.tprod R
      fun j => if j < m then f j else if j = m then ρ x (f j) else ρ g (f j) := by
  induction n with
  | zero => simp [tensorPowerRep_zero_apply, hxε]
  | succ n ih =>
    induction f using Fin.snocCases with
    | _ f v =>
      simp only [tensorPowerRep_succ_apply, tensorRep, AlgHom.comp_apply, hxΔ, map_add,
        Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, map_one,
        Module.End.one_apply, ih, TensorProduct.sum_tmul, map_sum, lastFactorEquiv_tmul]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [(Fin.castSucc_lt_last m).not_gt, (Fin.castSucc_lt_last m).ne']
        · intro j
          simp
      · congr 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.castSucc_lt_last]

/-- An element with `Δ y = y ⊗ 1 + h ⊗ y`, on a pure tensor. -/
theorem tensorPowerRep_left_tprod {y h : A} (hyε : Bialgebra.counitAlgHom R A y = 0)
    (hyΔ : Bialgebra.comulAlgHom R A y = y ⊗ₜ[R] 1 + h ⊗ₜ[R] y)
    (hε : Bialgebra.counitAlgHom R A h = 1) (hΔ : Bialgebra.comulAlgHom R A h = h ⊗ₜ[R] h)
    (f : Fin n → V) :
    tensorPowerRep ρ n y (PiTensorProduct.tprod R f) = ∑ m : Fin n, PiTensorProduct.tprod R
      fun j => if j < m then ρ h (f j) else if j = m then ρ y (f j) else f j := by
  induction n with
  | zero => simp [tensorPowerRep_zero_apply, hyε]
  | succ n ih =>
    induction f using Fin.snocCases with
    | _ f v =>
      simp only [tensorPowerRep_succ_apply, tensorRep, AlgHom.comp_apply, hyΔ, map_add,
        Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, map_one,
        Module.End.one_apply, ih, tensorPowerRep_eq_map ρ hε hΔ, PiTensorProduct.map_tprod,
        TensorProduct.sum_tmul, map_sum, lastFactorEquiv_tmul]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [(Fin.castSucc_lt_last m).not_gt, (Fin.castSucc_lt_last m).ne']
        · intro j
          simp
      · congr 1
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.castSucc_lt_last]

/-- An element with `Δ x = x ⊗ g + 1 ⊗ x` acts as the sum over the factors, with `g` to the
right. -/
theorem tensorPowerRep_eq_sum_right {x g : A} (hxε : Bialgebra.counitAlgHom R A x = 0)
    (hxΔ : Bialgebra.comulAlgHom R A x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) :
    tensorPowerRep ρ n x = ∑ m : Fin n, PiTensorProduct.map
      fun j => if j < m then LinearMap.id else if j = m then ρ x else ρ g := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, tensorPowerRep_right_tprod ρ hxε hxΔ,
    LinearMap.sum_apply, PiTensorProduct.map_tprod]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (funext fun j => ?_)
  split_ifs <;> rfl

/-- An element with `Δ y = y ⊗ 1 + h ⊗ y` acts as the sum over the factors, with `h` to the
left. -/
theorem tensorPowerRep_eq_sum_left {y h : A} (hyε : Bialgebra.counitAlgHom R A y = 0)
    (hyΔ : Bialgebra.comulAlgHom R A y = y ⊗ₜ[R] 1 + h ⊗ₜ[R] y)
    (hε : Bialgebra.counitAlgHom R A h = 1) (hΔ : Bialgebra.comulAlgHom R A h = h ⊗ₜ[R] h) :
    tensorPowerRep ρ n y = ∑ m : Fin n, PiTensorProduct.map
      fun j => if j < m then ρ h else if j = m then ρ y else LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, tensorPowerRep_left_tprod ρ hyε hyΔ hε hΔ,
    LinearMap.sum_apply, PiTensorProduct.map_tprod]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (funext fun j => ?_)
  split_ifs <;> rfl

end Hopf
