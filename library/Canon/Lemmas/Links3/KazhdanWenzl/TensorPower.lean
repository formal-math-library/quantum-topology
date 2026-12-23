/-
Endomorphisms on neighbouring factors of a tensor power of a module.
-/
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.Published3.KazhdanWenzl.Adjacent
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Neighbouring factors of a tensor power of a module

In the category of modules the tensor power `BraidRep.tensorPow` is the tensor power of Mathlib,
and an endomorphism on neighbouring factors is the same in both.

* `frontEquiv`: a tensor power with one more factor in front.
* `powEquiv`: the two tensor powers are isomorphic.
* `powEquiv_adjacent`: the isomorphism carries `adjacent` to `TensorPower.adjacentOperator`.
-/

namespace Published3.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep TensorPower

open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A tensor power with one more factor in front. -/
noncomputable def frontEquiv {n : ℕ} (e : N ≃ₗ[R] ⨂[R]^n M) : M ⊗[R] N ≃ₗ[R] ⨂[R]^(n + 1) M :=
  TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0).symm e ≪≫ₗ
    TensorPower.mulEquiv ≪≫ₗ TensorPower.cast R M (Nat.add_comm 1 n)

theorem frontEquiv_tmul {n : ℕ} (e : N ≃ₗ[R] ⨂[R]^n M) (x : M) (f : Fin n → M) :
    frontEquiv e (x ⊗ₜ[R] e.symm (PiTensorProduct.tprod R f)) =
      PiTensorProduct.tprod R (Fin.cons x f : Fin (n + 1) → M) := by
  have h : (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0).symm x =
      PiTensorProduct.tprod R fun _ => x := by
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
  simp only [frontEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, h,
    LinearEquiv.apply_symm_apply]
  have h₂ := tprod_mul_tprod R (fun _ : Fin 1 => x) f
  rw [gMul_def] at h₂
  refine (congrArg (TensorPower.cast R M (Nat.add_comm 1 n)) h₂).trans ?_
  rw [cast_tprod]
  congr 1
  funext j
  induction j using Fin.cases with
  | zero => simp [Fin.append, Fin.addCases]
  | succ j =>
    rw [Fin.cons_succ, ← Fin.append_right (fun _ : Fin 1 => x) f j]
    exact congrArg (Fin.append _ f) (Fin.ext (Nat.add_comm _ 1))

theorem frontEquiv_symm {n : ℕ} (e : N ≃ₗ[R] ⨂[R]^n M) (f : Fin (n + 1) → M) :
    (frontEquiv e).symm (PiTensorProduct.tprod R f) =
      f 0 ⊗ₜ[R] e.symm (PiTensorProduct.tprod R (Fin.tail f)) := by
  rw [LinearEquiv.symm_apply_eq, frontEquiv_tmul, Fin.cons_self_tail]

/-- Two vectors put into two places of a pure tensor, with one more factor in front. -/
theorem frontEquiv_insertTwo {n : ℕ} (e : N ≃ₗ[R] ⨂[R]^n M) {a b : Fin n} (h : a ≠ b)
    (h' : a.succ ≠ b.succ) (f : Fin (n + 1) → M) (z : M ⊗[R] M) :
    frontEquiv e (f 0 ⊗ₜ[R] e.symm (insertTwo h (Fin.tail f) z)) = insertTwo h' f z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
    rw [map_add, map_add, map_add, TensorProduct.tmul_add, map_add, hz, hw]
  | tmul x y =>
    rw [insertTwo_tmul, insertTwo_tmul, frontEquiv_tmul]
    congr 1
    rw [← Fin.tail_update_succ, ← Fin.tail_update_succ]
    refine Eq.trans ?_ (Fin.cons_self_tail (Function.update (Function.update f a.succ x) b.succ y))
    rw [Function.update_of_ne (Fin.succ_ne_zero b).symm, Function.update_of_ne
      (Fin.succ_ne_zero a).symm]

/-- Two vectors put into the first two places of a pure tensor. -/
theorem frontEquiv_assoc {n : ℕ} (e : N ≃ₗ[R] ⨂[R]^n M) (h : (0 : Fin (n + 2)) ≠ 1)
    (f : Fin (n + 2) → M) (z : M ⊗[R] M) :
    frontEquiv (frontEquiv e) (TensorProduct.assoc R M M N
      (z ⊗ₜ[R] e.symm (PiTensorProduct.tprod R (Fin.tail (Fin.tail f))))) = insertTwo h f z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hz, hw]
  | tmul x y =>
    have h₁ := frontEquiv_symm e (Fin.cons y (Fin.tail (Fin.tail f)))
    rw [Fin.cons_zero, Fin.tail_cons] at h₁
    rw [insertTwo_tmul, TensorProduct.assoc_tmul, ← h₁, frontEquiv_tmul]
    congr 1
    funext j
    induction j using Fin.cases with
    | zero => rw [Fin.cons_zero, Function.update_of_ne h, Function.update_self]
    | succ j =>
      rw [Fin.cons_succ]
      induction j using Fin.cases with
      | zero => exact (Function.update_self (β := fun _ => M) (1 : Fin (n + 2)) y _).symm
      | succ j =>
        rw [Fin.cons_succ, Function.update_of_ne, Function.update_of_ne]
        · rfl
        · exact Fin.succ_ne_zero _
        · exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)

/-- An operator on the first two factors. -/
theorem frontEquiv_first {n : ℕ} (e : N ≃ₗ[R] ⨂[R]^n M) (a : Module.End R (M ⊗[R] M))
    (t : M ⊗[R] (M ⊗[R] N)) :
    frontEquiv (frontEquiv e) (TensorProduct.assoc R M M N
      (a.rTensor N ((TensorProduct.assoc R M M N).symm t))) =
      adjacentOperator R M (n + 2) (0 : Fin (n + 1)) a (frontEquiv (frontEquiv e) t) := by
  obtain ⟨t, rfl⟩ := (frontEquiv (frontEquiv e)).symm.surjective t
  rw [LinearEquiv.apply_symm_apply]
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul]
    rw [adjacentOperator_tprod _ (a := 0) (b := 1) (by simp) rfl rfl,
      ← frontEquiv_assoc e, frontEquiv_symm, frontEquiv_symm, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An operator on later factors. -/
theorem frontEquiv_later {n : ℕ} (e : N ≃ₗ[R] ⨂[R]^(n + 1) M) (a : Module.End R (M ⊗[R] M))
    (i : Fin n) (φ : Module.End R N)
    (h : ∀ t, e (φ t) = adjacentOperator R M (n + 1) i a (e t)) (t : M ⊗[R] N) :
    frontEquiv e (φ.lTensor M t) =
      adjacentOperator R M (n + 2) i.succ a (frontEquiv e t) := by
  obtain ⟨t, rfl⟩ := (frontEquiv e).symm.surjective t
  rw [LinearEquiv.apply_symm_apply]
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul]
    have h₁ : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
    have h₂ := h (e.symm (PiTensorProduct.tprod R (Fin.tail f)))
    rw [LinearEquiv.apply_symm_apply, adjacentOperator_tprod _ h₁ rfl rfl,
      ← LinearEquiv.eq_symm_apply] at h₂
    rw [frontEquiv_symm, LinearMap.lTensor_tmul, h₂, frontEquiv_insertTwo e h₁
      fun h => h₁ (Fin.succ_injective _ h), adjacentOperator_tprod]
    · rfl
    · rfl
    · rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor power of a module in its monoidal category is the tensor power of Mathlib. -/
noncomputable def powEquiv (V : ModuleCat.{u} R) :
    (n : ℕ) → (tensorPow V n : ModuleCat.{u} R) ≃ₗ[R] ⨂[R]^n V
  | 0 => (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1 => frontEquiv (powEquiv V n)

/-- In the category of modules an endomorphism on neighbouring factors is the operator
`TensorPower.adjacentOperator`. -/
theorem powEquiv_adjacent (V : ModuleCat.{u} R) (a : V ⊗ V ⟶ V ⊗ V) :
    ∀ (n : ℕ) (i : Fin (n - 1)) (t : (tensorPow V n : ModuleCat.{u} R)),
      powEquiv V n ((adjacent a n i).hom t) =
        adjacentOperator R V n i a.hom (powEquiv V n t)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | n + 2, i, t => by
    induction i using Fin.cases with
    | zero => exact frontEquiv_first (powEquiv V n) a.hom t
    | succ i =>
      exact frontEquiv_later (powEquiv V (n + 1)) a.hom i _ (powEquiv_adjacent V a (n + 1) i) t

end Published3.KazhdanWenzl
