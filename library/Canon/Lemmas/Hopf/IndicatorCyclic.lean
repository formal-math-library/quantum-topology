/-
Cyclic shifts of tensor powers of a representation, and the first formula for indicators.
-/
import Canon.Lemmas.Hopf.TensorPowerRep
import Canon.Lemmas.Hopf.FrobeniusSchurTwo
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The cyclic shift on tensor powers of a representation

Let `ρ` be a representation of a bialgebra `A` on `V`, let `α` be the shift
`v₁ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁` of `V^{⊗m}`, and let `a` be an element of `A`.

* `Hopf.isRepHom_firstFactorEquiv`: the tensor power splits equivariantly at the first factor.
* `Hopf.trace_cyclicShift_comp_tensorPowerRep`: `tr (α ∘ a) = χ (a₁ a₂ ⋯ aₘ)`.
* `Hopf.cyclicShift_comp_tensorPowerRep`: `α` commutes with `a` when `Δ a` is symmetric.
* `Hopf.cyclicShift_mem_and_trace_restrict_eq`: for a left integral `Λ` with `ε Λ = 1` and
  symmetric coproduct, `α` preserves the invariants of `V^{⊗m}` and its trace there is
  `χ (Λ₁ ⋯ Λₘ)`.
-/

open Coalgebra WithConv
open scoped TensorProduct

namespace Hopf

section Shift

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V]

variable (R V) in
/-- The cyclic shift `v₁ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁` of a tensor power. -/
noncomputable def cyclicShift (m : ℕ) : (⨂[R]^m V) ≃ₗ[R] ⨂[R]^m V :=
  PiTensorProduct.reindex R (fun _ : Fin m => V) (finRotate m).symm

/-- The shift on a product tensor. -/
theorem cyclicShift_tprod {m : ℕ} (f : Fin m → V) :
    cyclicShift R V m (PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R (fun i => f (finRotate m i)) := by
  simp [cyclicShift]

/-- Rotating a tuple moves its first entry to the end. -/
theorem cons_comp_finRotate {X : Type*} {n : ℕ} (v : X) (f : Fin n → X) :
    (fun i => (Fin.cons v f : Fin (n + 1) → X) (finRotate (n + 1) i)) = Fin.snoc f v := by
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simp [Fin.coeSucc_eq_succ]

variable (R V) in
/-- The splitting of the first factor of a tensor power. -/
noncomputable def firstFactorEquiv (n : ℕ) : V ⊗[R] (⨂[R]^n V) ≃ₗ[R] ⨂[R]^(n + 1) V :=
  ((TensorProduct.comm R V (⨂[R]^n V)).trans (lastFactorEquiv R V n)).trans
    (cyclicShift R V (n + 1)).symm

/-- The splitting puts the vector first. -/
theorem firstFactorEquiv_tmul {n : ℕ} (v : V) (f : Fin n → V) :
    firstFactorEquiv R V n (v ⊗ₜ[R] PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R (Fin.cons v f) := by
  rw [firstFactorEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq, TensorProduct.comm_tmul, lastFactorEquiv_tmul, cyclicShift_tprod,
    cons_comp_finRotate]

variable (ρ : A →ₐ[R] Module.End R V)

/-- The last splitting intertwines the tensor product action with the action on the power. -/
theorem isRepHom_lastFactorEquiv (n : ℕ) :
    IsRepHom (tensorRep (tensorPowerRep ρ n) ρ) (tensorPowerRep ρ (n + 1))
      (lastFactorEquiv R V n).toLinearMap := by
  intro a
  ext x
  simp [tensorPowerRep, lastFactorEquiv, LinearEquiv.conjAlgEquiv_apply]

/-- The action on the empty tensor power is by the counit. -/
theorem tensorPowerRep_zero_eq (a : A) :
    tensorPowerRep ρ 0 a = counit (R := R) a • LinearMap.id := by
  ext f
  simp [tensorPowerRep_zero_apply]

/-- Tensoring on the right with the empty power acts in the first factor. -/
theorem tensorRep_tensorPowerRep_zero (a : A) :
    tensorRep ρ (tensorPowerRep ρ 0) a =
      TensorProduct.map (ρ a) (LinearMap.id : (⨂[R]^0 V) →ₗ[R] _) := by
  refine TensorProduct.ext' fun v t => ?_
  rw [tensorRep_eq_sum, LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul, tensorPowerRep_zero_eq, LinearMap.smul_apply,
    LinearMap.id_apply, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
  congr 1
  have h := congr(TensorProduct.rid R A $(Coalgebra.lTensor_counit_comul (R := R) a))
  rw [← (ℛ R a).eq] at h
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at h
  conv_rhs => rw [← h]
  simp [map_sum]

/-- Tensoring on the left with the empty power acts in the last factor. -/
theorem tensorRep_tensorPowerRep_zero_left (a : A) :
    tensorRep (tensorPowerRep ρ 0) ρ a =
      TensorProduct.map (LinearMap.id : (⨂[R]^0 V) →ₗ[R] _) (ρ a) := by
  refine TensorProduct.ext' fun t v => ?_
  rw [tensorRep_eq_sum, LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul, tensorPowerRep_zero_eq, LinearMap.smul_apply,
    LinearMap.id_apply, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
  congr 1
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R a)]
  simp [map_sum]

/-- The tensor power splits equivariantly at the first factor. -/
theorem isRepHom_firstFactorEquiv (n : ℕ) :
    IsRepHom (tensorRep ρ (tensorPowerRep ρ n)) (tensorPowerRep ρ (n + 1))
      (firstFactorEquiv R V n).toLinearMap := by
  induction n with
  | zero =>
    have e : (firstFactorEquiv R V 0).toLinearMap =
        (lastFactorEquiv R V 0).toLinearMap ∘ₗ (TensorProduct.comm R V _).toLinearMap := by
      ext v f
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, LinearMap.compMultilinearMap_apply,
        LinearMap.comp_apply, TensorProduct.comm_tmul, firstFactorEquiv_tmul,
        lastFactorEquiv_tmul]
      congr 1
      ext i
      fin_cases i
      rfl
    rw [e]
    refine IsRepHom.comp (isRepHom_lastFactorEquiv ρ 0) ?_
    intro a
    rw [tensorRep_tensorPowerRep_zero, tensorRep_tensorPowerRep_zero_left]
    exact TensorProduct.ext' fun v t => rfl
  | succ n ih =>
    have hl : IsRepHom (tensorRep ρ (tensorPowerRep ρ (n + 1)))
        (tensorRep ρ (tensorRep (tensorPowerRep ρ n) ρ))
        (TensorProduct.map LinearMap.id (lastFactorEquiv R V n).symm.toLinearMap) :=
      (IsRepHom.id ρ).tensor (IsRepHom.symm (isRepHom_lastFactorEquiv ρ n))
    have ha : IsRepHom (tensorRep ρ (tensorRep (tensorPowerRep ρ n) ρ))
        (tensorRep (tensorRep ρ (tensorPowerRep ρ n)) ρ)
        (TensorProduct.assoc R V (⨂[R]^n V) V).symm.toLinearMap :=
      IsRepHom.symm (isRepHom_assoc ρ (tensorPowerRep ρ n) ρ)
    have h := (isRepHom_lastFactorEquiv ρ (n + 1)).comp
      ((ih.tensor (IsRepHom.id ρ)).comp (ha.comp hl))
    convert h using 1
    refine TensorProduct.ext' fun v t => ?_
    obtain ⟨x, rfl⟩ := (lastFactorEquiv R V n).surjective t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.symm_apply_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul s w =>
      simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        LinearMap.id_apply]
      induction s using PiTensorProduct.induction_on with
      | smul_tprod c f =>
        simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul,
          firstFactorEquiv_tmul, lastFactorEquiv_tmul, Fin.cons_snoc_eq_snoc_cons]
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add,
          hs, ht]

/-- The shift commutes with the action of an element with symmetric coproduct. -/
theorem cyclicShift_comp_tensorPowerRep {a : A}
    (hc : TensorProduct.comm R A A (comul a) = comul a) (m : ℕ) :
    (cyclicShift R V m).toLinearMap ∘ₗ tensorPowerRep ρ m a =
      tensorPowerRep ρ m a ∘ₗ (cyclicShift R V m).toLinearMap := by
  cases m with
  | zero => ext f; simp [tensorPowerRep_zero_apply, cyclicShift_tprod]
  | succ n =>
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (firstFactorEquiv R V n).surjective y
    have e : ∀ x, cyclicShift R V (n + 1) (firstFactorEquiv R V n x) =
        lastFactorEquiv R V n (TensorProduct.comm R V _ x) := fun x => by
      simp [firstFactorEquiv]
    have h1 : tensorPowerRep ρ (n + 1) a (firstFactorEquiv R V n x) =
        firstFactorEquiv R V n (tensorRep ρ (tensorPowerRep ρ n) a x) :=
      ((isRepHom_firstFactorEquiv ρ n).apply a x).symm
    have h2 : ∀ z, tensorPowerRep ρ (n + 1) a (lastFactorEquiv R V n z) =
        lastFactorEquiv R V n (tensorRep (tensorPowerRep ρ n) ρ a z) :=
      fun z => ((isRepHom_lastFactorEquiv ρ n).apply a z).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, e, h2]
    congr 1
    clear h1 h2 e
    rw [tensorRep_eq_extTensorRep, tensorRep_eq_extTensorRep]
    conv_rhs => rw [← hc]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v t =>
      generalize comul (R := R) a = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s u hs hu => simp only [map_add, LinearMap.add_apply, hs, hu]
      | tmul b c => simp

end Shift

section Trace

variable {R A V : Type*} [CommRing R] [Ring A] [Bialgebra R A]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- `tr ((id ⊗ flip) ∘ (B ⊗ g)) = tr ((id ⊗ g) ∘ B)` on `(T ⊗ V) ⊗ V`. -/
theorem trace_flipLast_comp_map {T : Type*} [AddCommGroup T] [Module R T] [Module.Free R T]
    [Module.Finite R T] (g : Module.End R V) (B : Module.End R (T ⊗[R] V)) :
    LinearMap.trace R _
        (((TensorProduct.assoc R T V V).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.comm R V V).toLinearMap ∘ₗ
              (TensorProduct.assoc R T V V).toLinearMap) ∘ₗ TensorProduct.map B g) =
      LinearMap.trace R _ (TensorProduct.map LinearMap.id g ∘ₗ B) := by
  obtain ⟨z, rfl⟩ := (homTensorHomEquiv R T V T V).surjective B
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, TensorProduct.map_add_left, LinearMap.comp_add, hx, hy]
  | tmul P Q =>
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
    have e : ((TensorProduct.assoc R T V V).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.comm R V V).toLinearMap ∘ₗ
          (TensorProduct.assoc R T V V).toLinearMap) ∘ₗ
            TensorProduct.map (TensorProduct.map P Q) g =
        (TensorProduct.assoc R T V V).symm.conj
          (TensorProduct.map P ((TensorProduct.comm R V V).toLinearMap ∘ₗ
            TensorProduct.map Q g)) := by
      refine TensorProduct.ext_threefold fun t v w => ?_
      simp [LinearEquiv.conj_apply_apply]
    rw [e, LinearMap.trace_conj', LinearMap.trace_tensorProduct', trace_comm_comp_map,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.trace_tensorProduct',
      LinearMap.trace_mul_comm, Module.End.mul_eq_comp]

/-- A tensor power of a finite free module is finite and free. -/
theorem free_finite_tensorPower (n : ℕ) :
    Module.Free R (⨂[R]^n V) ∧ Module.Finite R (⨂[R]^n V) := by
  induction n with
  | zero =>
    exact ⟨.of_equiv (PiTensorProduct.isEmptyEquiv (Fin 0)).symm,
      .equiv (PiTensorProduct.isEmptyEquiv (Fin 0)).symm⟩
  | succ n ih =>
    obtain ⟨_, _⟩ := ih
    exact ⟨.of_equiv (lastFactorEquiv R V n), .equiv (lastFactorEquiv R V n)⟩

variable (ρ : A →ₐ[R] Module.End R V)

omit [Module.Free R V] [Module.Finite R V] in
/-- The shift of `n + 2` factors is the shift of the first `n + 1` followed by the flip of the
last two. -/
theorem cyclicShift_succ_lastFactorEquiv (n : ℕ) (x : (⨂[R]^(n + 1) V) ⊗[R] V) :
    cyclicShift R V (n + 2) (lastFactorEquiv R V (n + 1) x) =
      lastFactorEquiv R V (n + 1)
        (TensorProduct.map (lastFactorEquiv R V n).toLinearMap LinearMap.id
          ((TensorProduct.assoc R _ V V).symm
            (TensorProduct.map LinearMap.id (TensorProduct.comm R V V).toLinearMap
              (TensorProduct.assoc R _ V V
                (TensorProduct.map ((lastFactorEquiv R V n).symm.toLinearMap ∘ₗ
                  (cyclicShift R V (n + 1)).toLinearMap) LinearMap.id x))))) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s w =>
    induction s using PiTensorProduct.induction_on with
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
    | smul_tprod c f =>
      obtain ⟨v, h, rfl⟩ : ∃ v h, f = Fin.cons v h := ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
      have e : (lastFactorEquiv R V n).symm (PiTensorProduct.tprod R (Fin.snoc h v)) =
          PiTensorProduct.tprod R h ⊗ₜ[R] v := by
        rw [LinearEquiv.symm_apply_eq, lastFactorEquiv_tmul]
      simp only [← TensorProduct.smul_tmul', map_smul, lastFactorEquiv_tmul, TensorProduct.map_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_coe, cyclicShift_tprod, cons_comp_finRotate, e,
        TensorProduct.assoc_tmul, LinearMap.id_apply, TensorProduct.comm_tmul,
        TensorProduct.assoc_symm_tmul, ← Fin.cons_snoc_eq_snoc_cons]

/-- The trace of the shift after the action of `a` on the first `n` factors and `g` on the last
one is `tr (ρ (a₁ ⋯ aₙ) g)`. -/
theorem trace_cyclicShift_comp_conj (n : ℕ) (a : A) (g : Module.End R V) :
    LinearMap.trace R _ ((cyclicShift R V (n + 1)).toLinearMap ∘ₗ
        (lastFactorEquiv R V n).conj (TensorProduct.map (tensorPowerRep ρ n a) g)) =
      LinearMap.trace R V (ρ (sweedlerPower R A n a) * g) := by
  induction n generalizing a g with
  | zero =>
    have h1 : (cyclicShift R V 1).toLinearMap = LinearMap.id := by
      ext f
      simp [cyclicShift_tprod]
      congr 1
      ext i
      fin_cases i
      rfl
    obtain ⟨_, _⟩ := free_finite_tensorPower (R := R) (V := V) 0
    have h0 : LinearMap.trace R (⨂[R]^0 V) LinearMap.id = 1 := by
      rw [← LinearMap.trace_conj' LinearMap.id (PiTensorProduct.isEmptyEquiv (Fin 0)),
        LinearEquiv.conj_id, LinearMap.trace_eq_matrix_trace R (Module.Basis.singleton Unit R),
        LinearMap.toMatrix_id, Matrix.trace_one, Fintype.card_unit, Nat.cast_one]
    rw [h1, LinearMap.id_comp, LinearMap.trace_conj', tensorPowerRep_zero_eq,
      TensorProduct.map_smul_left, map_smul, LinearMap.trace_tensorProduct', h0, one_mul,
      sweedlerPower, pow_zero, LinearMap.convOne_apply, AlgHom.commutes, smul_eq_mul,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  | succ n ih =>
    obtain ⟨_, _⟩ := free_finite_tensorPower (R := R) (V := V) n
    obtain ⟨_, _⟩ := free_finite_tensorPower (R := R) (V := V) (n + 1)
    set L := lastFactorEquiv R V n
    have hC : ∀ X : Module.End R (⨂[R]^(n + 1) V),
        LinearMap.trace R _ ((cyclicShift R V (n + 2)).toLinearMap ∘ₗ
          (lastFactorEquiv R V (n + 1)).conj (TensorProduct.map X g)) =
        LinearMap.trace R _ (TensorProduct.map LinearMap.id g ∘ₗ
          (L.symm.toLinearMap ∘ₗ (cyclicShift R V (n + 1)).toLinearMap ∘ₗ X ∘ₗ L.toLinearMap)) := by
      intro X
      rw [← trace_flipLast_comp_map g]
      conv_rhs => rw [← LinearMap.trace_conj' (R := R) (M := (⨂[R]^n V ⊗[R] V) ⊗[R] V)
        (N := ⨂[R]^(n + 2) V) _ ((TensorProduct.congr L (LinearEquiv.refl R V)).trans
          (lastFactorEquiv R V (n + 1)))]
      congr 1
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := (lastFactorEquiv R V (n + 1)).surjective y
      obtain ⟨z, rfl⟩ := (TensorProduct.congr L (LinearEquiv.refl R V)).surjective x
      simp only [LinearEquiv.conj_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        cyclicShift_succ_lastFactorEquiv]
      congr 1
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u w =>
        simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearEquiv.refl_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
        generalize (TensorProduct.assoc R (⨂[R]^n V) V V).symm _ = q
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul p r => simp [L]
    rw [hC, LinearMap.trace_comp_comm']
    have hX : L.symm.toLinearMap ∘ₗ (cyclicShift R V (n + 1)).toLinearMap ∘ₗ
        tensorPowerRep ρ (n + 1) a ∘ₗ L.toLinearMap ∘ₗ TensorProduct.map LinearMap.id g =
        L.symm.conj ((cyclicShift R V (n + 1)).toLinearMap ∘ₗ
          L.conj (tensorRep (tensorPowerRep ρ n) ρ a ∘ₗ TensorProduct.map LinearMap.id g)) := by
      ext t v
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, L,
        LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
      congr 2
      exact ((isRepHom_lastFactorEquiv ρ n).apply a _).symm
    simp only [LinearMap.comp_assoc]
    rw [hX, LinearMap.trace_conj', tensorRep_eq_sum]
    rw [← Module.End.mul_eq_comp (∑ i ∈ _, _), Finset.sum_mul, map_sum, ← Module.End.mul_eq_comp,
      Finset.mul_sum, map_sum]
    simp only [Module.End.mul_eq_comp]
    have hterm : ∀ p q : A, LinearMap.trace R _ ((cyclicShift R V (n + 1)).toLinearMap ∘ₗ
        L.conj (TensorProduct.map (tensorPowerRep ρ n p) (ρ q) ∘ₗ
          TensorProduct.map LinearMap.id g)) =
        LinearMap.trace R V (ρ (sweedlerPower R A n p * q) * g) := fun p q => by
      rw [map_mul ρ, mul_assoc, ← ih p (ρ q * g)]
      congr 3
      exact TensorProduct.ext' fun _ _ => rfl
    rw [Finset.sum_congr rfl fun x _ => hterm _ _, ← map_sum, ← Finset.sum_mul, ← map_sum,
      ← Module.End.mul_eq_comp]
    rw [sweedlerPower, sweedlerPower, pow_succ, (ℛ R a).convMul_apply]
    simp

/-- **The trace of the shift.** `tr (α ∘ a) = χ (a₁ a₂ ⋯ aₘ)` on `V^{⊗m}`, `m ≥ 1`. -/
theorem trace_cyclicShift_comp_tensorPowerRep {m : ℕ} (hm : 1 ≤ m) (a : A) :
    LinearMap.trace R _ ((cyclicShift R V m).toLinearMap ∘ₗ tensorPowerRep ρ m a) =
      LinearMap.trace R V (ρ (sweedlerPower R A m a)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have h : tensorPowerRep ρ (n + 1) a =
      (lastFactorEquiv R V n).conj (tensorRep (tensorPowerRep ρ n) ρ a) := by
    ext x
    simp [tensorPowerRep, lastFactorEquiv, LinearEquiv.conjAlgEquiv_apply,
      LinearEquiv.conj_apply_apply]
  rw [h, tensorRep_eq_sum, map_sum, ← Module.End.mul_eq_comp, Finset.mul_sum, map_sum]
  simp only [Module.End.mul_eq_comp]
  simp only [trace_cyclicShift_comp_conj, ← map_mul ρ, ← map_sum]
  rw [sweedlerPower, sweedlerPower, pow_succ, (ℛ R a).convMul_apply]
  simp

end Trace

section Invariants

variable {k A V : Type*} [Field k] [Ring A] [Bialgebra k A] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- **The first formula for indicators.** For a left integral `Λ` with `ε Λ = 1` and symmetric
coproduct, the shift of `V^{⊗m}` maps the invariants to themselves and has trace
`χ (Λ₁ ⋯ Λₘ)` on them. Here `W` is the space of invariants and `α` the shift. -/
theorem cyclicShift_mem_and_trace_restrict_eq (ρ : A →ₐ[k] Module.End k V) {Λ : A}
    (hl : ∀ x, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1)
    (hc : TensorProduct.comm k A A (comul Λ) = comul Λ) {m : ℕ} (hm : 1 ≤ m)
    (α : Module.End k (⨂[k]^m V))
    (hα : ∀ f : Fin m → V, α (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun i => f (finRotate m i)))
    (W : Submodule k (⨂[k]^m V))
    (hW : ∀ x, x ∈ W ↔ ∀ h, tensorPowerRep ρ m h x = counit (R := k) h • x) :
    ∃ h : ∀ x ∈ W, α x ∈ W,
      LinearMap.trace k W (α.restrict h) =
        LinearMap.trace k V (ρ (sweedlerPower k A m Λ)) := by
  obtain rfl : α = (cyclicShift k V m).toLinearMap := by
    ext f
    simp [hα, cyclicShift_tprod]
  have hP : ∀ x, tensorPowerRep ρ m Λ x ∈ W := fun x => (hW _).2 fun h => by
    rw [← Module.End.mul_apply, ← map_mul, hl, map_smul, LinearMap.smul_apply]
  have hfix : ∀ x ∈ W, tensorPowerRep ρ m Λ x = x := fun x hx => by
    rw [(hW x).1 hx, h1, one_smul]
  have hcomm := LinearMap.congr_fun (cyclicShift_comp_tensorPowerRep ρ hc m)
  have hmem : ∀ x ∈ W, (cyclicShift k V m).toLinearMap x ∈ W := fun x hx => by
    have h := hcomm x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hfix x hx] at h
    exact h ▸ hP _
  refine ⟨hmem, ?_⟩
  rw [← trace_cyclicShift_comp_tensorPowerRep ρ hm,
    ← LinearMap.trace_restrict_eq_of_forall_mem W
      ((cyclicShift k V m).toLinearMap ∘ₗ tensorPowerRep ρ m Λ) fun x => hmem _ (hP x)]
  congr 1
  ext ⟨x, hx⟩
  simp [hfix x hx]

end Invariants

end Hopf
