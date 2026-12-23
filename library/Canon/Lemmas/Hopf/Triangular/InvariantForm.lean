/-
Invariant forms in the convolution algebra of the transmuted coalgebra.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.ComulOperator
import Canon.Lemmas.Hopf.DualBraidedIntegral
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.Maschke
import Canon.Lemmas.Hopf.Triangular.TransmutedPower

/-!
# Invariant forms and traces

Let `R` be a triangular structure on an involutory Hopf algebra `A` and `lam` its normalised
regular character. The forms `lam ∘ (id ^ m)`, powers taken in the transmuted coalgebra, are
invariant idempotents; they are the forms `Hopf.Triangular.powForm hR m`.

* `Hopf.Triangular.powForm_mul_self`: they are idempotent.
* `Hopf.Triangular.traceForm_rTensor_mul_braidLeft`: traces of products of the two kinds of
  operators on `V ⊗ A`.
-/

open Coalgebra TensorProduct HopfAlgebra WithConv
open LinearMap (mulLeft mulRight)

namespace Hopf.Triangular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}
variable (hR : IsTriangular k R)
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The transmuted coalgebra is finite-dimensional with `A`. -/
instance [FiniteDimensional k A] : FiniteDimensional k (Transmuted hR) :=
  inferInstanceAs (FiniteDimensional k A)

/-- A form times the unit, in any convolution algebra. -/
noncomputable abbrev scalar (B : Type*) [Ring B] [Algebra k B] :
    WithConv (Transmuted hR →ₗ[k] k) →+* WithConv (Transmuted hR →ₗ[k] B) :=
  convComp hR (Algebra.ofId k B)

/-- `scalar` is preserved by algebra maps. -/
theorem convComp_scalar {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
    (f : B →ₐ[k] B') (ψ : WithConv (Transmuted hR →ₗ[k] k)) :
    convComp hR f (scalar hR B ψ) = scalar hR B' ψ :=
  (ev hR).injective <| LinearMap.ext fun c => by simp

/-- `scalar` into the field is the identity. -/
theorem scalar_self (ψ : WithConv (Transmuted hR →ₗ[k] k)) : scalar hR k ψ = ψ :=
  (ev hR).injective <| LinearMap.ext fun c => by simp

/-- The forms which are invariant under the adjoint action. -/
noncomputable def invariantForms : Subring (WithConv (Transmuted hR →ₗ[k] k)) where
  carrier := {ψ | IsAdInvariant k (ev hR ψ)}
  mul_mem' := fun {f g} hf hg x y => by
    simp only [ev_mul, dualBraidedComul_adjoint hR.toIsUniversalRMatrix]
    induction dualBraidedComul R y using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, mul_add, hu, hv]
    | tmul u v =>
      have e : counit (R := k) x = ∑ i ∈ (ℛ k x).index,
          counit (R := k) ((ℛ k x).left i) * counit (R := k) ((ℛ k x).right i) := by
        conv_lhs => rw [← sum_counit_smul (ℛ k x)]
        simp
      rw [e, ← (ℛ k x).eq, Finset.sum_mul]
      simp only [map_sum, LinearMap.sum_apply, adjointPair_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, hf _ u, hg _ v]
      exact Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
  one_mem' := fun x y => by simp [ev_one, counit_adjoint_apply]
  add_mem' := fun {f g} hf hg x y => by simp [hf x y, hg x y, mul_add]
  zero_mem' := fun x y => by simp
  neg_mem' := fun {f} hf x y => by simp [hf x y]

/-- Invariant forms commute with every form. -/
theorem commute_of_mem {ψ : WithConv (Transmuted hR →ₗ[k] k)} (hψ : ψ ∈ invariantForms hR)
    (φ : WithConv (Transmuted hR →ₗ[k] k)) : Commute ψ φ := by
  have h := commute_ofId (B := k) hψ φ
  rwa [scalar_self] at h

variable (k A) in
/-- The regular character divided by the dimension. -/
noncomputable def lam : A →ₗ[k] k := (Module.finrank k A : k)⁻¹ • traceFunctional k A

/-- `m ↦ lam ∘ (id ^ m)`. -/
noncomputable def powForm (m : ℕ) : WithConv (Transmuted hR →ₗ[k] k) :=
  (ev hR).symm (lam k A ∘ₗ ev hR (toSelf hR ^ m))

/-- The value of `powForm`. -/
@[simp] theorem ev_powForm (m : ℕ) :
    ev hR (powForm hR m) = lam k A ∘ₗ ev hR (toSelf hR ^ m) :=
  (ev hR).apply_symm_apply _

/-- Equivariant maps into `End V` are closed under sums. -/
theorem IsEquivariant.add {ρ : A →ₐ[k] Module.End k V}
    {β γ : WithConv (Transmuted hR →ₗ[k] Module.End k V)} (hβ : IsEquivariant hR ρ β)
    (hγ : IsEquivariant hR ρ γ) : IsEquivariant hR ρ (β + γ) := by
  intro h c
  simp [mul_add, hβ h c, hγ h c, LinearMap.add_comp, TensorProduct.map_add_left]

/-- Equivariant maps into `End V` are closed under scalar multiples. -/
theorem IsEquivariant.smul {ρ : A →ₐ[k] Module.End k V}
    {β : WithConv (Transmuted hR →ₗ[k] Module.End k V)} (hβ : IsEquivariant hR ρ β) (a : k) :
    IsEquivariant hR ρ (a • β) := by
  intro h c
  simp [hβ h c, LinearMap.smul_comp, TensorProduct.map_smul_left]

/-- Equivariant maps into `End V` are closed under finite sums. -/
theorem IsEquivariant.sum {ρ : A →ₐ[k] Module.End k V} {ι : Type*} {t : Finset ι}
    {β : ι → WithConv (Transmuted hR →ₗ[k] Module.End k V)}
    (h : ∀ i ∈ t, IsEquivariant hR ρ (β i)) : IsEquivariant hR ρ (∑ i ∈ t, β i) :=
  Finset.sum_induction β (IsEquivariant hR ρ) (fun _ _ => IsEquivariant.add hR)
    (fun h c => by simp) h

/-- The linear form `tr ∘ β` of a map `β` into `End V`. -/
noncomputable def traceForm :
    WithConv (Transmuted hR →ₗ[k] Module.End k V) →ₗ[k] WithConv (Transmuted hR →ₗ[k] k) :=
  (ev hR).symm.toLinearMap ∘ₗ LinearMap.llcomp k A (Module.End k V) k (LinearMap.trace k V) ∘ₗ
    (ev hR).toLinearMap

/-- The value of `traceForm`. -/
@[simp] theorem ev_traceForm (β : WithConv (Transmuted hR →ₗ[k] Module.End k V)) :
    ev hR (traceForm hR β) = LinearMap.trace k V ∘ₗ ev hR β :=
  (ev hR).apply_symm_apply _

/-- `traceForm` is linear over the forms. -/
theorem traceForm_mul_scalar (β : WithConv (Transmuted hR →ₗ[k] Module.End k V))
    (ψ : WithConv (Transmuted hR →ₗ[k] k)) :
    traceForm hR (β * scalar hR (Module.End k V) ψ) = traceForm hR β * ψ := by
  refine (ev hR).injective (LinearMap.ext fun c => ?_)
  rw [ev_traceForm, LinearMap.comp_apply, ev_mul, ev_mul]
  induction dualBraidedComul R c using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y z =>
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]

/-- The trace of the operator of `x` on `A ⊗ V` depends on the form `tr ∘ x` alone, linearly. -/
theorem trace_comulOperator_eq {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k A]
    [FiniteDimensional k V] [FiniteDimensional k W]
    (x : WithConv (Transmuted hR →ₗ[k] Module.End k V))
    (y : WithConv (Transmuted hR →ₗ[k] Module.End k W)) (a : k)
    (h : traceForm hR x = a • traceForm hR y) :
    LinearMap.trace k _ (comulOperator k (Transmuted hR) V x) =
      a * LinearMap.trace k _ (comulOperator k (Transmuted hR) W y) := by
  rw [trace_comulOperator, trace_comulOperator]
  have e : LinearMap.trace k V ∘ₗ x.ofConv = a • (LinearMap.trace k W ∘ₗ y.ofConv) :=
    congrArg (ev hR) h
  rw [e, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul, map_smul, smul_eq_mul]

section Involutive

/-- `lam` is invariant under the adjoint action. -/
theorem isAdInvariant_lam (hS : IsInvolutory k A) : IsAdInvariant k (lam k A) := by
  rw [isAdInvariant_iff_apply_mul_comm]
  intro x y
  simp only [lam, LinearMap.smul_apply, traceFunctional_apply, hS x,
    antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
  congr 1
  rw [show mulLeft k (x * y) = mulLeft k x * mulLeft k y from
      LinearMap.ext fun z => mul_assoc x y z,
    show mulLeft k (y * x) = mulLeft k y * mulLeft k x from
      LinearMap.ext fun z => mul_assoc y x z,
    LinearMap.trace_mul_comm]

/-- The forms `powForm hR m` are invariant. -/
theorem powForm_mem (hS : IsInvolutory k A) (m : ℕ) : powForm hR m ∈ invariantForms hR := by
  intro x y
  simp only [ev_powForm, LinearMap.comp_apply, (isAdjointHom_toSelf.pow m) x y]
  exact isAdInvariant_lam hS x _

variable [FiniteDimensional k A] [CharZero k]

/-- `lam 1 = 1`. -/
theorem lam_one (hS : IsInvolutory k A) [Nontrivial A] : lam k A 1 = 1 := by
  simp only [lam, LinearMap.smul_apply, traceFunctional_one_of_involutive hS, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')

/-- `powForm hR m` is the unit when the `m`-th power of the identity is. -/
theorem powForm_eq_one (hS : IsInvolutory k A) [Nontrivial A] {m : ℕ}
    (h : toSelf hR ^ m = 1) : powForm hR m = 1 :=
  (ev hR).injective <| LinearMap.ext fun c => by
    simp [h, ev_one, Algebra.algebraMap_eq_smul_one, lam_one hS]

/-- The forms `powForm hR m` are idempotent. -/
theorem powForm_mul_self (hS : IsInvolutory k A) [Nontrivial A] (m : ℕ) :
    powForm hR m * powForm hR m = powForm hR m := by
  refine (ev hR).injective (LinearMap.ext fun c => ?_)
  have hlam : ∀ x : A, TensorProduct.rid k A ((lam k A).lTensor A (comul x)) =
      lam k A x • (1 : A) := by
    intro x
    simp only [lam, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
      rid_lTensor_traceFunctional_comul hS.bijective x, smul_eq_mul, smul_smul]
  have h2 : ∀ x : A, LinearMap.mul' k k
      (TensorProduct.map (lam k A) (lam k A) (dualBraidedComul R x)) = lam k A x := by
    intro x
    have e := congrArg (lam k A)
      (hR.toIsUniversalRMatrix.lid_rTensor_dualBraidedComul (isAdInvariant_lam hS) x)
    rw [hlam, map_smul, lam_one hS, smul_eq_mul, mul_one] at e
    conv_rhs => rw [← e]
    induction dualBraidedComul R x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp
  rw [ev_mul, ev_powForm, TensorProduct.map_comp, LinearMap.comp_apply,
    ← dualBraidedComul_pow_apply, h2]
  rfl

/-- Traces of products of operators `β ⊗ 1` and `∑ ρ(b) ⊗ (a ▷ ι^m)`. -/
theorem traceForm_rTensor_mul_braidLeft (hS : IsInvolutory k A) [Nontrivial A]
    [FiniteDimensional k V] (ρ : A →ₐ[k] Module.End k V)
    (β : WithConv (Transmuted hR →ₗ[k] Module.End k V)) (m : ℕ) :
    traceForm hR (convComp hR (Module.End.rTensorAlgHom k V A) β *
        convComp hR (braidLeftHom hR ρ) (toSelf hR ^ m)) =
      (Module.finrank k A : k) • (traceForm hR β * powForm hR m) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  refine (ev hR).injective (LinearMap.ext fun c => ?_)
  rw [ev_traceForm, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, ev_mul, ev_mul]
  induction dualBraidedComul R c using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]
  | tmul y z =>
    set w := ev hR (toSelf hR ^ m) z with hw
    have hterm : ∀ i : A × A, LinearMap.trace k (V ⊗[k] A)
        (Module.End.rTensorAlgHom k V A (ev hR β y) *
          TensorProduct.map (ρ i.2) (mulLeft k (adjoint k i.1 w))) =
        LinearMap.trace k V (ev hR β y * ρ (counit (R := k) i.1 • i.2)) *
          ((Module.finrank k A : k) * lam k A w) := by
      intro i
      have e : Module.End.rTensorAlgHom k V A (ev hR β y) *
          TensorProduct.map (ρ i.2) (mulLeft k (adjoint k i.1 w)) =
          TensorProduct.map (ev hR β y * ρ i.2) (mulLeft k (adjoint k i.1 w)) := by
        ext v a
        simp [rTensorAlgHom_tmul, -Module.End.rTensorAlgHom_apply_apply]
      have hl : LinearMap.trace k A (mulLeft k (adjoint k i.1 w)) =
          counit (R := k) i.1 * ((Module.finrank k A : k) * lam k A w) := by
        have h0 : ∀ u : A, LinearMap.trace k A (mulLeft k u) =
            (Module.finrank k A : k) * lam k A u := by
          intro u
          simp only [lam, LinearMap.smul_apply, smul_eq_mul, traceFunctional_apply,
            antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
          rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), one_mul]
        rw [h0, isAdInvariant_lam hS i.1 w]
        ring
      rw [e, LinearMap.trace_tensorProduct', hl, map_smul, mul_smul_comm, map_smul, smul_eq_mul]
      ring
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, ev_convComp, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, braidLeftHom, AlgHom.comp_apply, braidHom_apply hs, map_sum,
      mapRep_tmul, Finset.mul_sum, ev_powForm, ev_traceForm, smul_eq_mul, ← hw, hterm]
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, ← map_sum,
      sum_counit_fst_smul hR.toIsUniversalRMatrix hs, map_one, mul_one]
    ring

end Involutive

end Hopf.Triangular
