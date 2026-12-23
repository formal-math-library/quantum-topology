/-
The powers of the Drinfeld element of a double and the Sweedler powers.
-/
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.Drinfeld
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The Drinfeld element of the double of an involutory Hopf algebra

Let `u` be the Drinfeld element of the double `D(H)` of an involutory Hopf algebra `H`. It is
central, and under the linear map `Ψ : D(H) → End H`, `f ⊗ h ↦ (x ↦ f(S x) h)`, multiplication by
`u` becomes convolution with the identity of `H`. So `u ^ m` goes to the `m`-th Sweedler power.

* `Hopf.DrinfeldDouble.drinfeldElement_rMatrix_comm`: `u` is central.
* `Hopf.DrinfeldDouble.convPow_id_eq_one_of_pow_drinfeldElement`: `u ^ m = 1` makes the `m`-th
  Sweedler power trivial.
* `Hopf.DrinfeldDouble.convPow_id_eq_one_of_forall_simple`: a bound on the powers of `u` from the
  determinants and the dimensions of the simple modules of the double.
-/

open HopfAlgebra TensorProduct WithConv
open Coalgebra (comul counit)
open scoped Coalgebra

namespace Hopf.DrinfeldDouble

universe u v

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The Drinfeld element of the double of an involutory Hopf algebra is central. -/
theorem drinfeldElement_rMatrix_comm (hS : IsInvolutory k H) (z : DrinfeldDouble k H) :
    z * drinfeldElement k (rMatrix k H) = drinfeldElement k (rMatrix k H) * z := by
  have h := (isUniversalRMatrix_rMatrix k H).antipode_antipode_mul_drinfeldElement z
  rwa [isInvolutory k H hS z] at h

variable (k H) in
/-- The linear map `f ⊗ h ↦ (x ↦ f(S x) h)` from the double to the endomorphisms of `H`. -/
noncomputable def toEndAntipode : DrinfeldDouble k H →ₗ[k] H →ₗ[k] H :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun f h => ((Dual.linearEquiv k H f) ∘ₗ HopfAlgebra.antipode k).smulRight h)
      (fun f g h => by ext x; simp [add_smul])
      (fun r f h => by ext x; simp [mul_smul])
      (fun f h g => by ext x; simp [smul_add])
      (fun r f h => by ext x; simp [smul_comm r]))

/-- The map `toEndAntipode` on a product of a form and an element. -/
theorem toEndAntipode_inl_mul_inr (f : Dual k H) (h x : H) :
    toEndAntipode k H (inl k H f * inr k H h) x = f (HopfAlgebra.antipode k x) • h := by
  rw [inl_mul_inr]
  rfl

/-- The map `toEndAntipode` sends the unit to the convolution unit. -/
theorem toEndAntipode_one : toEndAntipode k H 1 = (1 : WithConv (H →ₗ[k] H)).ofConv := by
  ext x
  rw [← mul_one (1 : DrinfeldDouble k H)]
  nth_rw 1 [← inl_one k H]
  rw [← inr_one k H, toEndAntipode_inl_mul_inr]
  simp [Algebra.algebraMap_eq_smul_one, Dual.one_apply]

/-- Multiplication by the Drinfeld element becomes convolution with the identity. -/
theorem toEndAntipode_drinfeldElement_mul (hS : IsInvolutory k H) (z : DrinfeldDouble k H) :
    toEndAntipode k H (drinfeldElement k (rMatrix k H) * z) =
      (toConv (LinearMap.id : H →ₗ[k] H) * toConv (toEndAntipode k H z)).ofConv := by
  refine induction_inl_mul_inr k H (p := fun z =>
    toEndAntipode k H (drinfeldElement k (rMatrix k H) * z) =
      (toConv (LinearMap.id : H →ₗ[k] H) * toConv (toEndAntipode k H z)).ofConv) ?_ ?_ ?_ z
  · simp
  · intro s t hs ht
    rw [mul_add, map_add, hs, ht, map_add, toConv_add, mul_add, ofConv_add]
  · intro f h
    classical
    let b := Module.finBasis k H
    have hu : drinfeldElement k (rMatrix k H) = ∑ i,
        inl k H (dualPrecomp k (antipodeInv k H) ((Dual.linearEquiv k H).symm (b.coord i))) *
          inr k H (b i) := by
      rw [drinfeldElement_eq, rMatrix_eq_sum k H b, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [drinfeldMap_tmul, antipode_def, antipode_inl]
    have e : drinfeldElement k (rMatrix k H) * (inl k H f * inr k H h) = ∑ i,
        inl k H (f * dualPrecomp k (antipodeInv k H) ((Dual.linearEquiv k H).symm (b.coord i))) *
          inr k H (b i * h) := by
      rw [← mul_assoc, ← drinfeldElement_rMatrix_comm hS, hu, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, inl_mul_inl, mul_assoc, inr_mul_inr]
    ext x
    rw [e, map_sum, LinearMap.sum_apply]
    rw [(ℛ k x).convMul_apply, ofConv_toConv, ofConv_toConv]
    refine (Finset.sum_congr rfl fun i _ => toEndAntipode_inl_mul_inr _ _ _).trans ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ =>
      congrArg ((ℛ k x).left j * ·) (toEndAntipode_inl_mul_inr f h ((ℛ k x).right j)).symm)
    have hx : ∀ i, (f * dualPrecomp k (antipodeInv k H) ((Dual.linearEquiv k H).symm (b.coord i)))
        (HopfAlgebra.antipode k x) = ∑ j ∈ (ℛ k x).index,
          f (HopfAlgebra.antipode k ((ℛ k x).right j)) * b.coord i ((ℛ k x).left j) := by
      intro i
      rw [Dual.mul_apply_eq_dualDistrib, comul_antipode_eq_sum (ℛ k x).index (ℛ k x).left
        (ℛ k x).right (ℛ k x).eq.symm]
      simp only [map_sum, Dual.dualDistrib_tmul, dualPrecomp_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [antipodeInv_antipode]
      rfl
    simp only [hx, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, mul_smul_comm]
    congr 1
    conv_rhs => rw [← b.sum_repr ((ℛ k x).left j), Finset.sum_mul]
    simp

/-- If `u ^ m = 1` for the Drinfeld element `u` of the double of an involutory Hopf algebra, then
the `m`-th Sweedler power of `H` is trivial. -/
theorem convPow_id_eq_one_of_pow_drinfeldElement (hS : IsInvolutory k H) {m : ℕ}
    (hm : drinfeldElement k (rMatrix k H) ^ m = 1) :
    toConv (LinearMap.id : H →ₗ[k] H) ^ m = 1 := by
  have h : ∀ j, toEndAntipode k H (drinfeldElement k (rMatrix k H) ^ j) =
      (toConv (LinearMap.id : H →ₗ[k] H) ^ j).ofConv := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, toEndAntipode_one]
    | succ j ih => rw [pow_succ', pow_succ', toEndAntipode_drinfeldElement_mul hS, ih, toConv_ofConv]
  apply ofConv_injective
  rw [← h, hm, toEndAntipode_one]

/-- If on every simple module the determinant of the Drinfeld element is killed by the power `N`
and the dimension divides `M`, then the `M * N`-th Sweedler power is trivial. -/
theorem convPow_id_eq_one_of_forall_simple [IsAlgClosed k] (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {M N : ℕ}
    (h : ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] [Module (DrinfeldDouble k H) V]
      [IsScalarTower k (DrinfeldDouble k H) V], IsSimpleModule (DrinfeldDouble k H) V →
        Module.finrank k V ∣ M ∧
          LinearMap.det (Algebra.lsmul k k V (drinfeldElement k (rMatrix k H))) ^ N = 1) :
    toConv (LinearMap.id : H →ₗ[k] H) ^ (M * N) = 1 := by
  apply convPow_id_eq_one_of_pow_drinfeldElement hS
  set u := drinfeldElement k (rMatrix k H)
  have : IsSemisimpleRing (DrinfeldDouble k H) := isSemisimpleRing_of_isInvolutory k H hS hd
  have key : ∀ x : DrinfeldDouble k H, u ^ (M * N) • x = x := by
    intro x
    have hx : x ∈ sSup {S : Submodule (DrinfeldDouble k H) (DrinfeldDouble k H) |
        IsSimpleModule (DrinfeldDouble k H) S} := by
      rw [IsSemisimpleModule.sSup_simples_eq_top]
      trivial
    rw [sSup_eq_iSup'] at hx
    refine Submodule.iSup_induction _ (motive := fun y => u ^ (M * N) • y = y) hx ?_ (smul_zero _)
      fun y z hy hz => by rw [smul_add, hy, hz]
    rintro ⟨S, hS'⟩ y hy
    have hS' : IsSimpleModule (DrinfeldDouble k H) S := hS'
    have : FiniteDimensional k S :=
      inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
    have : Nontrivial S := IsSimpleModule.nontrivial (DrinfeldDouble k H) S
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Algebra.lsmul k k S u)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    let E : Submodule (DrinfeldDouble k H) S :=
      { carrier := {w | u • w = c • w}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [smul_add, ha, hb, smul_add]
        zero_mem' := by simp
        smul_mem' := fun d w hw => by
          simp only [Set.mem_ofPred_eq] at hw ⊢
          rw [← mul_smul, ← drinfeldElement_rMatrix_comm hS d, mul_smul, hw, smul_comm] }
    have hE : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left fun h0 => hv.2
      ((Submodule.mem_bot _).1 (h0 ▸ (show v ∈ E from hv.apply_eq_smul)))
    have hu : ∀ w : S, u • w = c • w := fun w => (hE ▸ Submodule.mem_top : w ∈ E)
    obtain ⟨⟨t, ht⟩, hdet⟩ := h S hS'
    have hc' : c ^ (M * N) = 1 := by
      have hl : Algebra.lsmul k k S u = c • LinearMap.id := LinearMap.ext hu
      rw [hl, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
      rw [ht, mul_right_comm, pow_mul, pow_mul, hdet, one_pow]
    have hpow : ∀ j : ℕ, ∀ w : S, u ^ j • w = c ^ j • w := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => intro w; rw [pow_succ, mul_smul, hu, smul_comm, ih, pow_succ', mul_smul]
    simpa [hc'] using congrArg Subtype.val (hpow (M * N) ⟨y, hy⟩)
  simpa using key 1

end Hopf.DrinfeldDouble
