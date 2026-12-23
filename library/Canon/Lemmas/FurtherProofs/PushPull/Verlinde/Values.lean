/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Frobenius
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Values of tensors over the Verlinde ring

Let `C` be the Cartan datum of a simple Lie algebra and `h` a level.  A tensor over the Verlinde
ring has a value at every tuple of weights of level `h`, the product of the values of its
factors, and is determined by its values.  The operation of a connected surface is given by its
values.

* `FurtherProofs.PushPull.tensorValue`: the value of a tensor at a tuple of points.
* `FurtherProofs.PushPull.surfaceValue`: the values of the operation of a surface.
* `FurtherProofs.PushPull.eq_of_forall_tensorValue_eq`: the values determine the tensor.
-/

noncomputable section

open Module QuantumGroup
open scoped TensorProduct

namespace FurtherProofs.PushPull

section value

variable {A W : Type*} [AddCommGroup A] (f : W → A →+ ℂ)

/-- **The value of a tensor at points** `σ 0, σ 1, …`: the product of the values of its factors,
for additive functions `f w` of the points `w`. -/
def tensorValue {k : ℕ} (σ : Fin k → W) : (⨂[ℤ]^k A) →ₗ[ℤ] ℂ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin k) ℂ).compLinearMap fun i => (f (σ i)).toIntLinearMap)

/-- The value of a pure tensor. -/
theorem tensorValue_tprod {k : ℕ} (σ : Fin k → W) (v : Fin k → A) :
    tensorValue f σ (PiTensorProduct.tprod ℤ v) = ∏ i, f (σ i) (v i) :=
  (PiTensorProduct.lift.tprod v).trans rfl

/-- **The values determine a tensor**, when the coordinates in a basis are combinations of the
values. -/
theorem eq_of_forall_tensorValue_eq_of_basis [Fintype W] {κ : Type*} (b : Basis κ ℤ A)
    (a : κ → W → ℂ) (ha : ∀ v x, (b.repr v x : ℂ) = ∑ w, a x w * f w v) {k : ℕ}
    {t t' : ⨂[ℤ]^k A} (h : ∀ σ, tensorValue f σ t = tensorValue f σ t') : t = t' := by
  refine (Basis.piTensorProduct fun _ : Fin k => b).ext_elem fun x => ?_
  have key : ∀ s : ⨂[ℤ]^k A, (((Basis.piTensorProduct fun _ : Fin k => b).repr s x : ℤ) : ℂ) =
      ∑ σ : Fin k → W, (∏ i, a (x i) (σ i)) * tensorValue f σ s := by
    intro s
    induction s using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul, Finsupp.smul_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_prod]
      simp only [ha, map_smul, tensorValue_tprod, Finset.prod_univ_sum, Fintype.piFinset_univ,
        Finset.mul_sum, Finset.prod_mul_distrib, zsmul_eq_mul]
      exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _
    | add s s' hs hs' =>
      rw [map_add, Finsupp.add_apply, Int.cast_add, hs, hs', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by rw [map_add, mul_add]
  have h2 := key t
  simp only [h, ← key t'] at h2
  exact_mod_cast h2

end value

variable {N : ℕ} (C : CartanDatum (Fin N)) (h : ℕ)

/-- The weights of level `h`. -/
abbrev Point : Type :=
  {σ // σ ∈ Verlinde.levelWeights C h}

/-- The value of a class of the Verlinde ring at a weight. -/
def ringValue (σ : Point C h) : Verlinde.ring C h →+ ℂ where
  toFun u := (show Point C h → ℂ from u.1) σ
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The values of the operation of a surface** of genus `g` with `m + 1` outgoing circles on a
tensor with values `v`: they vanish unless all points agree. -/
def surfaceValue (g : ℕ) {m : ℕ} (v : Point C h → ℂ) (σ : Fin (m + 1) → Point C h) : ℂ :=
  open Classical in
  if ∀ i, σ i = σ 0 then ((Verlinde.projectorTrace C h (σ 0) : ℂ)⁻¹) ^ (g + m) * v (σ 0) else 0

variable {C h}

/-- **The values at the weights of the level determine a tensor** over a group identified with
the Verlinde ring. -/
theorem eq_of_forall_tensorValue_eq (hC : C.IsSimple) {A : Type*} [AddCommGroup A]
    (Φ : Verlinde.ring C h ≃+ A) {k : ℕ} {t t' : ⨂[ℤ]^k A}
    (H : ∀ σ : Fin k → Point C h,
      tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ t =
        tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ t') : t = t' := by
  refine eq_of_forall_tensorValue_eq_of_basis _
    ((Verlinde.classBasis hC).map Φ.toIntLinearEquiv)
    (fun (x σ : Point C h) =>
      (Verlinde.projectorTrace C h σ : ℂ) * Verlinde.conjClass C h x σ) (fun v x => ?_) H
  rw [Basis.map_repr]
  refine (Verlinde.classBasis_repr_apply hC (Φ.symm v) x).trans ?_
  rw [Verlinde.LevelWeights.counit_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, mul_comm (Verlinde.conjClass C h x σ)]
  rfl

end FurtherProofs.PushPull
