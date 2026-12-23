/-
Signs and tensor products of exterior algebras of two copies of a complex vector space.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.Polyvector
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Signs and tensor products of polyvectors

Polyvectors commute up to the sign rule of Koszul, the polyvectors of a direct sum are the tensor
product, and those of the zero space are the scalars.

## Main definitions

* `FurtherTheory.OddTheory.tensorEquiv e`: the isomorphism of the tensor product of the polyvectors
  of two spaces with those of their direct sum.
* `FurtherTheory.OddTheory.scalarEquiv V`: the polyvectors of a zero space are the scalars.
-/

open Module TensorProduct

noncomputable section

namespace FurtherTheory.OddTheory

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

section Signs

open CliffordAlgebra (involute)

theorem ι_mul_eq (a : V × V) (x : Polyvector V) :
    ExteriorAlgebra.ι ℂ a * x = involute x * ExteriorAlgebra.ι ℂ a := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | add x y hx hy => rw [mul_add, map_add, add_mul, hx, hy]
  | ι_mul x b hx =>
    have h : ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b =
        -(ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ a) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)
    change ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ b * x) =
      involute (ExteriorAlgebra.ι ℂ b * x) * _
    rw [← mul_assoc, h, neg_mul, mul_assoc, hx, map_mul, ExteriorAlgebra.ι,
      CliffordAlgebra.involute_ι, neg_mul, neg_mul, mul_assoc]

/-- An even polyvector commutes with all. -/
theorem mul_comm_of_even (x : Polyvector V) {y : Polyvector V} (hy : involute y = y) :
    x * y = y * x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact Algebra.commutes r y
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | ι_mul x a hx =>
    change ExteriorAlgebra.ι ℂ a * x * y = y * (ExteriorAlgebra.ι ℂ a * x)
    rw [mul_assoc, hx, ← mul_assoc, ι_mul_eq, hy, mul_assoc]

/-- Exchange with an odd polyvector puts the grading. -/
theorem mul_comm_of_odd (x : Polyvector V) {y : Polyvector V} (hy : involute y = -y) :
    x * y = y * involute x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r y
  | add a b ha hb => rw [add_mul, map_add, mul_add, ha, hb]
  | ι_mul x a hx =>
    change ExteriorAlgebra.ι ℂ a * x * y = y * involute (ExteriorAlgebra.ι ℂ a * x)
    rw [mul_assoc, hx, ← mul_assoc, ι_mul_eq, hy, map_mul, ExteriorAlgebra.ι,
      CliffordAlgebra.involute_ι, neg_mul, neg_mul, neg_mul, mul_neg, mul_assoc]

/-- The sign rule of Koszul. -/
theorem mul_comm_of_parity (a b : ZMod 2) {x y : Polyvector V}
    (hx : involute x = (-1 : ℂ) ^ a.val • x) (hy : involute y = (-1 : ℂ) ^ b.val • y) :
    x * y = (-1 : ℂ) ^ (a.val * b.val) • (y * x) := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, one_smul] at hy
    rw [mul_comm_of_even x hy, ZMod.val_zero, mul_zero, pow_zero, one_smul]
  · rw [ZMod.val_one, pow_one, neg_one_smul] at hy
    rw [mul_comm_of_odd x hy, hx, mul_smul_comm, ZMod.val_one, mul_one]

theorem involute_push (f : V →ₗ[ℂ] W) (x : Polyvector V) :
    involute (push f x) = push f (involute x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | ι_mul x a hx =>
    have h : push f (CliffordAlgebra.ι 0 a) = CliffordAlgebra.ι 0 (f.prodMap f a) := push_ι f a
    rw [map_mul, map_mul, map_mul, map_mul, hx, h, CliffordAlgebra.involute_ι,
      CliffordAlgebra.involute_ι, map_neg, h]

variable {κ : Type*} [Fintype κ]

/-- The products of pairs are even. -/
theorem involute_boxes (v : κ → V) : involute (boxes v : Polyvector V) = boxes v := by
  refine Finset.prod_induction _ (fun D : Subalgebra.center ℂ (Polyvector V) =>
    involute (D : Polyvector V) = D) (fun a b ha hb => ?_) (map_one _) fun k _ => ?_
  · rw [MulMemClass.coe_mul, map_mul, ha, hb]
  · have h₁ : involute (fstVec (v k)) = -fstVec (v k) := CliffordAlgebra.involute_ι _
    have h₂ : involute (sndVec (v k)) = -sndVec (v k) := CliffordAlgebra.involute_ι _
    rw [coe_box, map_mul, h₁, h₂, neg_mul_neg]

/-- Contraction by products of pairs is even. -/
theorem contract_involute (d : κ → Dual ℂ V) (x : Polyvector V) :
    contract (boxes d) (involute x) = involute (contract (boxes d) x) := by
  revert x
  refine Finset.prod_induction _ (fun D => ∀ x, contract D (involute x) = involute (contract D x))
    (fun a b ha hb x => ?_) (fun x => ?_) fun k _ x => ?_
  · rw [map_mul (contract (V := V)), Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  · rw [map_one, Module.End.one_apply, Module.End.one_apply]
  · rw [contract_box, contract_box, contractLeft_involute, map_neg, contractLeft_involute, neg_neg]

end Signs

section Tensor

/-- Two copies of a direct sum, as an isometry for the zero forms. -/
def sumIsometry (e : (V × W) ≃ₗ[ℂ] U) :
    ((0 : QuadraticForm ℂ (V × V)).prod (0 : QuadraticForm ℂ (W × W))).IsometryEquiv
      (0 : QuadraticForm ℂ (U × U)) where
  toLinearEquiv := (LinearEquiv.prodProdProdComm ℂ V V W W).trans (e.prodCongr e)
  map_app' _ := by simp

/-- The polyvectors of a direct sum are the tensor product of those of the summands. -/
def tensorEquiv (e : (V × W) ≃ₗ[ℂ] U) : Polyvector V ⊗[ℂ] Polyvector W ≃ₗ[ℂ] Polyvector U :=
  (GradedTensorProduct.of ℂ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (V × V)))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W × W)))).trans
    ((CliffordAlgebra.prodEquiv _ _).symm.toLinearEquiv.trans
      (CliffordAlgebra.equivOfIsometry (sumIsometry e)).toLinearEquiv)

theorem tensorEquiv_tmul (e : (V × W) ≃ₗ[ℂ] U) (x : Polyvector V) (y : Polyvector W) :
    tensorEquiv e (x ⊗ₜ y) = push (e.toLinearMap ∘ₗ LinearMap.inl ℂ V W) x *
      push (e.toLinearMap ∘ₗ LinearMap.inr ℂ V W) y := by
  have h₁ : (CliffordAlgebra.map (sumIsometry e).toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl _ _)) =
        push (e.toLinearMap ∘ₗ LinearMap.inl ℂ V W) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun a => ?_)
    have h := push_ι (e.toLinearMap ∘ₗ LinearMap.inl ℂ V W) a
    refine Eq.trans ?_ h.symm
    show CliffordAlgebra.map _ (CliffordAlgebra.map _ (CliffordAlgebra.ι 0 a)) = _
    rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
    rfl
  have h₂ : (CliffordAlgebra.map (sumIsometry e).toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inr _ _)) =
        push (e.toLinearMap ∘ₗ LinearMap.inr ℂ V W) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun a => ?_)
    have h := push_ι (e.toLinearMap ∘ₗ LinearMap.inr ℂ V W) a
    refine Eq.trans ?_ h.symm
    show CliffordAlgebra.map _ (CliffordAlgebra.map _ (CliffordAlgebra.ι 0 a)) = _
    rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
    rfl
  have h₃ : CliffordAlgebra.toProd (0 : QuadraticForm ℂ (V × V)) (0 : QuadraticForm ℂ (W × W))
      (GradedTensorProduct.tmul ℂ x y) = CliffordAlgebra.map (QuadraticMap.Isometry.inl _ _) x *
        CliffordAlgebra.map (QuadraticMap.Isometry.inr _ _) y := by
    rw [CliffordAlgebra.toProd, GradedTensorProduct.lift_tmul]
  rw [← h₁, ← h₂, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul, ← h₃]
  rfl

/-- The polyvectors of a zero space are the scalars. -/
def scalarEquiv (V : Type*) [AddCommGroup V] [Module ℂ V] [Subsingleton V] :
    Polyvector V ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective (Algebra.linearMap ℂ (Polyvector V))
    ⟨(ExteriorAlgebra.algebraMap_leftInverse (V × V)).injective, fun x => by
      induction x using CliffordAlgebra.left_induction with
      | algebraMap r => exact ⟨r, rfl⟩
      | add x y hx hy =>
        obtain ⟨⟨r, rfl⟩, s, rfl⟩ := hx, hy
        exact ⟨r + s, map_add _ _ _⟩
      | ι_mul x a hx =>
        exact ⟨0, by rw [Subsingleton.elim a 0, map_zero, map_zero, zero_mul]⟩⟩).symm

theorem scalarEquiv_algebraMap [Subsingleton V] (r : ℂ) :
    scalarEquiv V (algebraMap ℂ (Polyvector V) r) = r :=
  LinearEquiv.symm_apply_apply _ r

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (Polyvector V) :=
  Module.Finite.of_basis (Module.finBasis ℂ (V × V)).ExteriorAlgebra

end Tensor

end FurtherTheory.OddTheory

end
