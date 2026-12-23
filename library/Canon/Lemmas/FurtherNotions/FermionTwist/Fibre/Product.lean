import Canon.Lemmas.ExteriorAlgebra.Supercommute
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Fock
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod

/-!
# Fock spaces of disjoint unions

## Main definitions

* `FurtherNotions.Filling.prod D D'`: the spinors on a disjoint union.
* `FurtherNotions.Fock.wedge D D'`: the product of elements of the Fock spaces.

## Main results

* `FurtherNotions.Fock.bijective_wedge`: the Fock space of a disjoint union is the tensor product.
* `FurtherNotions.Fock.act_wedge`: the action of the boundary values on a product.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open Module (Dual)
open TensorProduct

variable {K : Type*} [Field K]

section Exterior

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The zero form on a direct sum, as an isometry. -/
def zeroIsometry : ((0 : QuadraticForm K M).prod (0 : QuadraticForm K N)).IsometryEquiv
    (0 : QuadraticForm K (M × N)) where
  toLinearEquiv := .refl K _
  map_app' _ := by simp

/-- The exterior algebra of a direct sum is the tensor product. -/
def exteriorProd : ExteriorAlgebra K M ⊗[K] ExteriorAlgebra K N ≃ₗ[K] ExteriorAlgebra K (M × N) :=
  (GradedTensorProduct.of K (CliffordAlgebra.evenOdd (0 : QuadraticForm K M))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm K N))).trans
    ((CliffordAlgebra.prodEquiv _ _).symm.toLinearEquiv.trans
      (CliffordAlgebra.equivOfIsometry zeroIsometry).toLinearEquiv)

theorem exteriorProd_tmul (x : ExteriorAlgebra K M) (y : ExteriorAlgebra K N) :
    exteriorProd (x ⊗ₜ y) = ExteriorAlgebra.map (.inl K M N) x *
      ExteriorAlgebra.map (.inr K M N) y := by
  have h₁ : (CliffordAlgebra.map (zeroIsometry (K := K) (M := M) (N := N)).toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl _ _)) = ExteriorAlgebra.map (.inl K M N) :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun m => by
      refine Eq.trans ?_ (ExteriorAlgebra.map_apply_ι (.inl K M N) m).symm
      change CliffordAlgebra.map _ (CliffordAlgebra.map _ (CliffordAlgebra.ι 0 m)) = _
      rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
      rfl)
  have h₂ : (CliffordAlgebra.map (zeroIsometry (K := K) (M := M) (N := N)).toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inr _ _)) = ExteriorAlgebra.map (.inr K M N) :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun m => by
      refine Eq.trans ?_ (ExteriorAlgebra.map_apply_ι (.inr K M N) m).symm
      change CliffordAlgebra.map _ (CliffordAlgebra.map _ (CliffordAlgebra.ι 0 m)) = _
      rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
      rfl)
  have h₃ : CliffordAlgebra.toProd (0 : QuadraticForm K M) (0 : QuadraticForm K N)
      (GradedTensorProduct.tmul K x y) = CliffordAlgebra.map (QuadraticMap.Isometry.inl _ _) x *
        CliffordAlgebra.map (QuadraticMap.Isometry.inr _ _) y := by
    rw [CliffordAlgebra.toProd, GradedTensorProduct.lift_tmul]
  rw [← h₁, ← h₂, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul, ← h₃]
  rfl

/-- Contraction of a product of elements of two exterior algebras. -/
theorem contractLeft_coprod (d : Dual K M) (d' : Dual K N) (x : ExteriorAlgebra K M)
    (y : ExteriorAlgebra K N) : contractLeft (d.coprod d') (ExteriorAlgebra.map (.inl K M N) x *
      ExteriorAlgebra.map (.inr K M N) y) =
        ExteriorAlgebra.map (.inl K M N) (contractLeft d x) * ExteriorAlgebra.map (.inr K M N) y +
          ExteriorAlgebra.map (.inl K M N) (involute x) *
            ExteriorAlgebra.map (.inr K M N) (contractLeft d' y) := by
  rw [contractLeft_mul, contractLeft_map, contractLeft_map, involute_map, LinearMap.coprod_inl,
    LinearMap.coprod_inr]

end Exterior

variable {V P V' P' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P]
  [AddCommGroup V'] [Module K V'] [AddCommGroup P'] [Module K P'] {Q : QuadraticForm K V}
  {Q' : QuadraticForm K V'} (D : Filling Q P) (D' : Filling Q' P')

/-- The spinors on a disjoint union. -/
def Filling.prod : Filling (Q.prod Q') (P × P') where
  pair := D.pair.prodMap D'.pair
  extend := (LinearMap.coprodEquiv K).toLinearMap ∘ₗ D.extend.prodMap D'.extend
  extend_pair v := congrArg₂ (· + ·) (D.extend_pair v.1) (D'.extend_pair v.2)
  pair_eq_zero v hv := Prod.ext
    (D.pair_eq_zero v.1 fun w hw => by
      have := hv (w, 0) (Prod.ext hw (map_zero D'.pair))
      simpa [QuadraticMap.polar_prod] using this)
    (D'.pair_eq_zero v.2 fun w hw => by
      have := hv (0, w) (Prod.ext (map_zero D.pair) hw)
      simpa [QuadraticMap.polar_prod] using this)

namespace Fock

/-- The product of elements of two exterior algebras, in the Fock space of the disjoint union. -/
def preWedge : ExteriorAlgebra K P →ₗ[K] ExteriorAlgebra K P' →ₗ[K] Fock (D.prod D') :=
  ((LinearMap.mul K (ExteriorAlgebra K (P × P'))).compl₁₂
    (ExteriorAlgebra.map (.inl K P P')).toLinearMap
      (ExteriorAlgebra.map (.inr K P P')).toLinearMap).compr₂ (mk (D.prod D'))

theorem preWedge_apply (x : ExteriorAlgebra K P) (y : ExteriorAlgebra K P') :
    preWedge D D' x y = mk (D.prod D') (ExteriorAlgebra.map (.inl K P P') x *
      ExteriorAlgebra.map (.inr K P P') y) :=
  rfl

theorem preWedge_contractLeft_left {d : Dual K P} (hd : ∀ v, d (D.pair v) = 0)
    (x : ExteriorAlgebra K P) (y : ExteriorAlgebra K P') :
    preWedge D D' (contractLeft d x) y = 0 := by
  have h := contractLeft_coprod d (0 : Dual K P') x y
  rw [map_zero, LinearMap.zero_apply, map_zero, mul_zero, add_zero] at h
  rw [preWedge_apply, ← h]
  exact mk_contractLeft (fun v => (congrArg₂ (· + ·) (hd v.1) rfl).trans (add_zero 0)) _

theorem preWedge_contractLeft_right {d : Dual K P'} (hd : ∀ v, d (D'.pair v) = 0)
    (x : ExteriorAlgebra K P) (y : ExteriorAlgebra K P') :
    preWedge D D' x (contractLeft d y) = 0 := by
  have h := contractLeft_coprod (0 : Dual K P) d (involute x) y
  rw [map_zero, LinearMap.zero_apply, map_zero, zero_mul, zero_add,
    CliffordAlgebra.involute_involute] at h
  rw [preWedge_apply, ← h]
  exact mk_contractLeft (fun v => (congrArg₂ (· + ·) rfl (hd v.2)).trans (add_zero 0)) _

/-- The product of elements of the Fock spaces, in that of the disjoint union. -/
def wedge : Fock D →ₗ[K] Fock D' →ₗ[K] Fock (D.prod D') :=
  lift D
    { toFun := fun x => lift D' (preWedge D D' x)
        fun _ hd y => preWedge_contractLeft_right D D' hd x y
      map_add' := fun x x' => LinearMap.ext fun y => by
        obtain ⟨y, rfl⟩ := mk_surjective D' y
        exact LinearMap.congr_fun (map_add (preWedge D D') x x') y
      map_smul' := fun r x => LinearMap.ext fun y => by
        obtain ⟨y, rfl⟩ := mk_surjective D' y
        exact LinearMap.congr_fun (map_smul (preWedge D D') r x) y }
    fun d hd x => LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := mk_surjective D' y
      exact preWedge_contractLeft_left D D' hd x y

theorem wedge_mk (x : ExteriorAlgebra K P) (y : ExteriorAlgebra K P') :
    wedge D D' (mk D x) (mk D' y) = mk (D.prod D') (ExteriorAlgebra.map (.inl K P P') x *
      ExteriorAlgebra.map (.inr K P P') y) :=
  rfl

theorem mk_exteriorProd (t : ExteriorAlgebra K P ⊗[K] ExteriorAlgebra K P') :
    mk (D.prod D') (exteriorProd t) =
      TensorProduct.lift (wedge D D') (TensorProduct.map (mk D) (mk D') t) :=
  LinearMap.congr_fun (f := mk (D.prod D') ∘ₗ exteriorProd.toLinearMap)
    (g := TensorProduct.lift (wedge D D') ∘ₗ TensorProduct.map (mk D) (mk D'))
    (TensorProduct.ext' fun x y => congrArg (mk (D.prod D')) (exteriorProd_tmul x y)) t

/-- The Fock space of a disjoint union is the tensor product of the Fock spaces. -/
theorem bijective_wedge : Function.Bijective (TensorProduct.lift (wedge D D')) := by
  let S : Fock (D.prod D') →ₗ[K] Fock D ⊗[K] Fock D' :=
    lift _ (TensorProduct.map (mk D) (mk D') ∘ₗ exteriorProd.symm.toLinearMap) fun δ hδ z => by
      obtain ⟨t, rfl⟩ := exteriorProd.surjective z
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | add t t' ht ht' => rw [map_add, map_add, map_add, ht, ht', add_zero]
      | tmul x y =>
        have e : contractLeft δ (exteriorProd (x ⊗ₜ y)) =
            exteriorProd (contractLeft (δ ∘ₗ .inl K P P') x ⊗ₜ y +
              involute x ⊗ₜ contractLeft (δ ∘ₗ .inr K P P') y) := by
          rw [map_add, exteriorProd_tmul, exteriorProd_tmul, exteriorProd_tmul,
            ← contractLeft_coprod, LinearMap.coprod_comp_inl_inr]
        rw [e, LinearMap.comp_apply]
        change TensorProduct.map (mk D) (mk D') (exteriorProd.symm (exteriorProd _)) = 0
        rw [LinearEquiv.symm_apply_apply, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
          mk_contractLeft (fun v => ?_), mk_contractLeft (fun v => ?_), TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, add_zero]
        · exact (congrArg (fun p => δ (p, D'.pair v)) (map_zero D.pair)).symm.trans (hδ (0, v))
        · exact (congrArg (fun p => δ (D.pair v, p)) (map_zero D'.pair)).symm.trans (hδ (v, 0))
  have hS : ∀ t, S (TensorProduct.lift (wedge D D') t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht']
    | tmul x y =>
      obtain ⟨x, rfl⟩ := mk_surjective D x
      obtain ⟨y, rfl⟩ := mk_surjective D' y
      rw [TensorProduct.lift.tmul, wedge_mk, ← exteriorProd_tmul]
      change TensorProduct.map (mk D) (mk D') (exteriorProd.symm (exteriorProd _)) = _
      rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  refine ⟨Function.LeftInverse.injective hS, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := mk_surjective _ z
  obtain ⟨t, rfl⟩ := exteriorProd.surjective z
  exact ⟨_, (mk_exteriorProd D D' t).symm⟩

/-- The product is even. -/
theorem parity_wedge (x : Fock D) (y : Fock D') :
    parity (D.prod D') (wedge D D' x y) = wedge D D' (parity D x) (parity D' y) := by
  obtain ⟨x, rfl⟩ := mk_surjective D x
  obtain ⟨y, rfl⟩ := mk_surjective D' y
  rw [wedge_mk, parity_mk, parity_mk, parity_mk, wedge_mk, map_mul, involute_map, involute_map]

/-- The boundary values of the first part act on a product. -/
theorem act_wedge (v : V × V') (x : Fock D) (y : Fock D') :
    act (D.prod D') v (wedge D D' x y) =
      wedge D D' (act D v.1 x) y + wedge D D' (parity D x) (act D' v.2 y) := by
  obtain ⟨x, rfl⟩ := mk_surjective D x
  obtain ⟨y, rfl⟩ := mk_surjective D' y
  have e : ExteriorAlgebra.ι K ((D.prod D').pair v) * (ExteriorAlgebra.map (.inl K P P') x *
      ExteriorAlgebra.map (.inr K P P') y) =
        ExteriorAlgebra.map (.inl K P P') (ExteriorAlgebra.ι K (D.pair v.1) * x) *
          ExteriorAlgebra.map (.inr K P P') y + ExteriorAlgebra.map (.inl K P P') (involute x) *
            ExteriorAlgebra.map (.inr K P P') (ExteriorAlgebra.ι K (D'.pair v.2) * y) := by
    have h : (D.prod D').pair v =
        LinearMap.inl K P P' (D.pair v.1) + LinearMap.inr K P P' (D'.pair v.2) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    rw [h, map_add, add_mul, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_mul_eq_involute_mul
      (LinearMap.inr K P P' _), involute_map, map_mul, map_mul, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι, ← mul_assoc]
  have e' := contractLeft_coprod (D.extend v.1) (D'.extend v.2) x y
  rw [wedge_mk, parity_mk, act_mk, act_mk, act_mk, wedge_mk, wedge_mk, preAct_apply, e,
    preAct_apply, preAct_apply, map_add (ExteriorAlgebra.map _), map_add (ExteriorAlgebra.map _),
    add_mul, mul_add, ← map_add]
  refine congrArg _ (Eq.trans (congrArg _ e') ?_)
  abel

end Fock

end FurtherNotions

end
