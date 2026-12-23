import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Twisting a bialgebra and its module algebras by a 2-cocycle

Let `c` be an invertible element of `H ⊗ H` for a bialgebra `H` with
`(ε ⊗ id)(c) = 1 = (id ⊗ ε)(c)` and `(Δ ⊗ id)(c) (c ⊗ 1) = (id ⊗ Δ)(c) (1 ⊗ c)`.  The algebra `H`
with the coproduct `h ↦ c⁻¹ Δ(h) c` is a bialgebra, and a module algebra `A` of `H` becomes one of
this bialgebra with the product `a ⊗ b ↦ μ(c ▷ (a ⊗ b))`.

## Main definitions

* `Hopf.IsTwoCocycle`: the conditions on `c`.
* `Hopf.CocycleTwist`: the twisted bialgebra.
* `Bialgebra.ModuleAlgebra.Twisted`: the algebra `A` with the new product.
* `Bialgebra.ModuleAlgebra.twist`: it is a module algebra of the twisted bialgebra.
-/

open TensorProduct

noncomputable section

namespace Hopf

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- A normal left 2-cocycle of a bialgebra `H`: an invertible element `c` of `H ⊗ H` with
`(ε ⊗ id)(c) = 1 = (id ⊗ ε)(c)` and `(Δ ⊗ id)(c) (c ⊗ 1) = (id ⊗ Δ)(c) (1 ⊗ c)`. -/
structure IsTwoCocycle (c : (H ⊗[k] H)ˣ) : Prop where
  /-- `(ε ⊗ id)(c) = 1`. -/
  counit_left : TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H c.val) = 1
  /-- `(id ⊗ ε)(c) = 1`. -/
  counit_right : TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H c.val) = 1
  /-- `(Δ ⊗ id)(c) (c ⊗ 1) = (id ⊗ Δ)(c) (1 ⊗ c)`. -/
  cocycle : Algebra.TensorProduct.assoc k k k H H H
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) c.val *
        (c.val ⊗ₜ[k] 1)) =
    Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) c.val * (1 ⊗ₜ[k] c.val)

/-- The coproduct `h ↦ c⁻¹ Δ(h) c`. -/
def twistComul (c : (H ⊗[k] H)ˣ) : H →ₐ[k] H ⊗[k] H :=
  AlgHom.ofLinearMap
    (LinearMap.mulLeft k (c⁻¹).val ∘ₗ LinearMap.mulRight k c.val ∘ₗ Coalgebra.comul)
    (by simp) fun x y => by simp [mul_assoc]

/-- The twisted coproduct of an element. -/
theorem twistComul_apply (c : (H ⊗[k] H)ˣ) (h : H) :
    twistComul c h = (c⁻¹).val * Coalgebra.comul h * c.val := (mul_assoc _ _ _).symm

/-- The twisted coproduct in the first leg is conjugate to the coproduct. -/
theorem map_twistComul_id (c : (H ⊗[k] H)ˣ) (x : H ⊗[k] H) :
    Algebra.TensorProduct.map (twistComul c) (AlgHom.id k H) x =
      ((c⁻¹).val ⊗ₜ[k] 1) *
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) x *
          (c.val ⊗ₜ[k] 1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b => simp [twistComul_apply]

/-- The twisted coproduct in the second leg is conjugate to the coproduct. -/
theorem map_id_twistComul (c : (H ⊗[k] H)ˣ) (x : H ⊗[k] H) :
    Algebra.TensorProduct.map (AlgHom.id k H) (twistComul c) x =
      (1 ⊗ₜ[k] (c⁻¹).val) *
        Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) x *
          (1 ⊗ₜ[k] c.val) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b => simp [twistComul_apply]

/-- The algebra `H` with the coproduct `h ↦ c⁻¹ Δ(h) c`, for a 2-cocycle `c`. -/
def CocycleTwist {c : (H ⊗[k] H)ˣ} (_ : IsTwoCocycle c) : Type _ := H

namespace IsTwoCocycle

variable {c : (H ⊗[k] H)ˣ} (hc : IsTwoCocycle c)
include hc

/-- The twisted coproduct is coassociative. -/
theorem assoc_map_twistComul (h : H) : Algebra.TensorProduct.assoc k k k H H H
    (Algebra.TensorProduct.map (twistComul c) (AlgHom.id k H) (twistComul c h)) =
      Algebra.TensorProduct.map (AlgHom.id k H) (twistComul c) (twistComul c h) := by
  set α := Algebra.TensorProduct.assoc k k k H H H
  set f := Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)
  set g := Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)
  have h₁ : α (f (Coalgebra.comul h)) = g (Coalgebra.comul h) := Coalgebra.coassoc_apply h
  have h₂ : (((c⁻¹).val ⊗ₜ[k] (1 : H)) * f (c⁻¹).val) * (f c.val * (c.val ⊗ₜ[k] 1)) = 1 := by
    rw [mul_assoc, ← mul_assoc (f _), ← map_mul, Units.inv_mul, map_one, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul]
    rfl
  have h₃ : (g c.val * ((1 : H) ⊗ₜ[k] c.val)) * (((1 : H) ⊗ₜ[k] (c⁻¹).val) * g (c⁻¹).val) = 1 := by
    rw [mul_assoc, ← mul_assoc (_ ⊗ₜ[k] _), Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv,
      one_mul, ← Algebra.TensorProduct.one_def, one_mul, ← map_mul, Units.mul_inv, map_one]
  have h₄ : α (((c⁻¹).val ⊗ₜ[k] (1 : H)) * f (c⁻¹).val) =
      ((1 : H) ⊗ₜ[k] (c⁻¹).val) * g (c⁻¹).val := by
    refine left_inv_eq_right_inv ?_ h₃
    rw [← hc.cocycle, ← map_mul, h₂, map_one]
  rw [map_twistComul_id, map_id_twistComul, twistComul_apply, map_mul f, map_mul f, map_mul g,
    map_mul g, ← mul_assoc, ← mul_assoc, mul_assoc _ (f c.val), map_mul α, map_mul α, h₁, h₄,
    hc.cocycle]
  simp only [mul_assoc]
  rfl

/-- `(ε ⊗ id) Δ = id` for the twisted coproduct. -/
theorem map_counit_id_twistComul (h : H) :
    Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H) (twistComul c h) =
      1 ⊗ₜ[k] h := by
  set f := Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)
  have h₁ : f c.val = 1 := (TensorProduct.lid k H).injective <|
    (hc.counit_left : _).trans (by simp [Algebra.TensorProduct.one_def])
  have h₂ : f (c⁻¹).val = 1 := by
    rw [← mul_one (f _), ← h₁, ← map_mul, Units.inv_mul, map_one, h₁]
  rw [twistComul_apply, map_mul, map_mul, h₁, h₂, one_mul, mul_one]
  exact Coalgebra.rTensor_counit_comul h

/-- `(id ⊗ ε) Δ = id` for the twisted coproduct. -/
theorem map_id_counit_twistComul (h : H) :
    Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H) (twistComul c h) =
      h ⊗ₜ[k] 1 := by
  set f := Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)
  have h₁ : f c.val = 1 := (TensorProduct.rid k H).injective <|
    (hc.counit_right : _).trans (by simp [Algebra.TensorProduct.one_def])
  have h₂ : f (c⁻¹).val = 1 := by
    rw [← mul_one (f _), ← h₁, ← map_mul, Units.inv_mul, map_one, h₁]
  rw [twistComul_apply, map_mul, map_mul, h₁, h₂, one_mul, mul_one]
  exact Coalgebra.lTensor_counit_comul h

end IsTwoCocycle

namespace CocycleTwist

variable {c : (H ⊗[k] H)ˣ} (hc : IsTwoCocycle c)

instance : Ring (CocycleTwist hc) := inferInstanceAs (Ring H)

instance : Algebra k (CocycleTwist hc) := inferInstanceAs (Algebra k H)

instance : Coalgebra k (CocycleTwist hc) where
  comul := (twistComul c).toLinearMap
  counit := Coalgebra.counit (R := k) (A := H)
  coassoc := LinearMap.ext hc.assoc_map_twistComul
  rTensor_counit_comp_comul := LinearMap.ext hc.map_counit_id_twistComul
  lTensor_counit_comp_comul := LinearMap.ext hc.map_id_counit_twistComul

instance : Bialgebra k (CocycleTwist hc) :=
  Bialgebra.mk' k (CocycleTwist hc) (Bialgebra.counit_one (R := k) (A := H))
    (fun {a b} => Bialgebra.counit_mul (R := k) (A := H) a b) (map_one (twistComul c))
    (fun {a b} => map_mul (twistComul c) a b)

/-- The coproduct of the twisted bialgebra. -/
theorem comul_def (h : H) : Coalgebra.comul (R := k) (A := CocycleTwist hc) h =
    (c⁻¹).val * Coalgebra.comul (R := k) h * c.val :=
  twistComul_apply c h

/-- The counit of the twisted bialgebra. -/
theorem counit_def (h : H) : Coalgebra.counit (R := k) (A := CocycleTwist hc) h =
    Coalgebra.counit (R := k) h := rfl

end CocycleTwist

end Hopf

namespace Bialgebra.ModuleAlgebra

open Hopf

variable {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]
  (M : ModuleAlgebra k H A)

/-- The action of `H ⊗ H` on `A ⊗ A`. -/
def actPair : H ⊗[k] H →ₐ[k] Module.End k (A ⊗[k] A) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map M.act M.act)

/-- The action of `H ⊗ H` on pure tensors. -/
@[simp] theorem actPair_tmul (g h : H) (a b : A) :
    M.actPair (g ⊗ₜ[k] h) (a ⊗ₜ[k] b) = M.act g a ⊗ₜ[k] M.act h b := rfl

/-- The action of `H ⊗ H` in the form of `Bialgebra.ModuleAlgebra.act_mul`. -/
theorem map_lift_act (t : H ⊗[k] H) (a b : A) :
    _root_.TensorProduct.map (_root_.TensorProduct.lift M.act.toLinearMap)
      (_root_.TensorProduct.lift M.act.toLinearMap)
      (_root_.TensorProduct.tensorTensorTensorComm k H H A A (t ⊗ₜ[k] (a ⊗ₜ[k] b))) =
        M.actPair t (a ⊗ₜ[k] b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, LinearMap.add_apply]
  | tmul g h => simp

/-- `h ▷ (a b) = μ (Δ(h) ▷ (a ⊗ b))`. -/
theorem act_mul' (h : H) (x : A ⊗[k] A) :
    M.act h (LinearMap.mul' k A x) =
      LinearMap.mul' k A (M.actPair (Coalgebra.comul (R := k) h) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rw [LinearMap.mul'_apply, M.act_mul, map_lift_act]

/-- The product `a ⊗ b ↦ μ (t ▷ (a ⊗ b))`. -/
def mulBy (t : H ⊗[k] H) : A ⊗[k] A →ₗ[k] A := LinearMap.mul' k A ∘ₗ M.actPair t

/-- `h ▷ μ (c ▷ x) = μ (c ▷ (c⁻¹ Δ(h) c ▷ x))`. -/
theorem act_mulBy (c : (H ⊗[k] H)ˣ) (h : H) (x : A ⊗[k] A) :
    M.act h (M.mulBy c.val x) = M.mulBy c.val (M.actPair (twistComul c h) x) := by
  rw [mulBy, LinearMap.comp_apply, act_mul', LinearMap.comp_apply, twistComul_apply,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← mul_assoc,
    ← mul_assoc, Units.mul_inv, one_mul]

/-- The action of `H ⊗ H ⊗ H` on `A ⊗ A ⊗ A`. -/
def actTriple : (H ⊗[k] H) ⊗[k] H →ₐ[k] Module.End k ((A ⊗[k] A) ⊗[k] A) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map M.actPair M.act)

/-- The action of `H ⊗ H ⊗ H` on `A ⊗ A ⊗ A`, with the other brackets. -/
def actTriple' : H ⊗[k] (H ⊗[k] H) →ₐ[k] Module.End k (A ⊗[k] (A ⊗[k] A)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map M.act M.actPair)

/-- The two actions of `H ⊗ H ⊗ H` agree. -/
theorem actTriple'_assoc (t : (H ⊗[k] H) ⊗[k] H) (x : (A ⊗[k] A) ⊗[k] A) :
    M.actTriple' (Algebra.TensorProduct.assoc k k k H H H t)
        (_root_.TensorProduct.assoc k A A A x) =
      _root_.TensorProduct.assoc k A A A (M.actTriple t x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul s l =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hs, ht]
    | tmul g h =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x d =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        | tmul a b => rfl

/-- The product of three factors with the brackets on the left. -/
theorem mulBy_mulBy_left (t : H ⊗[k] H) (x : (A ⊗[k] A) ⊗[k] A) :
    M.mulBy t ((M.mulBy t).rTensor A x) = LinearMap.mul' k A ((LinearMap.mul' k A).rTensor A
      (M.actTriple (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) t *
        (t ⊗ₜ[k] 1)) x)) := by
  have h : ∀ (s : H ⊗[k] H) (y : (A ⊗[k] A) ⊗[k] A),
      M.actPair s ((LinearMap.mul' k A).rTensor A y) = (LinearMap.mul' k A).rTensor A
        (M.actTriple (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) s) y) :=
      fun s y => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul g h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x d =>
        rw [LinearMap.rTensor_tmul]
        exact congrArg (· ⊗ₜ[k] M.act h d) (M.act_mul' g x)
  have e : M.actTriple (t ⊗ₜ[k] 1) = (M.actPair t).rTensor A :=
    TensorProduct.ext' fun x d => by
      change M.actPair t x ⊗ₜ[k] M.act 1 d = _
      simp
  rw [map_mul, Module.End.mul_apply, ← h, e, ← LinearMap.comp_apply (LinearMap.rTensor A _),
    ← LinearMap.rTensor_comp]
  rfl

/-- The product of three factors with the brackets on the right. -/
theorem mulBy_mulBy_right (t : H ⊗[k] H) (x : A ⊗[k] (A ⊗[k] A)) :
    M.mulBy t ((M.mulBy t).lTensor A x) = LinearMap.mul' k A ((LinearMap.mul' k A).lTensor A
      (M.actTriple' (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) t *
        (1 ⊗ₜ[k] t)) x)) := by
  have h : ∀ (s : H ⊗[k] H) (y : A ⊗[k] (A ⊗[k] A)),
      M.actPair s ((LinearMap.mul' k A).lTensor A y) = (LinearMap.mul' k A).lTensor A
        (M.actTriple' (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) s)
          y) := fun s y => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul g h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul d x =>
        rw [LinearMap.lTensor_tmul]
        exact congrArg (M.act g d ⊗ₜ[k] ·) (M.act_mul' h x)
  have e : M.actTriple' (1 ⊗ₜ[k] t) = (M.actPair t).lTensor A :=
    TensorProduct.ext' fun d x => by
      change M.act 1 d ⊗ₜ[k] M.actPair t x = _
      simp
  rw [map_mul, Module.End.mul_apply, ← h, e, ← LinearMap.comp_apply (LinearMap.lTensor A _),
    ← LinearMap.lTensor_comp]
  rfl

variable {c : (H ⊗[k] H)ˣ} (hc : IsTwoCocycle c)

include hc in
/-- The twisted product is associative. -/
theorem mulBy_assoc (a b d : A) : M.mulBy c.val (M.mulBy c.val (a ⊗ₜ[k] b) ⊗ₜ[k] d) =
    M.mulBy c.val (a ⊗ₜ[k] M.mulBy c.val (b ⊗ₜ[k] d)) := by
  have h₁ := M.mulBy_mulBy_left c.val ((a ⊗ₜ[k] b) ⊗ₜ[k] d)
  have h₂ := M.mulBy_mulBy_right c.val (a ⊗ₜ[k] (b ⊗ₜ[k] d))
  rw [LinearMap.rTensor_tmul] at h₁
  rw [LinearMap.lTensor_tmul, ← hc.cocycle] at h₂
  have h₃ := M.actTriple'_assoc (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H)
    (AlgHom.id k H) c.val * (c.val ⊗ₜ[k] 1)) ((a ⊗ₜ[k] b) ⊗ₜ[k] d)
  rw [_root_.TensorProduct.assoc_tmul] at h₃
  rw [h₁, h₂, h₃]
  generalize M.actTriple _ _ = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x d =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b => simp [mul_assoc]

/-- The product with `1` on the left. -/
theorem mulBy_one_tmul (t : H ⊗[k] H) (a : A) : M.mulBy t (1 ⊗ₜ[k] a) = M.act
    (_root_.TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H t)) a := by
  induction t using TensorProduct.induction_on with
  | zero => simp [mulBy]
  | add s t hs ht =>
    simp only [mulBy, map_add, LinearMap.comp_add, LinearMap.add_apply] at hs ht ⊢
    rw [hs, ht]
  | tmul g h => simp [mulBy, M.act_one]

/-- The product with `1` on the right. -/
theorem mulBy_tmul_one (t : H ⊗[k] H) (a : A) : M.mulBy t (a ⊗ₜ[k] 1) = M.act
    (_root_.TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H t)) a := by
  induction t using TensorProduct.induction_on with
  | zero => simp [mulBy]
  | add s t hs ht =>
    simp only [mulBy, map_add, LinearMap.comp_add, LinearMap.add_apply] at hs ht ⊢
    rw [hs, ht]
  | tmul g h => simp [mulBy, M.act_one]

/-- The algebra `A` with the product `a ⊗ b ↦ μ (c ▷ (a ⊗ b))`, for a 2-cocycle `c`. -/
def Twisted (_ : ModuleAlgebra k H A) {c : (H ⊗[k] H)ˣ} (_ : IsTwoCocycle c) : Type _ := A

namespace Twisted

instance : AddCommGroup (M.Twisted hc) := inferInstanceAs (AddCommGroup A)

instance : Module k (M.Twisted hc) := inferInstanceAs (Module k A)

instance : Ring (M.Twisted hc) where
  __ := (inferInstance : AddCommGroup (M.Twisted hc))
  mul a b := M.mulBy c.val (a ⊗ₜ[k] b)
  one := (1 : A)
  left_distrib (a b d : A) := by
    change M.mulBy c.val (a ⊗ₜ[k] (b + d)) = _
    rw [TensorProduct.tmul_add, map_add]
    rfl
  right_distrib (a b d : A) := by
    change M.mulBy c.val ((a + b) ⊗ₜ[k] d) = _
    rw [TensorProduct.add_tmul, map_add]
    rfl
  zero_mul (a : A) := by
    change M.mulBy c.val ((0 : A) ⊗ₜ[k] a) = _
    rw [TensorProduct.zero_tmul, map_zero]
    rfl
  mul_zero (a : A) := by
    change M.mulBy c.val (a ⊗ₜ[k] (0 : A)) = _
    rw [TensorProduct.tmul_zero, map_zero]
    rfl
  mul_assoc := M.mulBy_assoc hc
  one_mul a := (M.mulBy_one_tmul c.val a).trans (by rw [hc.counit_left, map_one]; rfl)
  mul_one a := (M.mulBy_tmul_one c.val a).trans (by rw [hc.counit_right, map_one]; rfl)

instance : Algebra k (M.Twisted hc) :=
  Algebra.ofModule
    (fun r (a b : A) => by
      change M.mulBy c.val ((r • a) ⊗ₜ[k] b) = _
      rw [← TensorProduct.smul_tmul', map_smul]
      rfl)
    (fun r (a b : A) => by
      change M.mulBy c.val (a ⊗ₜ[k] (r • b)) = _
      rw [TensorProduct.tmul_smul, map_smul]
      rfl)

/-- The product of the twisted algebra. -/
theorem mul_def (a b : M.Twisted hc) :
    a * b = M.mulBy c.val (TensorProduct.tmul k (M := A) (N := A) a b) :=
  rfl

end Twisted

/-- The twisted algebra is a module algebra of the twisted bialgebra, with the same action. -/
def twist : ModuleAlgebra k (CocycleTwist hc) (M.Twisted hc) where
  act := M.act
  act_mul h a b := by
    have e : LinearMap.mul' k (M.Twisted hc) = M.mulBy c.val :=
      TensorProduct.ext' fun a b => rfl
    rw [e]
    exact (M.act_mulBy c h _).trans
      (congrArg (M.mulBy c.val) (M.map_lift_act (twistComul c h) a b)).symm
  act_one h := M.act_one h

end Bialgebra.ModuleAlgebra
