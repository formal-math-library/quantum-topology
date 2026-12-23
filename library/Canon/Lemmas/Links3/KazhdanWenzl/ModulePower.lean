/-
The tensor powers of a module, in the category of modules and as Mathlib has them.
-/
import Canon.Published3.KazhdanWenzl.HeckeRepresentation
import Canon.Published3.YangBaxter.HeckeRepresentation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Hecke algebras on the tensor powers of a module

The tensor power `BraidRep.tensorPow V n` of a module `V` in the category of modules is isomorphic
to `⨂[k]^n V`, and the isomorphism carries the two actions of the Hecke algebra to each other.

* `powerEquiv V n`: the isomorphism, with its values `powerEquiv_zero` and `powerEquiv_succ` on pure
  tensors.
* `powerEquiv_adjacentOperator`: an operator on two neighbouring factors.
* `powerEquiv_heckeRepresentation`: the representations of the Hecke algebra.
-/

namespace Published3.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep
open scoped TensorProduct

universe u

section Cons

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]

/-- A vector in front of a tensor power: `x ⊗ (v₁ ⊗ ⋯ ⊗ vₙ)` goes to `x ⊗ v₁ ⊗ ⋯ ⊗ vₙ`. -/
noncomputable def consEquiv (n : ℕ) : V ⊗[k] (⨂[k]^n V) ≃ₗ[k] ⨂[k]^(n + 1) V :=
  TensorProduct.congr (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm
      (.refl k _) ≪≫ₗ
    TensorPower.mulEquiv ≪≫ₗ TensorPower.cast k V (Nat.add_comm 1 n)

theorem consEquiv_tmul {n : ℕ} (x : V) (f : Fin n → V) :
    consEquiv k V n (x ⊗ₜ[k] PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (Fin.cons x f : Fin (n + 1) → V) := by
  rw [consEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_symm_apply']
  refine (congrArg (TensorPower.cast k V _) (TensorPower.tprod_mul_tprod k _ f)).trans
    ((TensorPower.cast_tprod k V _ _).trans (congrArg _ ?_))
  rw [Fin.append_left_eq_cons]
  rfl

end Cons

variable {k : Type u} [CommRing k] (V : ModuleCat.{u} k)

/-- The two tensor powers of a module are isomorphic: the pure tensor of `v₀, …, vₙ` goes to
`v₀ ⊗ (v₁ ⊗ ⋯ (vₙ ⊗ 1))`. -/
noncomputable def powerEquiv : (n : ℕ) → (⨂[k]^n V) ≃ₗ[k] (tensorPow V n : ModuleCat k)
  | 0 => PiTensorProduct.isEmptyEquiv (Fin 0)
  | n + 1 => (consEquiv k V n).symm ≪≫ₗ TensorProduct.congr (.refl k V) (powerEquiv n)

theorem powerEquiv_zero (f : Fin 0 → V) :
    (powerEquiv V 0 (PiTensorProduct.tprod k f) : k) = (1 : k) :=
  PiTensorProduct.isEmptyEquiv_apply_tprod (R := k) (Fin 0) f

theorem powerEquiv_succ {n : ℕ} (f : Fin (n + 1) → V) :
    powerEquiv V (n + 1) (PiTensorProduct.tprod k f) =
      f 0 ⊗ₜ[k] powerEquiv V n (PiTensorProduct.tprod k (Fin.tail f)) := by
  have h : (consEquiv k V n).symm (PiTensorProduct.tprod k f) =
      f 0 ⊗ₜ[k] PiTensorProduct.tprod k (Fin.tail f) := by
    rw [LinearEquiv.symm_apply_eq, consEquiv_tmul, Fin.cons_self_tail]
  exact congrArg (TensorProduct.congr (.refl k V) (powerEquiv V n)) h

/-- Two vectors put into the first two places. -/
theorem powerEquiv_insertTwo_zero {n : ℕ} (h : (0 : Fin (n + 2)) ≠ 1) (f : Fin (n + 2) → V)
    (z : V ⊗[k] V) : powerEquiv V (n + 2) (TensorPower.insertTwo h f z) =
      TensorProduct.assoc k V V (tensorPow V n : ModuleCat k)
        (z ⊗ₜ[k] powerEquiv V n (PiTensorProduct.tprod k (Fin.tail (Fin.tail f)))) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, TensorProduct.zero_tmul, map_zero]; rfl
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, TensorProduct.add_tmul, map_add]
    rfl
  | tmul x y =>
    have h1 : Function.update (Function.update f 0 x) 1 y 0 = x := by simp [h]
    have h2 : Fin.tail (Function.update (Function.update f 0 x) 1 y) =
        Function.update (Fin.tail f) 0 y := by
      rw [← Fin.succ_zero_eq_one, Fin.tail_update_succ, Fin.tail_update_zero]
    rw [TensorPower.insertTwo_tmul, powerEquiv_succ, h1, h2, powerEquiv_succ,
      Function.update_self, Fin.tail_update_zero]
    rfl

/-- Two vectors put into later places. -/
theorem powerEquiv_insertTwo_succ {n : ℕ} {a b : Fin n} (h : a ≠ b) (h' : a.succ ≠ b.succ)
    (f : Fin (n + 1) → V) (z : V ⊗[k] V) : powerEquiv V (n + 1) (TensorPower.insertTwo h' f z) =
      f 0 ⊗ₜ[k] powerEquiv V n (TensorPower.insertTwo h (Fin.tail f) z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, TensorProduct.tmul_zero]; rfl
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, TensorProduct.tmul_add]
    rfl
  | tmul x y =>
    rw [TensorPower.insertTwo_tmul, TensorPower.insertTwo_tmul, powerEquiv_succ,
      Fin.tail_update_succ, Fin.tail_update_succ,
      Function.update_of_ne (Fin.succ_ne_zero b).symm,
      Function.update_of_ne (Fin.succ_ne_zero a).symm]

/-- **Operators on neighbouring factors.** The isomorphism of the two tensor powers carries the
operators given by an endomorphism of `V ⊗ V` to each other. -/
theorem powerEquiv_adjacentOperator (R : V ⊗ V ⟶ V ⊗ V) : ∀ (n : ℕ) (i : Fin (n - 1))
    (t : ⨂[k]^n V), powerEquiv V n (TensorPower.adjacentOperator k V n i R.hom t) =
      (adjacent R n i).hom (powerEquiv V n t)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | n + 2, i, t => by
    refine LinearMap.congr_fun (f := (powerEquiv V (n + 2)).toLinearMap ∘ₗ
      TensorPower.adjacentOperator k V (n + 2) i R.hom) (g := (adjacent R (n + 2) i).hom ∘ₗ
        (powerEquiv V (n + 2)).toLinearMap) (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)) t
    change powerEquiv V (n + 2) (TensorPower.adjacentOperator k V (n + 2) i R.hom
      (PiTensorProduct.tprod k f)) =
        (adjacent R (n + 2) i).hom (powerEquiv V (n + 2) (PiTensorProduct.tprod k f))
    induction i using Fin.cases with
    | zero =>
      rw [TensorPower.adjacentOperator_tprod (n := n + 2) (0 : Fin (n + 1)) (a := 0) (b := 1)
        (by simp) rfl rfl, powerEquiv_insertTwo_zero, powerEquiv_succ, powerEquiv_succ]
      rfl
    | succ j =>
      have h : j.castSucc ≠ j.succ := j.castSucc_lt_succ.ne
      rw [TensorPower.adjacentOperator_tprod j.succ (a := j.castSucc.succ) (b := j.succ.succ)
        (fun h' => h (Fin.succ_injective _ h')) rfl rfl, powerEquiv_insertTwo_succ V h]
      refine (congrArg (fun w => f 0 ⊗ₜ[k] powerEquiv V (n + 1) w)
        (TensorPower.adjacentOperator_tprod (n := n + 1) j h rfl rfl R.hom
          (Fin.tail f)).symm).trans ?_
      rw [powerEquiv_adjacentOperator R (n + 1) j, powerEquiv_succ V f]
      rfl

/-- The braid relation for an endomorphism of `V ⊗ V`, written with linear maps. -/
theorem yangBaxter_of_braid {R : V ⊗ V ⟶ V ⊗ V}
    (h : onFirst R V ≫ V ◁ R ≫ onFirst R V = V ◁ R ≫ onFirst R V ≫ V ◁ R) :
    (TensorProduct.assoc k V V V).conj (R.hom.rTensor V) * R.hom.lTensor V *
        (TensorProduct.assoc k V V V).conj (R.hom.rTensor V) =
      R.hom.lTensor V * (TensorProduct.assoc k V V V).conj (R.hom.rTensor V) * R.hom.lTensor V :=
  congrArg ModuleCat.Hom.hom h

/-- The quadratic relation for an endomorphism of `V ⊗ V`, written with linear maps. -/
theorem quadratic_hom {R : V ⊗ V ⟶ V ⊗ V} {a b : k} (h : R ≫ R = a • R + b • 𝟙 (V ⊗ V)) :
    (R.hom * R.hom : Module.End k (V ⊗[k] V)) = a • R.hom + b • 1 :=
  congrArg ModuleCat.Hom.hom h

/-- **Hecke algebras on the tensor powers of a module.** The isomorphism of the two tensor powers
carries the two representations of the Hecke algebra to each other. -/
theorem powerEquiv_heckeRepresentation {R : V ⊗ V ⟶ V ⊗ V} {a b : k}
    (hT : R ≫ R = a • R + b • 𝟙 (V ⊗ V))
    (hbraid : onFirst R V ≫ V ◁ R ≫ onFirst R V = V ◁ R ≫ onFirst R V ≫ V ◁ R) (n : ℕ)
    (x : HeckeAlgebraB k a b n) (t : ⨂[k]^n V) :
    powerEquiv V n (YangBaxter.heckeRepresentation R.hom (yangBaxter_of_braid V hbraid)
        (quadratic_hom V hT) n x t) =
      (heckeRep R hT hbraid n x).hom (powerEquiv V n t) := by
  let e : End (tensorPow V n) →ₐ[k] Module.End k (tensorPow V n : ModuleCat k) :=
    { (ModuleCat.endRingEquiv (tensorPow V n)).toRingHom with commutes' := fun _ => rfl }
  have h : ((powerEquiv V n).conjAlgEquiv k).toAlgHom.comp
      (YangBaxter.heckeRepresentation R.hom (yangBaxter_of_braid V hbraid) (quadratic_hom V hT) n) =
        e.comp (heckeRep R hT hbraid n) := by
    refine HeckeAlgebraB.algHom_ext a b fun i => LinearMap.ext fun w => ?_
    have h1 : YangBaxter.heckeRepresentation R.hom (yangBaxter_of_braid V hbraid)
        (quadratic_hom V hT) n (HeckeAlgebraB.T a b i) =
          TensorPower.adjacentOperator k V n i R.hom :=
      HeckeAlgebraB.lift_T a b _ _ _ _ i
    have h2 : heckeRep R hT hbraid n (HeckeAlgebraB.T a b i) = adjacent R n i :=
      HeckeAlgebraB.lift_T a b _ _ _ _ i
    change powerEquiv V n (YangBaxter.heckeRepresentation R.hom (yangBaxter_of_braid V hbraid)
        (quadratic_hom V hT) n (HeckeAlgebraB.T a b i) ((powerEquiv V n).symm w)) =
      (heckeRep R hT hbraid n (HeckeAlgebraB.T a b i)).hom w
    rw [h1, h2, powerEquiv_adjacentOperator, LinearEquiv.apply_symm_apply]
  have h' : powerEquiv V n (YangBaxter.heckeRepresentation R.hom (yangBaxter_of_braid V hbraid)
        (quadratic_hom V hT) n x ((powerEquiv V n).symm (powerEquiv V n t))) =
      (heckeRep R hT hbraid n x).hom (powerEquiv V n t) :=
    LinearMap.congr_fun (DFunLike.congr_fun h x) (powerEquiv V n t)
  rwa [LinearEquiv.symm_apply_apply] at h'

end Published3.KazhdanWenzl
