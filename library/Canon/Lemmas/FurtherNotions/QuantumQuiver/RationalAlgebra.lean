/-
Algebras in the category of representations of a reductive group, as module algebras.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.QuantumGroup.ClassicalRepMonoidal
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Algebras in `Rep(G)`

A module algebra over the enveloping algebra `U(𝔤)` of a connected reductive group `G` is an algebra
in `Rep(G)` as soon as it is locally finite and spanned by vectors of integral weight, and every
algebra in `Rep(G)` is such a module algebra.

## Main definitions

* `FurtherNotions.rationalRep`, `FurtherNotions.rationalMonObj`: the algebra in `Rep(G)` of a module
  algebra that is locally finite and spanned by weight vectors.
* `FurtherNotions.ringOfMonObj`, `FurtherNotions.algebraOfMonObj`, `FurtherNotions.moduleAlgebraOfMonObj`: the
  module algebra of an algebra in `Rep(G)`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct MonObj

noncomputable section

namespace FurtherNotions

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

section ToRep

variable {A : Type u} [Ring A] [Algebra k A]
  (M : Bialgebra.ModuleAlgebra k (G.envelopingAlgebra k) A)

/-- The multiplication of a module algebra is a homomorphism of representations. -/
theorem isRepHom_mul' : Hopf.IsRepHom (Hopf.tensorRep M.act M.act) M.act (LinearMap.mul' k A) := by
  intro h
  refine TensorProduct.ext' fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mul'_apply, M.act_mul,
    Hopf.tensorRep_apply]
  generalize Coalgebra.comul (R := k) h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Module.endTensorEndAlgHom_apply]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy, LinearMap.add_apply]

/-- The unit of a module algebra is a homomorphism of representations. -/
theorem isRepHom_linearMap :
    Hopf.IsRepHom (Hopf.trivialRep k (G.envelopingAlgebra k)) M.act (Algebra.linearMap k A) := by
  intro h
  refine LinearMap.ext fun r => ?_
  simp [Algebra.algebraMap_eq_smul_one, M.act_one, smul_smul, mul_comm]

variable (hfin : ∀ a : A, ∃ W : Submodule k A, a ∈ W ∧ Module.Finite k W ∧
    ∀ h, ∀ b ∈ W, M.act h b ∈ W)
  (hwt : ⨆ x : Λ, weightSpace G k M.act x = ⊤)

/-- A module algebra that is locally finite and spanned by vectors of integral weight, as an object
of `Rep(G)`. -/
def rationalRep : ClassicalRep G k :=
  ⟨A, M.act, hfin, hwt⟩

/-- It is an algebra in `Rep(G)`. -/
@[instance_reducible]
def rationalMonObj : MonObj (rationalRep M hfin hwt) where
  one := ⟨Algebra.linearMap k A, isRepHom_linearMap M⟩
  mul := ⟨LinearMap.mul' k A, isRepHom_mul' M⟩
  one_mul := ClassicalRep.hom_ext (TensorProduct.ext' fun (r : k) (a : A) => by
    change algebraMap k A r * a = r • a
    rw [Algebra.smul_def])
  mul_one := ClassicalRep.hom_ext (TensorProduct.ext' fun (a : A) (r : k) => by
    change a * algebraMap k A r = r • a
    rw [Algebra.smul_def, Algebra.commutes])
  mul_assoc := ClassicalRep.hom_ext (TensorProduct.ext_threefold fun (a b c : A) =>
    mul_assoc a b c)

end ToRep

section OfRep

variable (V : ClassicalRep G k) [MonObj V]

/-- The multiplication of an algebra in `Rep(G)`, as a linear map. -/
def mulMap : V.V ⊗[k] V.V →ₗ[k] V.V := μ[V].1

/-- The unit of an algebra in `Rep(G)`, as a linear map. -/
def oneMap : k →ₗ[k] V.V := η[V].1

/-- The multiplication commutes with the action of the enveloping algebra. -/
theorem mulMap_equivariant (h : G.envelopingAlgebra k) (t : V.V ⊗[k] V.V) :
    mulMap V (Hopf.tensorRep V.ρ V.ρ h t) = V.ρ h (mulMap V t) :=
  μ[V].2.apply h t

/-- The unit commutes with the action of the enveloping algebra, which acts on scalars by the
counit. -/
theorem oneMap_equivariant (h : G.envelopingAlgebra k) (r : k) :
    oneMap V (Coalgebra.counit (R := k) h * r) = V.ρ h (oneMap V r) :=
  η[V].2.apply h r

/-- The product of a multiple of the unit with `x` is that multiple of `x`. -/
theorem mulMap_oneMap_tmul (r : k) (x : V.V) : mulMap V (oneMap V r ⊗ₜ x) = r • x :=
  LinearMap.congr_fun (congrArg Subtype.val (MonObj.one_mul V)) (r ⊗ₜ x)

/-- The product of `x` with a multiple of the unit is that multiple of `x`. -/
theorem mulMap_tmul_oneMap (r : k) (x : V.V) : mulMap V (x ⊗ₜ oneMap V r) = r • x :=
  LinearMap.congr_fun (congrArg Subtype.val (MonObj.mul_one V)) (x ⊗ₜ r)

/-- The ring under an algebra in `Rep(G)`. -/
@[instance_reducible]
def ringOfMonObj : Ring V.V :=
  { (inferInstance : AddCommGroup V.V) with
    one := oneMap V 1
    mul := fun x y => mulMap V (x ⊗ₜ y)
    one_mul := fun x => (mulMap_oneMap_tmul V 1 x).trans (one_smul k x)
    mul_one := fun x => (mulMap_tmul_oneMap V 1 x).trans (one_smul k x)
    mul_assoc := fun x y z =>
      LinearMap.congr_fun (congrArg Subtype.val (MonObj.mul_assoc V)) ((x ⊗ₜ y) ⊗ₜ z)
    left_distrib := fun x y z =>
      (congrArg (mulMap V) (TensorProduct.tmul_add x y z)).trans (map_add _ _ _)
    right_distrib := fun x y z =>
      (congrArg (mulMap V) (TensorProduct.add_tmul x y z)).trans (map_add _ _ _)
    zero_mul := fun x =>
      (congrArg (mulMap V) (TensorProduct.zero_tmul _ x)).trans (map_zero _)
    mul_zero := fun x =>
      (congrArg (mulMap V) (TensorProduct.tmul_zero _ x)).trans (map_zero _) }

/-- The algebra under an algebra in `Rep(G)`. -/
@[instance_reducible]
def algebraOfMonObj : @Algebra k V.V _ (ringOfMonObj V).toSemiring :=
  letI := ringOfMonObj V
  { (inferInstance : Module k V.V) with
    algebraMap :=
      { toFun := oneMap V
        map_one' := rfl
        map_mul' := fun r s => by
          refine Eq.trans ?_ (mulMap_oneMap_tmul V r (oneMap V s)).symm
          rw [← map_smul, smul_eq_mul]
        map_zero' := map_zero _
        map_add' := map_add _ }
    commutes' := fun r x => (mulMap_oneMap_tmul V r x).trans (mulMap_tmul_oneMap V r x).symm
    smul_def' := fun r x => (mulMap_oneMap_tmul V r x).symm }

/-- The module algebra under an algebra in `Rep(G)`. -/
def moduleAlgebraOfMonObj :
    @Bialgebra.ModuleAlgebra k (G.envelopingAlgebra k) V.V _ _ _ (ringOfMonObj V).toSemiring
      (algebraOfMonObj V) :=
  letI := ringOfMonObj V
  letI := algebraOfMonObj V
  { act := V.ρ
    act_mul := fun h a b => by
      refine (mulMap_equivariant V h (a ⊗ₜ b)).symm.trans ?_
      rw [Hopf.tensorRep_apply]
      generalize Coalgebra.comul (R := k) h = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [Module.endTensorEndAlgHom_apply]; rfl
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy, LinearMap.add_apply]
    act_one := fun h => by
      refine (oneMap_equivariant V h 1).symm.trans ?_
      exact map_smul (oneMap V) (Coalgebra.counit (R := k) h) 1 }

end OfRep

end FurtherNotions

end
