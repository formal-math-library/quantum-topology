/-
Examples of actions and coactions of Hopf algebras on algebras.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Actions and coactions of Hopf algebras

* `FurtherTheory.HopfActions.regularComodule`, `FurtherTheory.HopfActions.adjointModule`: a Hopf
  algebra with its coproduct and with its adjoint action.
* `FurtherTheory.HopfActions.ofAut`, `FurtherTheory.HopfActions.onGroup`: an algebra on which a
  group acts, such as the group algebra of a group on which it acts.
* `FurtherTheory.HopfActions.diagonal`: the group algebra of a subgroup with `n ↦ n ⊗ n`.
-/

universe u v w

open TensorProduct Coalgebra

noncomputable section

namespace FurtherTheory.HopfActions

section Hopf

variable (k : Type u) [CommRing k] (H : Type v) [Ring H] [HopfAlgebra k H]

/-- A Hopf algebra as a comodule algebra for its coproduct. -/
def regularComodule : Bialgebra.ComoduleAlgebra k H H where
  coact := Bialgebra.comulAlgHom k H
  coassoc := Coalgebra.coassoc
  counit_coact := by
    ext x
    simp

/-- A Hopf algebra as a module algebra for its adjoint action. -/
def adjointModule : Bialgebra.ModuleAlgebra k H H where
  act := AlgHom.ofLinearMap (Hopf.adjoint k) (LinearMap.ext Hopf.adjoint_one_left)
    fun x y => LinearMap.ext (Hopf.adjoint_mul_left x y)
  act_mul x y z := by
    refine (Hopf.adjoint_mul_right x y z).trans ?_
    conv_rhs => rw [← (ℛ k x).eq]
    simp [TensorProduct.sum_tmul]
  act_one x := (Hopf.adjoint_one_right x).trans (Algebra.algebraMap_eq_smul_one _)

end Hopf

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {A : Type w} [Ring A] [Algebra k A]

/-- An algebra on which a group acts by automorphisms, as a module algebra. -/
def ofAut (φ : G →* (A ≃ₐ[k] A)) : Bialgebra.ModuleAlgebra k (MonoidAlgebra k G) A where
  act := MonoidAlgebra.lift k _ G
    { toFun := fun g => (φ g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, LinearMap.add_apply, hf, hg, map_add, TensorProduct.add_tmul, map_add, map_add,
        map_add]
    | single g r =>
      simp [MonoidAlgebra.lift_single, TensorProduct.tensorTensorTensorComm_tmul]
  act_one h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, map_add, add_smul]
    | single g r => simp [MonoidAlgebra.lift_single]

/-- The action of a group element. -/
theorem ofAut_single (φ : G →* (A ≃ₐ[k] A)) (g : G) (a : A) :
    (ofAut φ).act (MonoidAlgebra.single g 1) a = φ g a := by
  simp [ofAut, MonoidAlgebra.lift_single]

variable (k)

/-- The action of `k[G]` on the group algebra of a group on which `G` acts. -/
def onGroup {K : Type w} [Group K] (φ : G →* MulAut K) :
    Bialgebra.ModuleAlgebra k (MonoidAlgebra k G) (MonoidAlgebra k K) :=
  ofAut
    { toFun := fun g => MonoidAlgebra.domCongr k k (φ g)
      map_one' := AlgEquiv.ext fun x => by
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | single n r => simp
      map_mul' := fun g h => AlgEquiv.ext fun x => by
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | single n r => simp }

/-- The action of a group element on a group element. -/
theorem onGroup_single {K : Type w} [Group K] (φ : G →* MulAut K) (g : G) (n : K) :
    (onGroup k φ).act (MonoidAlgebra.single g 1) (MonoidAlgebra.single n 1) =
      MonoidAlgebra.single (φ g n) 1 := by
  rw [onGroup, ofAut_single]
  simp

/-- The coaction `n ↦ n ⊗ n` of `k[G]` on the group algebra of a subgroup. -/
def diagonal (N : Subgroup G) :
    Bialgebra.ComoduleAlgebra k (MonoidAlgebra k G) (MonoidAlgebra k N) where
  coact := MonoidAlgebra.lift k _ N
    { toFun := fun n => MonoidAlgebra.single (n : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single n (1 : k)
      map_one' := rfl
      map_mul' := fun m n => by simp [MonoidAlgebra.single_mul_single] }
  coassoc := by
    refine MonoidAlgebra.lhom_ext' fun n => LinearMap.ext_ring ?_
    simp [MonoidAlgebra.lift_single]
  counit_coact := by
    refine MonoidAlgebra.lhom_ext' fun n => LinearMap.ext_ring ?_
    simp [MonoidAlgebra.lift_single]

/-- The coaction on an element of the subgroup. -/
theorem diagonal_single (N : Subgroup G) (n : N) :
    (diagonal k N).coact (MonoidAlgebra.single n 1) =
      MonoidAlgebra.single (n : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single n (1 : k) := by
  simp [diagonal, MonoidAlgebra.lift_single]

end FurtherTheory.HopfActions

end
