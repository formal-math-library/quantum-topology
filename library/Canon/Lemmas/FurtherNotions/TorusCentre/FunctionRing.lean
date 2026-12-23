/-
Vectors over a ring that contains the functions on a projective scheme after a base change.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseChange
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Vectors over a larger ring of functions

Let `K` be a field over `R`, and `S` an `R`-algebra.  A commutative ring `F` over `S` and `K` may
have more automorphisms than `S ⊗ K`.  The vectors over `S` embed into the vectors over `F`, if the
functions do.

## Main definitions

* `FurtherNotions.TorusCentre.functionMap`: the functions over `S` as members of `F`.
* `FurtherNotions.TorusCentre.vectorMap`: the vectors over `S` as vectors over `F`.
* `FurtherNotions.TorusCentre.vectorAction`: the action of an algebra over `S` on the vectors over `F`.

## Main results

* `FurtherNotions.TorusCentre.vectorMap_injective`
-/

open StatementNotions.GenusOne TensorProduct

namespace FurtherNotions.TorusCentre

variable (R K S F V : Type*) [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V] [CommRing S] [Algebra R S] [CommRing F] [Algebra R F]
  [Algebra S F] [IsScalarTower R S F] [Algebra K F] [IsScalarTower R K F]

/-- The functions over `S` as members of a ring that contains `S` and `K`. -/
def functionMap : S ⊗[R] K →ₐ[R] F :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R S F) (IsScalarTower.toAlgHom R K F)

theorem functionMap_tmul (s : S) (c : K) :
    functionMap R K S F (s ⊗ₜ c) = algebraMap S F s * algebraMap K F c :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ s c

/-- The vectors over `S` as vectors over a larger ring. -/
def vectorMap : Extend R S V →+ F ⊗[K] V :=
  TensorProduct.liftAddHom
    { toFun s :=
        { toFun v := algebraMap S F s ⊗ₜ v
          map_zero' := tmul_zero V _
          map_add' v w := tmul_add _ v w }
      map_zero' := AddMonoidHom.ext fun v => by simp
      map_add' s t := AddMonoidHom.ext fun v => by simp [add_tmul] }
    fun r s v => by
      change algebraMap S F (r • s) ⊗ₜ[K] v = algebraMap S F s ⊗ₜ (r • v)
      rw [← algebraMap_smul K r v, ← smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem vectorMap_tmul (s : S) (v : V) :
    vectorMap R K S F V (Extend.tmul R S s v) = algebraMap S F s ⊗ₜ v := rfl

theorem vectorMap_smul (c : S ⊗[R] K) (v : Extend R S V) :
    vectorMap R K S F V (c • v) = functionMap R K S F c • vectorMap R K S F V v := by
  induction c with
  | zero => simp
  | add c c' h h' => simp only [add_smul, map_add, h, h']
  | tmul s c =>
    induction v using Extend.induction_on with
    | zero => simp
    | add v w h h' => simp only [smul_add, map_add, h, h']
    | tmul t v =>
      rw [Extend.tmul_smul_tmul, vectorMap_tmul, vectorMap_tmul, functionMap_tmul, smul_tmul',
        smul_eq_mul, mul_right_comm, mul_comm _ (algebraMap K F c), ← Algebra.smul_def c,
        smul_tmul c, map_mul]

theorem vectorMap_injective (h : Function.Injective (functionMap R K S F)) :
    Function.Injective (vectorMap R K S F V) := by
  let q : K ⊗[R] S →ₗ[K] F := (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K F)
    (IsScalarTower.toAlgHom R S F)).toLinearMap
  have hq : Function.Injective q := by
    have hq' (z) : q z = functionMap R K S F (TensorProduct.comm R K S z) := by
      induction z with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul k s => simp [q, functionMap, mul_comm, Algebra.ofId_apply]
    exact fun y z hyz => (TensorProduct.comm R K S).injective (h (by rw [← hq', ← hq', hyz]))
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange R K K V S
  have hv (z : Extend R S V) : vectorMap R K S F V z = TensorProduct.comm K V F
      (q.lTensor V (c.symm (TensorProduct.comm R S V (Extend.toTensor R S V z)))) := by
    induction z using Extend.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s v =>
      change _ = TensorProduct.comm K V F (v ⊗ₜ q (1 ⊗ₜ s))
      simp [q, vectorMap_tmul]
  intro y z hyz
  rw [hv, hv] at hyz
  exact (TensorProduct.comm R S V).injective (c.symm.injective
    (Module.Flat.lTensor_preserves_injective_linearMap q hq
      ((TensorProduct.comm K V F).injective hyz)))

variable (A : Type*) [Ring A] [Algebra R A] [Module A V] [IsScalarTower R A V] [SMulCommClass K A V]

/-- The action of the extension of an algebra on the vectors over a larger ring. -/
def vectorAction : S ⊗[R] A →ₐ[R] Module.End F (F ⊗[K] V) :=
  haveI : SMulCommClass A K V := .symm _ _ _
  Algebra.TensorProduct.lift
    (((Algebra.ofId F (Module.End F (F ⊗[K] V))).restrictScalars R).comp
      (IsScalarTower.toAlgHom R S F))
    (((Module.End.baseChangeHom K F V).restrictScalars R).comp (Algebra.lsmul R K V))
    fun s _ => Algebra.commute_algebraMap_left (algebraMap S F s) _

theorem vectorAction_tmul (s : S) (a : A) (c : F) (v : V) :
    vectorAction R K S F V A (s ⊗ₜ a) (c ⊗ₜ v) = (algebraMap S F s * c) ⊗ₜ (a • v) :=
  have : SMulCommClass A K V := .symm _ _ _
  LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul _ _ _ s a) (c ⊗ₜ v)

end FurtherNotions.TorusCentre
