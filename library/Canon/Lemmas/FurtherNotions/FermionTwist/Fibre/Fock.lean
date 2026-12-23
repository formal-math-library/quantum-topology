import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Wick
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Fock spaces

The spinors on a bordism have boundary values in a quadratic space `V`.  Let `P` be the dual of the
space of spinors.  The Fock space is the exterior algebra of `P` modulo the contractions with the
spinors whose boundary values vanish, and `V` acts on it with the relations of the Clifford algebra.

## Main definitions

* `FurtherNotions.Filling Q P`: spinors with boundary values in a quadratic space.
* `FurtherNotions.Fock D`: the Fock space.
* `FurtherNotions.Fock.parity D`: its parity.
* `FurtherNotions.Fock.act D`: the action of the boundary values.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open Module (Dual)

variable {K : Type*} [Field K] {V P : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P]
  [Module K P] {Q : QuadraticForm K V}

/-- Spinors with boundary values in a quadratic space `V`, given by the space `P` of functionals on
them. The functionals that a boundary value gives vanish exactly on a Lagrangian subspace. -/
structure Filling (Q : QuadraticForm K V) (P : Type*) [AddCommGroup P] [Module K P] where
  /-- The functional on the spinors that a boundary value gives. -/
  pair : V →ₗ[K] P
  /-- The extension of a boundary value to a spinor. -/
  extend : V →ₗ[K] Dual K P
  extend_pair : ∀ v, extend v (pair v) = Q v
  pair_eq_zero : ∀ v, (∀ w, pair w = 0 → QuadraticMap.polar Q v w = 0) → pair v = 0

theorem Filling.extend_add_extend (D : Filling Q P) (v w : V) :
    D.extend v (D.pair w) + D.extend w (D.pair v) = QuadraticMap.polar Q v w := by
  have h := D.extend_pair (v + w)
  rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, D.extend_pair,
    D.extend_pair] at h
  rw [QuadraticMap.polar, ← h]
  ring

/-- The Fock space: the exterior algebra of the functionals, modulo the contractions with spinors
whose boundary values vanish. -/
def Fock (D : Filling Q P) : Type _ :=
  ExteriorAlgebra K P ⧸ contractions (LinearMap.range D.pair)

namespace Fock

variable (D : Filling Q P)

instance : AddCommGroup (Fock D) :=
  inferInstanceAs (AddCommGroup (ExteriorAlgebra K P ⧸ contractions (LinearMap.range D.pair)))

instance : Module K (Fock D) :=
  inferInstanceAs (Module K (ExteriorAlgebra K P ⧸ contractions (LinearMap.range D.pair)))

/-- The quotient map. -/
def mk : ExteriorAlgebra K P →ₗ[K] Fock D :=
  (contractions (LinearMap.range D.pair)).mkQ

theorem mk_surjective : Function.Surjective (mk D) :=
  Submodule.mkQ_surjective _

variable {D} in
theorem mk_eq_zero {x : ExteriorAlgebra K P} :
    mk D x = 0 ↔ x ∈ contractions (LinearMap.range D.pair) :=
  Submodule.Quotient.mk_eq_zero _

variable {D} in
theorem mk_eq_mk {x y : ExteriorAlgebra K P} :
    mk D x = mk D y ↔ x - y ∈ contractions (LinearMap.range D.pair) :=
  Submodule.Quotient.eq _

/-- A linear map on the exterior algebra that kills the contractions gives one on the Fock space. -/
def lift {N : Type*} [AddCommGroup N] [Module K N] (f : ExteriorAlgebra K P →ₗ[K] N)
    (hf : ∀ d : Dual K P, (∀ v, d (D.pair v) = 0) → ∀ x, f (contractLeft d x) = 0) :
    Fock D →ₗ[K] N :=
  Submodule.liftQ _ f (contractions_le fun d hd x => hf d (fun v => hd _ ⟨v, rfl⟩) x)

theorem lift_mk {N : Type*} [AddCommGroup N] [Module K N] (f : ExteriorAlgebra K P →ₗ[K] N)
    (hf) (x : ExteriorAlgebra K P) : lift D f hf (mk D x) = f x :=
  Submodule.liftQ_apply _ _ _

variable {D} in
theorem mk_contractLeft {d : Dual K P} (hd : ∀ v, d (D.pair v) = 0) (x : ExteriorAlgebra K P) :
    mk D (contractLeft d x) = 0 :=
  mk_eq_zero.2 (contractLeft_mem_contractions (by rintro _ ⟨v, rfl⟩; exact hd v) x)

/-- The parity of the Fock space. -/
def parity : Fock D →ₗ[K] Fock D :=
  lift D (mk D ∘ₗ involute.toLinearMap) fun d hd x => by
    change mk D (involute (contractLeft d x)) = 0
    rw [involute_contractLeft, map_neg, mk_contractLeft hd, neg_zero]

theorem parity_mk (x : ExteriorAlgebra K P) : parity D (mk D x) = mk D (involute x) :=
  lift_mk D _ _ x

/-- The action of the boundary values on the exterior algebra. -/
def preAct : V →ₗ[K] ExteriorAlgebra K P →ₗ[K] ExteriorAlgebra K P :=
  LinearMap.mul K (ExteriorAlgebra K P) ∘ₗ ExteriorAlgebra.ι K ∘ₗ D.pair + contractLeft ∘ₗ D.extend

theorem preAct_apply (v : V) (x : ExteriorAlgebra K P) : preAct D v x =
    ExteriorAlgebra.ι K (D.pair v) * x + contractLeft (D.extend v) x :=
  rfl

theorem preAct_contractLeft (v : V) (d : Dual K P) (x : ExteriorAlgebra K P) :
    preAct D v (contractLeft d x) = d (D.pair v) • x - contractLeft d (preAct D v x) := by
  have e : contractLeft d (ExteriorAlgebra.ι K (D.pair v) * x) =
      d (D.pair v) • x - ExteriorAlgebra.ι K (D.pair v) * contractLeft d x :=
    CliffordAlgebra.contractLeft_ι_mul _ _ x
  rw [preAct_apply, preAct_apply, map_add, e, CliffordAlgebra.contractLeft_comm]
  abel

/-- The relations of the Clifford algebra. -/
theorem preAct_preAct (v : V) (x : ExteriorAlgebra K P) :
    preAct D v (preAct D v x) = Q v • x := by
  have e : ∀ y, contractLeft (D.extend v) (ExteriorAlgebra.ι K (D.pair v) * y) =
      D.extend v (D.pair v) • y - ExteriorAlgebra.ι K (D.pair v) * contractLeft (D.extend v) y :=
    fun y => CliffordAlgebra.contractLeft_ι_mul _ _ y
  rw [preAct_apply, preAct_apply, map_add, e, D.extend_pair,
    CliffordAlgebra.contractLeft_contractLeft, mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul]
  abel

/-- The action of the boundary values on the Fock space. -/
def act : V →ₗ[K] Fock D →ₗ[K] Fock D where
  toFun v := lift D (mk D ∘ₗ preAct D v) fun d hd x => by
    rw [LinearMap.comp_apply, preAct_contractLeft, hd, zero_smul, zero_sub, map_neg,
      mk_contractLeft hd, neg_zero]
  map_add' v w := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := mk_surjective D x
    rw [LinearMap.add_apply, lift_mk, lift_mk, lift_mk, map_add, LinearMap.comp_apply,
      LinearMap.add_apply, map_add]
    rfl
  map_smul' r v := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := mk_surjective D x
    rw [RingHom.id_apply, LinearMap.smul_apply, lift_mk, lift_mk, map_smul, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul]
    rfl

theorem act_mk (v : V) (x : ExteriorAlgebra K P) : act D v (mk D x) = mk D (preAct D v x) :=
  rfl

/-- The relations of the Clifford algebra. -/
theorem act_act (v : V) (x : Fock D) : act D v (act D v x) = Q v • x := by
  obtain ⟨x, rfl⟩ := mk_surjective D x
  rw [act_mk, act_mk, preAct_preAct, map_smul]

/-- The action of the boundary values is odd. -/
theorem parity_act (v : V) (x : Fock D) : parity D (act D v x) = -act D v (parity D x) := by
  obtain ⟨x, rfl⟩ := mk_surjective D x
  rw [act_mk, parity_mk, parity_mk, act_mk, ← map_neg, preAct_apply, preAct_apply, map_add,
    involute_ι_mul, involute_contractLeft, neg_add]

theorem parity_parity (x : Fock D) : parity D (parity D x) = x := by
  obtain ⟨x, rfl⟩ := mk_surjective D x
  rw [parity_mk, parity_mk, CliffordAlgebra.involute_involute]

end Fock

end FurtherNotions

end
