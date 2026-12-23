/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.ZeroAtInftyMaps
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.UnitInterval

/-!
# Stable subalgebras, products and the mapping cone

An action restricts to the subalgebras it keeps and extends to products.  The mapping cone of an
equivariant map `p : A → B` is the algebra of pairs of an element `a` of `A` and a path in `B`
from `p a` to zero.

## Main results

* `KTheory.AlgAction.restrict`, `KTheory.AlgAction.prod`: the actions.
* `KTheory.mappingCone`, `KTheory.AlgAction.coneAction`: the mapping cone with its action.
-/

open scoped ZeroAtInfty Topology
open ZeroAtInftyContinuousMap

namespace KTheory

/-- A subalgebra of a normed algebra as a normed algebra in its own right: the operations are
those of the subalgebra, found only through the normed structure. -/
def NormedSubalgebra {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (S : NonUnitalSubalgebra ℂ A) : Type _ := S

variable {G : Type*} [Group G] [TopologicalSpace G] {A B C : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalNormedRing C] [NormedSpace ℂ C]

namespace NormedSubalgebra

variable {S : NonUnitalSubalgebra ℂ A}

noncomputable instance : NonUnitalNormedRing (NormedSubalgebra S) :=
  inferInstanceAs (NonUnitalNormedRing S)

noncomputable instance : NormedSpace ℂ (NormedSubalgebra S) :=
  letI : Module ℂ (NormedSubalgebra S) := inferInstanceAs (Module ℂ S)
  { norm_smul_le := fun c x => norm_smul_le c ((show S from x) : A) }

instance : IsScalarTower ℂ (NormedSubalgebra S) (NormedSubalgebra S) :=
  inferInstanceAs (IsScalarTower ℂ S S)

instance : SMulCommClass ℂ (NormedSubalgebra S) (NormedSubalgebra S) :=
  inferInstanceAs (SMulCommClass ℂ S S)

variable (S) in
/-- The inclusion in the whole algebra. -/
def incl : NormedSubalgebra S →ₙₐ[ℂ] A where
  toFun x := x.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (S) in
/-- A map with values in the subalgebra, as a map to it. -/
def lift (f : C →ₙₐ[ℂ] A) (hf : ∀ x, f x ∈ S) : C →ₙₐ[ℂ] NormedSubalgebra S where
  toFun x := ⟨f x, hf x⟩
  map_smul' c x := Subtype.ext (map_smul f c x)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x y)
  map_mul' x y := Subtype.ext (map_mul f x y)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Elements with the same image in the whole algebra agree. -/
@[ext]
theorem ext {x y : NormedSubalgebra S} (h : incl S x = incl S y) : x = y :=
  Subtype.ext h

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The inclusion of a map with values in the subalgebra. -/
@[simp]
theorem incl_lift (f : C →ₙₐ[ℂ] A) (hf : ∀ x, f x ∈ S) (x : C) : incl S (lift S f hf x) = f x :=
  rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The image of an element lies in the subalgebra. -/
theorem incl_mem (x : NormedSubalgebra S) : incl S x ∈ S :=
  x.2

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The inclusion is continuous. -/
theorem continuous_incl : Continuous (incl S) :=
  continuous_subtype_val

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A family in the subalgebra is continuous when its image is. -/
theorem continuous_of_incl {X : Type*} [TopologicalSpace X] {F : X → NormedSubalgebra S}
    (h : Continuous fun t => incl S (F t)) : Continuous F :=
  continuous_induced_rng.2 h

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A closed subalgebra of a Banach algebra is complete. -/
theorem completeSpace_of_isClosed [CompleteSpace A] (h : IsClosed (S : Set A)) :
    CompleteSpace (NormedSubalgebra S) :=
  h.completeSpace_coe

end NormedSubalgebra

namespace AlgAction

variable (α : AlgAction G A) (β : AlgAction G B)

/-- The action on a subalgebra that the action keeps. -/
noncomputable def restrict (S : NonUnitalSubalgebra ℂ A) (hS : ∀ g, ∀ a ∈ S, α.toFun g a ∈ S) :
    AlgAction G (NormedSubalgebra S) where
  toFun g := NormedSubalgebra.lift S ((α.toFun g).comp (NormedSubalgebra.incl S)) fun a =>
    hS g _ a.incl_mem
  map_one _ := NormedSubalgebra.ext (α.map_one _)
  map_mul g h _ := NormedSubalgebra.ext (α.map_mul g h _)
  continuous := NormedSubalgebra.continuous_of_incl (α.continuous.comp
    (continuous_fst.prodMk (NormedSubalgebra.continuous_incl.comp continuous_snd)))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of the restricted action. -/
@[simp]
theorem incl_restrict (S : NonUnitalSubalgebra ℂ A) (hS : ∀ g, ∀ a ∈ S, α.toFun g a ∈ S) (g : G)
    (a : NormedSubalgebra S) :
    NormedSubalgebra.incl S ((α.restrict S hS).toFun g a) =
      α.toFun g (NormedSubalgebra.incl S a) := rfl

/-- The action on a product, componentwise. -/
def prod : AlgAction G (A × B) where
  toFun g := ((α.toFun g).comp (NonUnitalAlgHom.fst ℂ A B)).prod
    ((β.toFun g).comp (NonUnitalAlgHom.snd ℂ A B))
  map_one a := Prod.ext (α.map_one a.1) (β.map_one a.2)
  map_mul g h a := Prod.ext (α.map_mul g h a.1) (β.map_mul g h a.2)
  continuous :=
    (α.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (β.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The values of the action on a product. -/
@[simp]
theorem prod_apply (g : G) (a : A × B) :
    (α.prod β).toFun g a = (α.toFun g a.1, β.toFun g a.2) := rfl

end AlgAction

/-- The mapping cone of a map of algebras: an element of the source with a path from its image
to zero. -/
noncomputable def mappingCone (p : A →ₙₐ[ℂ] B) :
    NonUnitalSubalgebra ℂ (A × C₀(unitInterval, B)) where
  carrier := {q | p q.1 = q.2 0 ∧ q.2 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  mul_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' c q hq := ⟨by simp [hq.1], by simp [hq.2]⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The condition to lie in the mapping cone. -/
@[simp]
theorem mem_mappingCone {p : A →ₙₐ[ℂ] B} {q : A × C₀(unitInterval, B)} :
    q ∈ mappingCone p ↔ p q.1 = q.2 0 ∧ q.2 1 = 0 := Iff.rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The mapping cone of a continuous map is closed. -/
theorem isClosed_mappingCone {p : A →ₙₐ[ℂ] B} (hp : Continuous p) :
    IsClosed (mappingCone p : Set (A × C₀(unitInterval, B))) :=
  (isClosed_eq (hp.comp continuous_fst)
    ((continuous_evalHom (A := B) (0 : unitInterval)).comp continuous_snd)).inter
    (isClosed_eq ((continuous_evalHom (A := B) (1 : unitInterval)).comp continuous_snd)
      continuous_const)

namespace AlgAction

variable {α : AlgAction G A} {β : AlgAction G B}

/-- The action on the mapping cone of an equivariant map. -/
noncomputable def coneAction {p : A →ₙₐ[ℂ] B} (hp : α.IsEquivariant β p) :
    AlgAction G (NormedSubalgebra (mappingCone p)) :=
  (α.prod (β.zeroAtInfty unitInterval)).restrict (mappingCone p) fun g q hq => by
    refine ⟨?_, ?_⟩
    · simp [zeroAtInfty, hp g, hq.1]
    · simp [zeroAtInfty, hq.2]

end AlgAction

end KTheory
