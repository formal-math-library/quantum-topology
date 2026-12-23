/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperators

/-!
# Corners of a Banach algebra with an action

## Main results

* `KTheory.AlgAction.isLimitCone_fixedCorner`: a directed family of invariant corners with dense
  union has the algebra as limit.
-/

noncomputable section

namespace KTheory

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [Ring B] [Algebra ℂ B]

/-- The elements whose image an element of the target leaves unchanged on both sides. -/
def fixedCorner (ev : A →ₙₐ[ℂ] B) (e : B) : NonUnitalSubalgebra ℂ A where
  carrier := {a | e * ev a = ev a ∧ ev a * e = ev a}
  add_mem' ha hb := by
    constructor
    · rw [map_add, mul_add, ha.1, hb.1]
    · rw [map_add, add_mul, ha.2, hb.2]
  zero_mem' := by simp
  mul_mem' ha hb := by
    constructor
    · rw [map_mul, ← mul_assoc, ha.1]
    · rw [map_mul, mul_assoc, hb.2]
  smul_mem' z a ha := by
    constructor
    · rw [map_smul, mul_smul_comm, ha.1]
    · rw [map_smul, smul_mul_assoc, ha.2]

variable {ev : A →ₙₐ[ℂ] B} {e : B}

/-- The normed ring of a corner. -/
instance : NonUnitalNormedRing (fixedCorner ev e) :=
  NonUnitalSubalgebra.nonUnitalNormedRing _

/-- The scalars of a corner. -/
instance : NormedSpace ℂ (fixedCorner ev e) where
  norm_smul_le c a := norm_smul_le c (a : A)

/-- The scalars of a corner associate with its product. -/
instance [IsScalarTower ℂ A A] : IsScalarTower ℂ (fixedCorner ev e) (fixedCorner ev e) :=
  inferInstance

/-- The scalars of a corner commute with its product. -/
instance [SMulCommClass ℂ A A] : SMulCommClass ℂ (fixedCorner ev e) (fixedCorner ev e) :=
  inferInstance

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The action on an invariant corner. -/
def AlgAction.fixedCornerAction (α : AlgAction G A)
    (h : ∀ g, ∀ a ∈ fixedCorner ev e, α.toFun g a ∈ fixedCorner ev e) :
    AlgAction G (fixedCorner ev e) where
  toFun g := NonUnitalAlgHom.codRestrict
    ((α.toFun g).comp (NonUnitalSubalgebraClass.subtype _)) _ fun a => h g a a.2
  map_one a := Subtype.ext (α.map_one a)
  map_mul g h a := Subtype.ext (α.map_mul g h a)
  continuous := Continuous.subtype_mk
    (α.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- A directed family of invariant corners with dense union has the algebra as limit. -/
theorem AlgAction.isLimitCone_fixedCorner {ι : Type*} [Preorder ι] (α : AlgAction G A) (e : ι → B)
    (h : ∀ i g, ∀ a ∈ fixedCorner ev (e i), α.toFun g a ∈ fixedCorner ev (e i))
    (hmono : ∀ {i j}, i ≤ j → fixedCorner ev (e i) ≤ fixedCorner ev (e j))
    (hdir : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (hdense : ∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ i, ∃ b ∈ fixedCorner ev (e i), ‖b - a‖ < ε) :
    IsLimitCone (fun i => fixedCorner ev (e i)) α (fun i => α.fixedCornerAction (h i))
      (fun {_ _} hij => NonUnitalSubalgebra.inclusion (hmono hij))
      (fun _ => NonUnitalSubalgebraClass.subtype _) :=
  isLimitCone_subalgebra (fun i => fixedCorner ev (e i)) hmono hdir _ (fun _ _ _ => rfl) hdense

end KTheory
