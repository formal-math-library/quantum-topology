/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Frame

/-!
# Frames padded with zero vectors

A frame of a space of morphisms may be given more vectors, all zero.

## Main definitions

* `Published3.Links.padFrame`: a frame padded with zero vectors along an embedding of the
  index sets.
-/

universe w v u

open CategoryTheory MonoidalCategory Canon CraneYetter.Bridge

namespace Published3.Links

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {X Y : C} {κ κ' : Type*} [Fintype κ]
  [Fintype κ']

/-- A frame padded with zero vectors along an embedding of the index sets. -/
noncomputable def padFrame (F : Frame k X Y κ) (e : κ ↪ κ') : Frame k X Y κ' where
  vec := Function.extend e F.vec 0
  dual := Function.extend e F.dual 0
  expand h := by
    conv_rhs => rw [← F.expand h]
    symm
    refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_
    · rw [Function.extend_apply' F.vec _ _ (by simpa using hi), Pi.zero_apply, smul_zero]
    · rw [e.injective.extend_apply, e.injective.extend_apply]

variable (F : Frame k X Y κ) (e : κ ↪ κ')

/-- The vectors of a padded frame. -/
@[simp]
theorem padFrame_vec_apply (i : κ) : (padFrame F e).vec (e i) = F.vec i :=
  e.injective.extend_apply ..

/-- The dual vectors of a padded frame. -/
@[simp]
theorem padFrame_dual_apply (i : κ) : (padFrame F e).dual (e i) = F.dual i :=
  e.injective.extend_apply ..

/-- The vectors that are added are zero. -/
theorem padFrame_vec_of_notMem {i : κ'} (hi : i ∉ Set.range e) : (padFrame F e).vec i = 0 :=
  Function.extend_apply' _ _ _ hi

end Published3.Links
