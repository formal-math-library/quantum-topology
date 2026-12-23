/-
Locally indicable groups.
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Locally indicable groups

A group is locally indicable when each of its non-trivial finitely generated subgroups has a
non-zero map to the integers.  The property passes to subgroups, and free groups have it.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

variable {A : Type*} [Group A]

/-- Each non-trivial finitely generated subgroup maps onto a non-trivial subgroup of the
integers. -/
def IsLocallyIndicable (A : Type*) [Group A] : Prop :=
  ∀ H : Subgroup A, H.FG → H ≠ ⊥ → ∃ ψ : ↥H →* Multiplicative ℤ, ψ ≠ 1

/-- A group that embeds in a locally indicable group is locally indicable. -/
theorem IsLocallyIndicable.of_injective {B : Type*} [Group B] (hA : IsLocallyIndicable A)
    (f : B →* A) (hf : Function.Injective f) : IsLocallyIndicable B := by
  intro H hH hne
  obtain ⟨ψ, hψ⟩ := hA (H.map f)
    ((Subgroup.fg_iff_submonoid_fg _).2 (((Subgroup.fg_iff_submonoid_fg _).1 hH).map f))
    ((Subgroup.map_eq_bot_iff_of_injective H hf).not.2 hne)
  let e := H.equivMapOfInjective f hf
  refine ⟨ψ.comp e.toMonoidHom, fun h => hψ ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h y)

/-- In a group with a locally indicable subgroup each finitely generated subgroup of that subgroup
maps non-trivially to the integers. -/
theorem IsLocallyIndicable.exists_hom {S B : Subgroup A} (hS : IsLocallyIndicable ↥S)
    (hB : B ≤ S) (hfg : B.FG) (hne : B ≠ ⊥) : ∃ ψ : ↥B →* Multiplicative ℤ, ψ ≠ 1 := by
  have : Group.FG ↥B := (Group.fg_iff_subgroup_fg B).2 hfg
  have h := hS.of_injective (Subgroup.inclusion hB) (Subgroup.inclusion_injective hB) ⊤
    this.out fun h => hne ((Subgroup.eq_bot_iff_forall B).2 fun x hx => by
      have : (⟨x, hx⟩ : ↥B) ∈ (⊤ : Subgroup ↥B) := Subgroup.mem_top _
      rw [h, Subgroup.mem_bot] at this
      exact congrArg Subtype.val this)
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ.comp Subgroup.topEquiv.symm.toMonoidHom, fun h => hψ ?_⟩
  ext ⟨x, hx⟩
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- Free groups are locally indicable. -/
theorem isLocallyIndicable_freeGroup (α : Type*) : IsLocallyIndicable (FreeGroup α) := by
  intro H _ hne
  classical
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators ↥H) with hX | ⟨⟨x⟩⟩
  · exact absurd ((Subgroup.eq_bot_iff_forall H).2 fun y hy => congrArg Subtype.val
      ((IsFreeGroup.toFreeGroup ↥H).injective
        (Subsingleton.elim _ _) : (⟨y, hy⟩ : ↥H) = 1)) hne
  · refine ⟨IsFreeGroup.lift fun y => if y = x then Multiplicative.ofAdd 1 else 1, fun h => ?_⟩
    have := DFunLike.congr_fun h (IsFreeGroup.of x)
    simp at this

end TreeSpelling
