/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Multifusion

/-!
# Witt equivalences over super vector spaces

* `TensorCat.IsWittEquivalenceOver.isSuperWittEquivalent`: two braided fusion categories between
  which there is a Witt equivalence over `sVec` have the same class in the super Witt group.
-/

open CategoryTheory MonoidalCategory

universe v u₁ u₂ u₃

namespace TensorCat.IsWittEquivalenceOver

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {eA : (SuperVec k).1 ⥤ A} [eA.Braided] [eA.Additive] [eA.Linear k] [eA.Full] [eA.Faithful]
  {eB : (SuperVec k).1 ⥤ B} [eB.Braided] [eB.Additive] [eB.Linear k] [eB.Full] [eB.Faithful]
  {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal]
  {α : eB ⋙ R ≅ eA ⋙ L}

/-- **A Witt equivalence over `sVec` is a super Witt equivalence.**  Two braided fusion categories
with `sVec` as Müger centre, between which there is a Witt equivalence over `sVec`, are Witt
equivalent: their tensor products over `sVec` with suitable relative centres are equivalent. -/
theorem isSuperWittEquivalent (h : IsWittEquivalenceOver k eA eB L R α)
    (hA : eA.essImage = mugerCenter A) (hB : eB.essImage = mugerCenter B) :
    IsSuperWittEquivalent k eA eB := by
  have := h.isMultifusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : L.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (h.linear_left.1.map_add (f := f) (g := g))⟩
  have : L.Linear k := ⟨fun f r => DrinfeldCenter.hom_ext (h.linear_left.2.map_smul f r)⟩
  let R' : RevBraided B ⥤ DrinfeldCenter C := R
  let _ : R'.Monoidal := ‹R.Monoidal›
  let _ : R'.Braided := { braided := h.braided_right }
  have : R'.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (h.linear_right.1.map_add (f := f) (g := g))⟩
  have : R'.Linear k := ⟨fun f r => DrinfeldCenter.hom_ext (h.linear_right.2.map_smul f r)⟩
  have := h.fullyFaithful.1
  have := h.fullyFaithful.2
  refine isSuperWittEquivalent_of_multifusion k hA hB L R' h.centralize α fun W hW => ?_
  obtain ⟨V, ⟨i⟩⟩ : (eA ⋙ L).essImage W := h.essImage_eq ▸ hW
  exact ⟨eA.obj V, hA ▸ eA.obj_mem_essImage V, ⟨i⟩⟩

end TensorCat.IsWittEquivalenceOver
