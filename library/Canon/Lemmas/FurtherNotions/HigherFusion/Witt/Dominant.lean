/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralPair
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension

/-!
# Dimensions of the two sides of a Witt equivalence over super vector spaces

Let the fusion category `C` be a Witt equivalence over `sVec` between the braided fusion categories
`A` and `B`, which have `sVec` as Müger centre.

* `TensorCat.IsWittEquivalenceOver.FPdimCat_mul_FPdimCat`: `FPdim A * FPdim B = (FPdim C) ^ 2`.
* `TensorCat.IsWittEquivalenceOver.two_mul_FPdimCat_le_of_dominant`: if the functor `A ⥤ C` is
  surjective but not full, then `2 * FPdim B ≤ FPdim A`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u₁ u₂ u₃

namespace TensorCat

variable {k : Type v} [Field k] [IsAlgClosed k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [IsFusion k A]
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

variable (k) in
/-- When a surjective tensor functor between fusion categories is not full, the dimension of its
source is at least twice that of its target. -/
theorem two_mul_FPdimCat_le_of_surjective (F : A ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]
    (hF : ∀ Y : C, Simple Y → ∃ (X : A) (f : F.obj X ⟶ Y), f ≠ 0) (hn : ¬ F.Full) :
    2 * FPdimCat k C ≤ FPdimCat k A := by
  classical
  have : Finite (SimpleClass A) := SimpleClass.finite_of_isFiniteAbelian k A
  let _ : Fintype (SimpleClass A) := Fintype.ofFinite _
  have := IsLocallyFinite.hasKernels k A
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  rw [FPdimCat_eq_mul_finsum_of_surjective k F hF, mul_comm, finsum_eq_sum_of_fintype]
  refine mul_le_mul_of_nonneg_left ?_ (FPdimCat_pos k C).le
  by_contra! hlt
  refine hn (full_of_forall_hom_unit_eq_zero k F fun X hX f hf => ?_)
  obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨j⟩ := SimpleClass.nonempty_unit_out_iso k (C := A)
  by_cases hXu : SimpleClass.mk X = SimpleClass.unit k A
  · exact ⟨i.symm ≪≫ eqToIso (congrArg _ hXu) ≪≫ j⟩
  -- the classes of `X` and of the unit object each contribute at least one
  have h1 (a : SimpleClass A) (g : F.obj a.out ⟶ 𝟙_ C) (hg : g ≠ 0) :
      1 ≤ FPdim a.out * (Module.finrank k (F.obj a.out ⟶ 𝟙_ C) : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))
      (by exact_mod_cast Module.finrank_pos_iff_exists_ne_zero.2 ⟨g, hg⟩)
  have h2 := h1 (SimpleClass.mk X) (F.map i.hom ≫ f) fun h =>
    hf ((cancel_epi (F.map i.hom)).1 (h.trans comp_zero.symm))
  have h3 := h1 (SimpleClass.unit k A) (F.map j.hom ≫ (Functor.Monoidal.εIso F).inv) fun h =>
    id_nonzero (𝟙_ C) (by
      rw [← (Functor.Monoidal.εIso F).hom_inv_id, ← Category.id_comp (Functor.Monoidal.εIso F).inv,
        ← F.map_id, ← j.inv_hom_id, F.map_comp, Category.assoc, h, comp_zero, comp_zero])
  have h4 := Finset.sum_le_univ_sum_of_nonneg (s := {SimpleClass.mk X, SimpleClass.unit k A})
    fun a : SimpleClass A => mul_nonneg
      (zero_le_one.trans (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _)))
      (Nat.cast_nonneg (α := ℝ) (Module.finrank k (F.obj a.out ⟶ 𝟙_ C)))
  rw [Finset.sum_pair hXu] at h4
  linarith

namespace IsWittEquivalenceOver

variable [CharZero k] [BraidedCategory A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {eA : (SuperVec k).1 ⥤ A} [eA.Braided] [eA.Additive] [eA.Linear k] [eA.Full] [eA.Faithful]
  {eB : (SuperVec k).1 ⥤ B} [eB.Braided] [eB.Additive] [eB.Linear k] [eB.Full] [eB.Faithful]
  {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal]
  {α : eB ⋙ R ≅ eA ⋙ L}

/-- **The dimensions of the two sides of a Witt equivalence over `sVec`** given by a fusion
category: their product is the square of the dimension of that category. -/
theorem FPdimCat_mul_FPdimCat (h : IsWittEquivalenceOver k eA eB L R α)
    (hA : eA.essImage = mugerCenter A) (hB : eB.essImage = mugerCenter B) :
    FPdimCat k A * FPdimCat k B = FPdimCat k C ^ 2 := by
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
  refine FPdimCat_mul_FPdimCat_of_centralPair k hA hB L R' h.centralize α fun W hW => ?_
  obtain ⟨V, ⟨i⟩⟩ : (eA ⋙ L).essImage W := h.essImage_eq ▸ hW
  exact ⟨eA.obj V, hA ▸ eA.obj_mem_essImage V, ⟨i⟩⟩

/-- **A surjective central action halves the dimension.**  Let a fusion category `C` be a Witt
equivalence over `sVec` from `A` to `B`, such that every simple object of `C` receives a non-zero
morphism from the image of `A`.  If the functor `A ⥤ C` is not full, the dimension of `B` is at most
half of that of `A`. -/
theorem two_mul_FPdimCat_le_of_dominant (h : IsWittEquivalenceOver k eA eB L R α)
    (hA : eA.essImage = mugerCenter A) (hB : eB.essImage = mugerCenter B)
    (hd : ∀ Y : C, Simple Y → ∃ (a : A) (f : (L ⋙ DrinfeldCenter.forget C).obj a ⟶ Y), f ≠ 0)
    (hn : ¬ (L ⋙ DrinfeldCenter.forget C).Full) : 2 * FPdimCat k B ≤ FPdimCat k A := by
  have := h.linear_left.1
  have := h.linear_left.2
  have h₁ := two_mul_FPdimCat_le_of_surjective k (L ⋙ DrinfeldCenter.forget C) hd hn
  have h₂ := h.FPdimCat_mul_FPdimCat hA hB
  have h₃ := FPdimCat_pos k C
  nlinarith

end IsWittEquivalenceOver

end TensorCat
