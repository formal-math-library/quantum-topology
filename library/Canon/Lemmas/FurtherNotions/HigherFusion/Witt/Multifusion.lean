/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.Indecomposable
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralPair
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.WittGroup.SmallModels

/-!
# Two categories over super vector spaces that act centrally on a multifusion category

* `TensorCat.exists_isBraidedEquivalent_center_of_unit_end`: when the endomorphisms of the unit
  object of the Drinfeld centre of a multifusion category are the scalars, this centre is that of a
  fusion category.
* `TensorCat.isSuperWittEquivalent_of_multifusion`: a multifusion category with central actions of
  `A` and of the reverse of `B` that centralize each other, agree on `sVec` and have it as common
  centralizer makes `A` and `B` Witt equivalent over `sVec`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u u₁ u₂

namespace TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C]

/-- When the endomorphisms of the unit object of the Drinfeld centre of a multifusion category are
the scalars, the centre is that of a fusion category. -/
theorem exists_isBraidedEquivalent_center_of_unit_end (h0 : 𝟙 (𝟙_ C) ≠ 0)
    (h : ∀ s : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C), ∃ c : k, s = c • 𝟙 _) :
    ∃ (D : Type (v + 1)) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D),
      IsFusion k D ∧ IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) := by
  have hC : IsIndecomposableMultifusion k C := by
    refine DefectTQFT.Walls.isIndecomposableMultifusion_of_central k inferInstance h0
      fun t htt ht => ?_
    obtain ⟨s, rfl⟩ := FurtherNotions.exists_forget_map_eq ht
    obtain ⟨c, rfl⟩ := h s
    rw [DrinfeldCenter.forget_map_smul k c (𝟙 (𝟙_ (DrinfeldCenter C)))] at htt ⊢
    change (c • 𝟙 (𝟙_ C)) ≫ (c • 𝟙 (𝟙_ C)) = c • 𝟙 (𝟙_ C) at htt
    have hcc : c * c = c := smul_left_injective k h0 (by simpa [smul_smul] using htt)
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  have hC' := FurtherTheorems.CentreMonoidality.isIndecomposable hC
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC'.1
  have hF := isFusion_component k R hU
  exact exists_small_isBraidedEquivalent_drinfeldCenter k (DrinfeldCenter C)
    (Column.isBraidedEquivalent_center_diag k R (Column.exists_mem_of_isIndecomposable k R hC'))

variable [CharZero k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {e : (SuperVec k).1 ⥤ A} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  {e' : (SuperVec k).1 ⥤ B} [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

/-- **A multifusion category with two commuting central actions is a Witt equivalence.**  Let `A`
and `B` be braided fusion categories with `sVec` as Müger centre, and let `A` and the reverse of `B`
act centrally on a multifusion category so that the actions centralize each other and agree on
`sVec`.  If the action of `sVec` is fully faithful and everything that centralizes both actions
comes from `sVec`, then `A` and `B` are Witt equivalent over `sVec`. -/
theorem isSuperWittEquivalent_of_multifusion (he : e.essImage = mugerCenter A)
    (he' : e'.essImage = mugerCenter B) (L : A ⥤ DrinfeldCenter C) [L.Braided] [L.Additive]
    [L.Linear k] (R : RevBraided B ⥤ DrinfeldCenter C) [R.Braided] [R.Additive] [R.Linear k]
    (hc : ∀ a b, Centralize (L.obj a) (R.obj b)) (α : RevBraided.superEmb e' ⋙ R ≅ e ⋙ L)
    [(e ⋙ L).Full] [(e ⋙ L).Faithful]
    (hcen : centralizer (L.essImage ⊔ R.essImage) ≤ (mugerCenter A).map L) :
    IsSuperWittEquivalent k e e' := by
  have hS := SuperVec.isFusion k
  -- the endomorphisms of the unit object of the centre come from super vector spaces
  have hend : ∀ s : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C), ∃ c : k, s = c • 𝟙 _ :=
    fun s => by
      let ε := Functor.Monoidal.εIso (e ⋙ L)
      obtain ⟨t, ht⟩ := (e ⋙ L).map_surjective (ε.inv ≫ s ≫ ε.hom)
      obtain ⟨c, rfl⟩ := (IsFusion.unit_end (k := k) (C := (SuperVec k).1)).2 t
      refine ⟨c, ?_⟩
      have h : ε.inv ≫ s ≫ ε.hom = c • 𝟙 _ := by
        rw [← ht, Algebra.algebraMap_eq_smul_one, Functor.map_smul]
        exact congrArg (c • ·) ((e ⋙ L).map_id _)
      rw [← cancel_epi ε.inv, ← cancel_mono ε.hom, Category.assoc, h, Linear.comp_smul,
        Category.comp_id, Linear.smul_comp, ε.inv_hom_id]
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => by
    have h1 : 𝟙 (𝟙_ (DrinfeldCenter C)) = 0 := DrinfeldCenter.hom_ext h
    have h2 : (e ⋙ L).map (𝟙 (𝟙_ (SuperVec k).1)) = (e ⋙ L).map 0 := by
      rw [Functor.map_zero, ← Category.id_comp ((e ⋙ L).map _),
        ← Functor.Monoidal.η_ε (e ⋙ L), ← Category.id_comp (Functor.LaxMonoidal.ε (e ⋙ L)), h1]
      simp
    exact one_ne_zero (α := k) ((IsFusion.unit_end (k := k) (C := (SuperVec k).1)).1 (by
      rw [map_one, map_zero]
      exact (e ⋙ L).map_injective h2))
  obtain ⟨D, _, _, _, _, _, _, _, Φ, _, hΦ, _⟩ :=
    exists_isBraidedEquivalent_center_of_unit_end k h0 hend
  have := hΦ.additive
  have := hΦ.linear
  have : (e ⋙ L ⋙ Φ).Full := inferInstanceAs ((e ⋙ L) ⋙ Φ).Full
  refine isSuperWittEquivalent_of_centralPair k he he' (L ⋙ Φ) (R ⋙ Φ)
    (fun a b => (hc a b).map Φ) (Functor.isoWhiskerRight α Φ) fun W hW => ?_
  let i := Φ.objObjPreimageIso W
  obtain ⟨a, ha, ⟨j⟩⟩ := hcen (Φ.objPreimage W) (by
    rintro Z (⟨a, ⟨j⟩⟩ | ⟨b, ⟨j⟩⟩)
    · exact Centralize.of_map Φ
        ((hW _ (Or.inl ⟨a, ⟨Φ.mapIso j⟩⟩)).of_iso_left i.symm)
    · exact Centralize.of_map Φ
        ((hW _ (Or.inr ⟨b, ⟨Φ.mapIso j⟩⟩)).of_iso_left i.symm))
  exact ⟨a, ha, ⟨Φ.mapIso j ≪≫ i⟩⟩

end TensorCat
