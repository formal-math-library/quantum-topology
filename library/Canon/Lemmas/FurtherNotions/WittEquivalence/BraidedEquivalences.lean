import Canon.Lemmas.FurtherNotions.WittEquivalence.Examples

/-!
# Braided equivalences as Witt equivalences

A category over which a braided multifusion category is nondegenerate is symmetric and multifusion,
being equivalent to a Müger centre.  A braided equivalence over it between two nondegenerate
categories gives a Witt equivalence.

## Main results

* `TensorCat.IsNondegenerateOver.isMultifusion_source`,
  `TensorCat.IsNondegenerateOver.braiding_comp_braiding`
* `TensorCat.IsWittEquivalenceOver.comp_left`, `TensorCat.IsWittEquivalenceOver.comp_right`: Witt
  equivalences may be moved along braided functors that reach all objects.
* `TensorCat.IsNondegenerateOver.exists_isWittEquivalenceOver`: braided equivalences.
-/

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Source

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {B : Type u₁} [Category.{v₁} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] {e : E ⥤ B} [e.Braided]

/-- **A category over which another one is nondegenerate is multifusion.** -/
theorem IsNondegenerateOver.isMultifusion_source (h : IsNondegenerateOver k e) :
    IsMultifusion k E := by
  have := h.isMultifusion
  obtain ⟨_, _⟩ := h.linear
  obtain ⟨_, _⟩ := h.fullyFaithful
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsLocallyFinite.hasFiniteBiproducts k B
  let _ := IsMultitensor.rigidCategory k B
  let _ : RightRigidCategory (mugerCenter B).FullSubcategory :=
    (mugerCenter B).rightRigidFullSubcategory fun _ hX => centralizer_of_exactPairing hX
  have := SemisimpleAbelian.isMultifusion_fullSubcategory k (mugerCenter B)
    ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩
  exact (SubcategoryLift.isTensorEquivalent (mugerCenter B) e
    (fun X => h.essImage_eq ▸ e.obj_mem_essImage X) fun Y hY => by
      rwa [← h.essImage_eq] at hY).symm.isMultifusion

/-- **A category over which another one is nondegenerate is symmetric.** -/
theorem IsNondegenerateOver.braiding_comp_braiding (h : IsNondegenerateOver k e) (X Y : E) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  have := h.fullyFaithful.2
  Centralize.of_map e (centralize_of_essImage_eq h.essImage_eq X (e.obj Y))

end Source

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [MonoidalCategory E] {A : Type u₁}
  [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] {eA : E ⥤ A} [eA.Monoidal]

/-- **Witt equivalences move along braided functors** that reach all objects. -/
theorem IsWittEquivalenceOver.comp_left {C : Type u₃} [Category.{v₃} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {eB : E ⥤ B} [eB.Monoidal] {L : A ⥤ DrinfeldCenter C}
    [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal] {α : eB ⋙ R ≅ eA ⋙ L}
    (h : IsWittEquivalenceOver k eA eB L R α) {A' : Type u₄} [Category.{v₄} A'] [Preadditive A']
    [Linear k A'] [MonoidalCategory A'] [BraidedCategory A'] (F : A' ⥤ A) [F.Braided] [F.Additive]
    [F.Linear k] [F.EssSurj] {e : E ⥤ A'} [e.Monoidal] (i : eA ≅ e ⋙ F)
    [NatTrans.IsMonoidal i.hom] :
    IsWittEquivalenceOver k e eB (F ⋙ L) R
      (α ≪≫ Functor.isoWhiskerRight i L ≪≫ Functor.associator e F L) where
  isMultifusion := h.isMultifusion
  linear_left := by
    obtain ⟨_, _⟩ := h.linear_left
    exact ⟨inferInstanceAs (F ⋙ L ⋙ DrinfeldCenter.forget C).Additive,
      inferInstanceAs ((F ⋙ L ⋙ DrinfeldCenter.forget C).Linear k)⟩
  linear_right := h.linear_right
  braided_right := h.braided_right
  centralize a b := h.centralize (F.obj a) b
  isMonoidal := by
    have := h.isMonoidal
    dsimp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  fullyFaithful := by
    obtain ⟨_, _⟩ := h.fullyFaithful
    let j : eA ⋙ L ≅ e ⋙ F ⋙ L := Functor.isoWhiskerRight i L ≪≫ Functor.associator e F L
    exact ⟨Functor.Full.of_iso j, Functor.Faithful.of_iso j⟩
  essImage_eq := by
    have hF : (F ⋙ L).essImage = L.essImage := by
      ext Y
      exact ⟨fun ⟨X, ⟨j⟩⟩ => ⟨F.obj X, ⟨j⟩⟩,
        fun ⟨X, ⟨j⟩⟩ => ⟨F.objPreimage X, ⟨L.mapIso (F.objObjPreimageIso X) ≪≫ j⟩⟩⟩
    rw [hF, ← h.essImage_eq]
    exact (Functor.essImage_eq_of_natIso
      (Functor.isoWhiskerRight i L ≪≫ Functor.associator e F L)).symm

/-- Witt equivalences move along braided functors that reach all objects, also at the other end. -/
theorem IsWittEquivalenceOver.comp_right {C : Type u₃} [Category.{v₃} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {eB : E ⥤ B} [eB.Monoidal] {L : A ⥤ DrinfeldCenter C}
    [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal] {α : eB ⋙ R ≅ eA ⋙ L}
    (h : IsWittEquivalenceOver k eA eB L R α) {B' : Type u₄} [Category.{v₄} B'] [Preadditive B']
    [Linear k B'] [MonoidalCategory B'] [BraidedCategory B'] (F : B' ⥤ B) [F.Braided] [F.Additive]
    [F.Linear k] [F.EssSurj] {e : E ⥤ B'} [e.Monoidal] (i : e ⋙ F ≅ eB)
    [NatTrans.IsMonoidal i.hom] :
    IsWittEquivalenceOver k eA e L (F ⋙ R)
      ((Functor.associator e F R).symm ≪≫ Functor.isoWhiskerRight i R ≪≫ α) where
  isMultifusion := h.isMultifusion
  linear_left := h.linear_left
  linear_right := by
    obtain ⟨_, _⟩ := h.linear_right
    exact ⟨inferInstanceAs (F ⋙ R ⋙ DrinfeldCenter.forget C).Additive,
      inferInstanceAs ((F ⋙ R ⋙ DrinfeldCenter.forget C).Linear k)⟩
  braided_right b b' := by
    have h₁ : Functor.LaxMonoidal.μ F b b' ≫ F.map (β_ b' b).inv =
        (β_ (F.obj b') (F.obj b)).inv ≫ Functor.LaxMonoidal.μ F b' b := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc,
        ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_map,
      ← R.map_comp, h₁, R.map_comp, ← Category.assoc, h.braided_right, Category.assoc]
    rfl
  centralize a b := h.centralize a (F.obj b)
  isMonoidal := by
    have := h.isMonoidal
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  fullyFaithful := h.fullyFaithful
  essImage_eq := by
    have hF : (F ⋙ R).essImage = R.essImage := by
      ext Y
      exact ⟨fun ⟨X, ⟨j⟩⟩ => ⟨F.obj X, ⟨j⟩⟩,
        fun ⟨X, ⟨j⟩⟩ => ⟨F.objPreimage X, ⟨R.mapIso (F.objObjPreimageIso X) ≪≫ j⟩⟩⟩
    rw [hF, ← h.essImage_eq]

/-- **A braided equivalence is a Witt equivalence.**  Let `B` be nondegenerate over `E`.  A linear
braided functor from `A` to `B` that reaches all objects and is compatible with the functors from
`E` makes `B` a Witt equivalence from `A` to `B`. -/
theorem IsNondegenerateOver.exists_isWittEquivalenceOver [Preadditive E] [Linear k E]
    [BraidedCategory E] {eB : E ⥤ B} [eB.Braided] (h : IsNondegenerateOver k eB) (F : A ⥤ B)
    [F.Braided] [F.Additive] [F.Linear k] [F.EssSurj] (i : eB ≅ eA ⋙ F)
    [NatTrans.IsMonoidal i.hom] :
    ∃ α, IsWittEquivalenceOver k eA eB (F ⋙ DrinfeldCenter.ofBraided B)
      (DrinfeldCenter.ofReverseBraided B) α :=
  ⟨_, h.isWittEquivalenceOver_self.comp_left F i⟩

end TensorCat
