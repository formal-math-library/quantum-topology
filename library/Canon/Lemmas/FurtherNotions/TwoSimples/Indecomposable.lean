/-
A multifusion category whose Drinfeld centre is fusion is indecomposable.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter

/-!
# A decomposition of a monoidal category is seen by its Drinfeld centre

In a product of two monoidal categories the endomorphism of the unit object that is the identity in
the first factor and zero in the second acts in the same way on the left and on the right of every
object.  Such endomorphisms are those of the unit object of the Drinfeld centre.  So when the unit
object of the centre has only scalar endomorphisms, as in a fusion category, one of the factors is
zero.

* `FurtherNotions.isIndecomposable_of_isFusion_drinfeldCenter`: a multifusion category whose Drinfeld
  centre is a fusion category is indecomposable.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace FurtherNotions

/-- An endomorphism of the unit object that acts in the same way on both sides of every object is an
endomorphism of the unit object of the Drinfeld centre. -/
theorem exists_forget_map_eq {M : Type u} [Category.{v} M] [MonoidalCategory M]
    {r : 𝟙_ M ⟶ 𝟙_ M} (hr : IsCentralUnitEnd r) :
    ∃ s : 𝟙_ (DrinfeldCenter M) ⟶ 𝟙_ (DrinfeldCenter M), (DrinfeldCenter.forget M).map s = r := by
  refine ⟨DrinfeldCenter.homMk (X := 𝟙_ (DrinfeldCenter M)) (Y := 𝟙_ (DrinfeldCenter M)) r
    fun U => ?_, rfl⟩
  have h : (λ_ U).inv ≫ r ▷ U ≫ (λ_ U).hom = (ρ_ U).inv ≫ U ◁ r ≫ (ρ_ U).hom := hr U
  show r ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ r
  rw [← cancel_mono (ρ_ U).hom, ← cancel_epi (λ_ U).inv]
  simpa using h

/-- Two endomorphisms that factor through zero objects agree. -/
theorem comp_eq_comp_of_isZero {D : Type u} [Category.{v} D] {X Y Z Z' : D} (hZ : IsZero Z)
    (hZ' : IsZero Z') (a : X ⟶ Z) (b : Z ⟶ Y) (a' : X ⟶ Z') (b' : Z' ⟶ Y) : a ≫ b = a' ≫ b' := by
  rw [hZ.eq_of_tgt a (a' ≫ hZ'.to_ Z), Category.assoc]
  exact congrArg _ (hZ'.eq_of_src _ _)

variable (k : Type w) [Field k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]

/-- **A multifusion category whose Drinfeld centre is fusion** is not a product of two nonzero
monoidal categories. -/
theorem isIndecomposable_of_isFusion_drinfeldCenter [IsMultifusion k M]
    [IsFusion k (DrinfeldCenter M)] : MonoidalCategory.IsIndecomposable M := by
  have hunit := IsFusion.unit_end (k := k) (C := DrinfeldCenter M)
  have hscalar : ∀ r : 𝟙_ M ⟶ 𝟙_ M, IsCentralUnitEnd r → ∃ c : k, r = c • 𝟙 _ := by
    intro r hr
    obtain ⟨s, rfl⟩ := exists_forget_map_eq hr
    obtain ⟨c, rfl⟩ := hunit.2 s
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact DrinfeldCenter.forget_map_smul k c (𝟙 (𝟙_ (DrinfeldCenter M)))
  have hne : 𝟙 (𝟙_ M) ≠ 0 := fun h => one_ne_zero (α := k) (hunit.1 (by
    rw [map_one, map_zero]
    exact (DrinfeldCenter.forget M).map_injective h))
  obtain ⟨ab, -⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  obtain ⟨z, hz⟩ : ∃ z : M, IsZero z := (Abelian.hasZeroObject (C := M)).zero
  refine ⟨⟨𝟙_ M, fun h => hne (h.eq_of_src _ _)⟩, fun C₁ C₂ _ _ _ _ ⟨E⟩ => ?_⟩
  let F : M ⥤ C₁ × C₂ := E.toEquivalence.functor
  have hFz : IsZero (F.obj z) := isZero_map_of_isEquivalence F hz
  have hz₁ := isZero_fst hFz
  have hz₂ := isZero_snd hFz
  have htens : ∀ Y : M, IsZero (F.obj z ⊗ F.obj Y) := fun Y =>
    IsZero.of_iso (isZero_map_of_isEquivalence F ((tensorRight Y).map_isZero hz))
      (Functor.Monoidal.μIso F z Y)
  have htens' : ∀ Y : M, IsZero (F.obj Y ⊗ F.obj z) := fun Y =>
    IsZero.of_iso (isZero_map_of_isEquivalence F ((tensorLeft Y).map_isZero hz))
      (Functor.Monoidal.μIso F Y z)
  have key₁ : IsZero (𝟙_ C₁) → ∀ X : C₁, IsZero X := fun h X =>
    let i := F.objObjPreimageIso (X, 𝟙_ C₂)
    IsZero.of_iso (isZero_fst (htens (F.objPreimage (X, 𝟙_ C₂))))
      ((λ_ X).symm ≪≫ (h.iso hz₁ ⊗ᵢ ((CategoryTheory.Prod.fst C₁ C₂).mapIso i).symm))
  have key₂ : IsZero (𝟙_ C₂) → ∀ X : C₂, IsZero X := fun h X =>
    let i := F.objObjPreimageIso (𝟙_ C₁, X)
    IsZero.of_iso (isZero_snd (htens (F.objPreimage (𝟙_ C₁, X))))
      ((λ_ X).symm ≪≫ (h.iso hz₂ ⊗ᵢ ((CategoryTheory.Prod.snd C₁ C₂).mapIso i).symm))
  let q : 𝟙_ C₂ ⟶ 𝟙_ C₂ := hz₂.from_ _ ≫ hz₂.to_ _
  let p : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂) := Prod.mkHom (𝟙 _) q
  have hq : ∀ Y : M, unitLeftMul q (F.obj Y).2 = unitRightMul q (F.obj Y).2 := fun Y => by
    have h := comp_eq_comp_of_isZero (isZero_snd (htens Y)) (isZero_snd (htens' Y))
      ((λ_ (F.obj Y).2).inv ≫ hz₂.from_ (𝟙_ C₂) ▷ (F.obj Y).2)
      (hz₂.to_ (𝟙_ C₂) ▷ (F.obj Y).2 ≫ (λ_ (F.obj Y).2).hom)
      ((ρ_ (F.obj Y).2).inv ≫ (F.obj Y).2 ◁ hz₂.from_ (𝟙_ C₂))
      ((F.obj Y).2 ◁ hz₂.to_ (𝟙_ C₂) ≫ (ρ_ (F.obj Y).2).hom)
    simpa [unitLeftMul, unitRightMul, q] using h
  let e : F.obj (𝟙_ M) ≅ 𝟙_ (C₁ × C₂) := (Functor.Monoidal.εIso F).symm
  obtain ⟨t, ht⟩ := F.map_surjective (e.hom ≫ p ≫ e.inv)
  have hp : unitEndMap F t = p := by
    show e.inv ≫ F.map t ≫ e.hom = p
    rw [ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨c, hc⟩ := hscalar t fun Y => F.map_injective (by
    rw [← unitLeftMul_unitEndMap, ← unitRightMul_unitEndMap, hp]
    exact Prod.ext (isCentralUnitEnd_id (F.obj Y).1) (hq Y))
  have hpp : p ≫ p = p := Prod.ext (Category.id_comp _)
    (comp_eq_comp_of_isZero hz₂ hz₂ (q ≫ hz₂.from_ _) (hz₂.to_ _) (hz₂.from_ _) (hz₂.to_ _) |>
      (Category.assoc _ _ _).symm.trans)
  have hcc : IsIdempotentElem c := by
    refine smul_left_injective k hne ?_
    have h : t ≫ t = t := F.map_injective (by
      rw [F.map_comp, ht]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hpp])
    simpa [hc, smul_smul] using h
  have hp' : e.inv ≫ F.map t ≫ e.hom = p := hp
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · refine Or.inl (key₁ (isZero_of_comp_eq_id hz₁ (e.inv ≫ F.map (hz.from_ _)).1
      (F.map (hz.to_ _) ≫ e.hom).1 ?_))
    have h0 : F.map (hz.from_ _) ≫ F.map (hz.to_ _) = F.map t := by
      rw [← F.map_comp, hc, zero_smul]
      exact congrArg F.map ((congrArg (_ ≫ ·) (hz.eq_of_src (hz.to_ (𝟙_ M)) 0)).trans comp_zero)
    have h1 : (e.inv ≫ F.map (hz.from_ _)) ≫ F.map (hz.to_ _) ≫ e.hom = p := by
      rw [Category.assoc, reassoc_of% h0, hp']
    exact congrArg (fun f => f.1) h1
  · refine Or.inr (key₂ (isZero_of_comp_eq_id hz₂ (hz₂.from_ _) (hz₂.to_ _) ?_))
    have h1 : p = 𝟙 _ := by
      rw [← hp', hc, one_smul, F.map_id, Category.id_comp, Iso.inv_hom_id]
    exact congrArg (fun f => f.2) h1

end FurtherNotions

end
