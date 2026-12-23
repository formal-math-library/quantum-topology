import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCoproduct
import Canon.Lemmas.InfinityCat.MarkedDescent.Sections

/-!
# CoCartesian sections over a disjoint union

The coCartesian sections over a disjoint union of two spaces at a parameter are the product of
those over the two.

See more: Lurie, *Higher topos theory*, 3.1.2.

## Main results

* `LanglandsTheory.exists_sectionsAt_restrict`: restriction.
* `LanglandsTheory.isIso_lift_sectionsAt`: restriction to the two pieces is an isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair

namespace LanglandsTheory

variable {X B T K K₀ K₁ : SSet.{u}} {q : X ⟶ B} {g : K ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- Sections restrict along maps of spaces. -/
theorem exists_sectionsAt_restrict (i : K₀ ⟶ K) {g₀ : K₀ ⊗ T ⟶ B} (hg : i ▷ T ≫ g = g₀) :
    ∃ F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g₀ t : SSet.{u}),
      K₀ ◁ F ≫ sectionFamily q g₀ t = i ▷ _ ≫ sectionFamily q g t := by
  refine exists_hom_sectionsAt _ ?_ fun e y => ?_
  · rw [Category.assoc, sectionFamily_comp, whiskerRight_fst_assoc, ← hg, baseAt_whiskerRight]
  · exact isCoCartesianEdge_sectionFamily (i.app _ e) y

/-- **Sections over a disjoint union are pairs of sections.** -/
theorem isIso_lift_sectionsAt {i₀ : K₀ ⟶ K} {i₁ : K₁ ⟶ K}
    (hi : ∀ n, Function.Bijective (Sum.elim (fun x => i₀.app n x) fun x => i₁.app n x))
    {g₀ : K₀ ⊗ T ⟶ B} {g₁ : K₁ ⊗ T ⟶ B} (hg₀ : i₀ ▷ T ≫ g = g₀) (hg₁ : i₁ ▷ T ≫ g = g₁)
    {F₀ : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g₀ t : SSet.{u})}
    {F₁ : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g₁ t : SSet.{u})}
    (hF₀ : K₀ ◁ F₀ ≫ sectionFamily q g₀ t = i₀ ▷ _ ≫ sectionFamily q g t)
    (hF₁ : K₁ ◁ F₁ ≫ sectionFamily q g₁ t = i₁ ▷ _ ≫ sectionFamily q g t) :
    IsIso (lift F₀ F₁) := by
  let K' : ULift.{u} Bool → SSet.{u} := fun b => bif b.down then K₁ else K₀
  let a : ∀ b, K' b ⟶ K := fun b => match b with
    | ⟨false⟩ => i₀
    | ⟨true⟩ => i₁
  have ha : ∀ n, Function.Bijective fun x : Σ b, (K' b).obj n => (a x.1).app n x.2 := fun n => by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨⟨_ | _⟩, x⟩ ⟨⟨_ | _⟩, y⟩ h
      · exact congrArg (Sigma.mk (⟨false⟩ : ULift.{u} Bool))
          (Sum.inl_injective ((hi n).1 (a₁ := .inl x) (a₂ := .inl y) h))
      · exact absurd ((hi n).1 (a₁ := .inl x) (a₂ := .inr y) h) Sum.inl_ne_inr
      · exact absurd ((hi n).1 (a₁ := .inr x) (a₂ := .inl y) h) Sum.inr_ne_inl
      · exact congrArg (Sigma.mk (⟨true⟩ : ULift.{u} Bool))
          (Sum.inr_injective ((hi n).1 (a₁ := .inr x) (a₂ := .inr y) h))
    · obtain ⟨x | x, hx⟩ := (hi n).2 z
      exacts [⟨⟨⟨false⟩, x⟩, hx⟩, ⟨⟨⟨true⟩, x⟩, hx⟩]
  let S₀ : SSet.{u} := sectionsAt q g₀ t
  let S₁ : SSet.{u} := sectionsAt q g₁ t
  obtain ⟨G, hG⟩ := exists_whiskerRight_comp_eq a ha (L := S₀ ⊗ S₁) fun b => match b with
    | ⟨false⟩ => K₀ ◁ fst S₀ S₁ ≫ sectionFamily q g₀ t
    | ⟨true⟩ => K₁ ◁ snd S₀ S₁ ≫ sectionFamily q g₁ t
  have hG₀ : i₀ ▷ (S₀ ⊗ S₁) ≫ G = K₀ ◁ fst S₀ S₁ ≫ sectionFamily q g₀ t := hG ⟨false⟩
  have hG₁ : i₁ ▷ (S₀ ⊗ S₁) ≫ G = K₁ ◁ snd S₀ S₁ ≫ sectionFamily q g₁ t := hG ⟨true⟩
  obtain ⟨h, hh⟩ := exists_hom_sectionsAt (g := g) (t := t) G (by
    refine whiskerRight_comp_jointly_injective a ha fun b => ?_
    obtain ⟨_ | _⟩ := b
    · change i₀ ▷ (S₀ ⊗ S₁) ≫ _ = i₀ ▷ (S₀ ⊗ S₁) ≫ _
      rw [reassoc_of% hG₀, sectionFamily_comp, whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
        ← hg₀, baseAt_whiskerRight]
    · change i₁ ▷ (S₀ ⊗ S₁) ≫ _ = i₁ ▷ (S₀ ⊗ S₁) ≫ _
      rw [reassoc_of% hG₁, sectionFamily_comp, whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
        ← hg₁, baseAt_whiskerRight]) fun e y => by
    obtain ⟨x | x, rfl⟩ := (hi _).2 e
    · exact (congrArg (fun F : K₀ ⊗ (S₀ ⊗ S₁) ⟶ X => F.app _ (x, (S₀ ⊗ S₁).σ 0 y)) hG₀).symm ▸
        isCoCartesianEdge_sectionFamily x y.1
    · exact (congrArg (fun F : K₁ ⊗ (S₀ ⊗ S₁) ⟶ X => F.app _ (x, (S₀ ⊗ S₁).σ 0 y)) hG₁).symm ▸
        isCoCartesianEdge_sectionFamily x y.2
  refine ⟨h, sectionsAt_hom_ext (whiskerRight_comp_jointly_injective a ha fun b => ?_),
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · obtain ⟨_ | _⟩ := b
    · change i₀ ▷ _ ≫ _ = i₀ ▷ _ ≫ _
      rw [MonoidalCategory.whiskerLeft_comp_assoc, hh, ← whisker_exchange_assoc, hG₀,
        ← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst, hF₀, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    · change i₁ ▷ _ ≫ _ = i₁ ▷ _ ≫ _
      rw [MonoidalCategory.whiskerLeft_comp_assoc, hh, ← whisker_exchange_assoc, hG₁,
        ← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd, hF₁, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
  · rw [Category.assoc, lift_fst, Category.id_comp]
    exact sectionsAt_hom_ext ((whiskerLeft_restrict_sectionFamily hF₀ h).trans
      ((congrArg (i₀ ▷ _ ≫ ·) hh).trans hG₀))
  · rw [Category.assoc, lift_snd, Category.id_comp]
    exact sectionsAt_hom_ext ((whiskerLeft_restrict_sectionFamily hF₁ h).trans
      ((congrArg (i₁ ▷ _ ≫ ·) hh).trans hG₁))

end LanglandsTheory
