import Canon.Lemmas.FurtherTheory.Gray.CubicalLaws

/-!
# Equality of cubical homomorphisms

A cubical homomorphism on a pair of strict 2-categories is determined by its two whiskerings and
its interchange cells.

## Main results

* `FurtherTheory.Cubical.mapComp_heq`: every comparison cell is a whiskered interchange cell.
* `FurtherTheory.Cubical.ext`: cubical homomorphisms with equal whiskerings and interchange cells
  are equal.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory DefectTQFT
open scoped CategoryTheory.Prod

namespace FurtherTheory.Cubical

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]

/-- Every comparison cell of a cubical homomorphism is the interchange cell of its two middle
factors between the outer ones. -/
theorem mapComp_heq {F : A × B ⥤ᵖ C} (hF : F.IsCubical) {a a' a'' : A} {b b' b'' : B} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    HEq (F.mapComp (f ×ₘ g) (f' ×ₘ g')).hom
      (F.map (f ×ₘ 𝟙 b) ◁ (F.mapComp (𝟙 a' ×ₘ g) (f' ×ₘ 𝟙 b')).hom ▷ F.map (𝟙 a'' ×ₘ g')) := by
  have hl : (f ×ₘ 𝟙 b) ≫ (𝟙 a' ×ₘ g) = f ×ₘ g :=
    Prod.ext (Category.comp_id f) (Category.id_comp g)
  have hr : (f' ×ₘ 𝟙 b') ≫ (𝟙 a'' ×ₘ g') = f' ×ₘ g' :=
    Prod.ext (Category.comp_id f') (Category.id_comp g')
  have k₁ := mapComp_cocycle F (f ×ₘ 𝟙 b) (𝟙 a' ×ₘ g) (f' ×ₘ g')
  have k₂ := mapComp_cocycle F (𝟙 a' ×ₘ g) (f' ×ₘ 𝟙 b') (𝟙 a'' ×ₘ g')
  obtain ⟨e₁, h₁⟩ := hF.2.1 f (𝟙 b) g
  obtain ⟨e₂, h₂⟩ : ∃ e, F.mapComp (f ×ₘ 𝟙 b) ((𝟙 a' ×ₘ g) ≫ (f' ×ₘ g')) = eqToIso e :=
    hF.2.2 f (𝟙 a' ≫ f') (g ≫ g')
  obtain ⟨e₃, h₃⟩ := hF.2.1 f' (𝟙 b') g'
  obtain ⟨e₄, h₄⟩ : ∃ e, F.mapComp ((𝟙 a' ×ₘ g) ≫ (f' ×ₘ 𝟙 b')) (𝟙 a'' ×ₘ g') = eqToIso e :=
    hF.2.1 (𝟙 a' ≫ f') (g ≫ 𝟙 b') g'
  rw [h₁, h₂] at k₁
  rw [h₃, h₄] at k₂
  simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom] at k₁ k₂
  have k₃ := ((comp_eqToHom_heq _ _).symm.trans k₁).trans (eqToHom_comp_heq _ e₂)
  have k₄ := ((eqToHom_comp_heq _ e₄).symm.trans k₂).trans (comp_eqToHom_heq _ _)
  refine ((mapComp_congr F hl rfl).symm.trans k₃).trans ?_
  refine Pasting.whiskerLeft_heq rfl rfl rfl HEq.rfl ?_ ?_
    ((mapComp_congr F rfl hr).symm.trans k₄.symm)
  · exact heq_of_eq (by rw [← e₄, Category.assoc, hr])
  · exact heq_of_eq (by rw [Category.assoc, ← e₃, hr])

/-- Two cubical homomorphisms are equal if they agree on pairs of objects, have equal whiskerings
of 1-cells and 2-cells on either side and equal interchange cells. -/
theorem ext {F G : A × B ⥤ᵖ C} (hF : F.IsCubical) (hG : G.IsCubical)
    (h₀ : ∀ a b, F.obj (a, b) = G.obj (a, b))
    (hl : ∀ {a a' : A} (f : a ⟶ a') (b : B), HEq (F.map (f ×ₘ 𝟙 b)) (G.map (f ×ₘ 𝟙 b)))
    (hr : ∀ (a : A) {b b' : B} (g : b ⟶ b'), HEq (F.map (𝟙 a ×ₘ g)) (G.map (𝟙 a ×ₘ g)))
    (hl₂ : ∀ {a a' : A} {f f' : a ⟶ a'} (η : f ⟶ f') (b : B),
      HEq (F.map₂ (η ×ₘ 𝟙 (𝟙 b) : (f ×ₘ 𝟙 b) ⟶ (f' ×ₘ 𝟙 b)))
        (G.map₂ (η ×ₘ 𝟙 (𝟙 b) : (f ×ₘ 𝟙 b) ⟶ (f' ×ₘ 𝟙 b))))
    (hr₂ : ∀ (a : A) {b b' : B} {g g' : b ⟶ b'} (θ : g ⟶ g'),
      HEq (F.map₂ (𝟙 (𝟙 a) ×ₘ θ : (𝟙 a ×ₘ g) ⟶ (𝟙 a ×ₘ g')))
        (G.map₂ (𝟙 (𝟙 a) ×ₘ θ : (𝟙 a ×ₘ g) ⟶ (𝟙 a ×ₘ g'))))
    (ht : ∀ {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      HEq (F.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom (G.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom) :
    F = G := by
  have hc : ∀ {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      HEq (F.map (f ×ₘ 𝟙 b) ≫ F.map (𝟙 a' ×ₘ g)) (G.map (f ×ₘ 𝟙 b) ≫ G.map (𝟙 a' ×ₘ g)) :=
    fun f g => Pasting.comp_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) (hl f _) (hr _ g)
  have h₁ : ∀ {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
      HEq (F.map (f ×ₘ g)) (G.map (f ×ₘ g)) := fun f g => by
    rw [map_eq hF f g, map_eq hG f g]
    exact hc f g
  refine Pasting.pseudofunctor_ext (fun x => h₀ x.1 x.2) (fun f => h₁ f.1 f.2)
    (fun {x y f g} η => ?_) (fun x => ?_) (fun {x y z} f g => ?_)
  · refine ((map₂_eq hF η.1 η.2).trans ?_).trans (map₂_eq hG η.1 η.2).symm
    exact Pasting.vcomp_heq (h₀ _ _) (h₀ _ _) (hc _ _) (hc _ _) (hc _ _)
      (Pasting.whiskerRight_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) (hl _ _) (hl _ _) (hl₂ η.1 _) (hr _ _))
      (Pasting.whiskerLeft_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) (hl _ _) (hr _ _) (hr _ _) (hr₂ _ η.2))
  · obtain ⟨e, h⟩ := hF.1 x
    obtain ⟨e', h'⟩ := hG.1 x
    rw [h, h']
    exact Pasting.eqToHom_heq (h₀ _ _) (h₀ _ _) e e' (h₁ _ _)
  · refine ((mapComp_heq hF f.1 g.1 f.2 g.2).trans ?_).trans (mapComp_heq hG f.1 g.1 f.2 g.2).symm
    have hd : HEq (F.map (𝟙 y.1 ×ₘ f.2) ≫ F.map (g.1 ×ₘ 𝟙 y.2))
        (G.map (𝟙 y.1 ×ₘ f.2) ≫ G.map (g.1 ×ₘ 𝟙 y.2)) :=
      Pasting.comp_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) (hr _ _) (hl _ _)
    exact Pasting.whiskerLeft_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) (hl _ _)
      (Pasting.comp_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₁ _ _) (hr _ _))
      (Pasting.comp_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) hd (hr _ _))
      (Pasting.whiskerRight_heq (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₁ _ _) hd (ht _ _) (hr _ _))

end FurtherTheory.Cubical
