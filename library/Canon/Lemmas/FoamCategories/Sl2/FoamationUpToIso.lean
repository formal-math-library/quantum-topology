import Canon.Lemmas.Supplements.FoamCategories.SkewHoweEquivalence
import Canon.Lemmas.FurtherNotions.Foamation.FoamationValues

/-!
# The 2-representations of skew Howe type are the foamation up to isomorphism

A 2-functor on `U̇_Q(sl_m)` is of skew Howe type if and only if it is isomorphic to the foamation of
Lauda, Queffelec and Rose: it has the same objects as values, and its functors on 1-morphisms are
isomorphic to those of the foamation in a way that respects identities and composition.

## Main definitions

* `FoamCat.Sl2.IconIsomorphic Φ Ψ`: an invertible icon leads from `Φ` to `Ψ`.

## Main results

* `FoamCat.Sl2.hasFoamationValues_iff_iconIsomorphic`: the 2-functors with the values of the
  foamation are those isomorphic to a given one.
* `FoamCat.Sl2.isSkewHowe_iff_hasFoamationValues`: these are those of skew Howe type.
* `FoamCat.Sl2.isSkewHowe_iff_foamation`, `FoamCat.Sl2.isSkewHowe_false_iff_foamation`: the
  2-representations of skew Howe type are the 2-functors isomorphic to the foamation, if the nodes
  are numbered from the back after turning their numbering around.
-/

open CategoryTheory Bicategory Supplements.SkewHowe

namespace FoamCat.Sl2

/-- An invertible icon leads from one 2-functor to another: they have the same values on objects,
and their functors on 1-morphisms are isomorphic by isomorphisms that respect identities and
composition. -/
def IconIsomorphic {B C : Type*} [Bicategory B] [Bicategory C] (Φ Ψ : B ⥤ᵖ C) : Prop :=
  ∃ (h : ∀ a, Φ.obj a = Ψ.obj a)
    (θ : ∀ a b, Φ.mapFunctor a b ⋙ homCongr (h a) (h b) ≅ Ψ.mapFunctor a b),
    (∀ a, (θ a a).hom.app (𝟙 a) ≫ (Ψ.mapId a).hom = (mapIdTo Φ h a).hom) ∧
    ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), (θ a c).hom.app (f ≫ g) ≫ (Ψ.mapComp f g).hom =
      (mapCompTo Φ h f g).hom ≫ (θ a b).hom.app f ▷ _ ≫ _ ◁ (θ b c).hom.app g

variable {m N : ℕ} {front : Bool} {Φ Ψ : Pseudofunctor (UdotSl ℤ m) (Foam m)}

/-- **The 2-functors with the values of the foamation are those isomorphic to a given one.** -/
theorem hasFoamationValues_iff_iconIsomorphic (hΨ : HasFoamationValues front N Ψ) :
    HasFoamationValues front N Φ ↔ IconIsomorphic Φ Ψ := by
  constructor
  · intro hΦ
    obtain ⟨h₁, h₂, h₃⟩ := FurtherTheory.hasFoamationValues_iff.1 hΦ
    obtain ⟨h₁', h₂', h₃'⟩ := FurtherTheory.hasFoamationValues_iff.1 hΨ
    have h : ∀ a : UdotSl ℤ m, Φ.obj a = Ψ.obj a := fun a =>
      (h₁ (weightOf a)).trans (h₁' (weightOf a)).symm
    exact ⟨h, exists_iso_of_images (o := fun lam => Ψ.obj (UdotSl.obj m lam)) h₂ h₂' h
      (fun _ => rfl) h₃ h₃'⟩
  · rintro ⟨h, θ, hid, hcomp⟩
    obtain ⟨κ, hκ₁, hκ₂, hκ₃⟩ := hΨ.images
    obtain ⟨⟨⟨⟨obj, map⟩, map₂⟩, h₁, h₂⟩, mapId, mapComp, h₃, h₄, h₅, h₆, h₇⟩ := Φ
    obtain rfl : obj = Ψ.obj := funext h
    let σ {a b : UdotSl ℤ m} (f : a ⟶ b) : map f ≅ Ψ.map f := (θ a b).app f
    have key {a b : UdotSl ℤ m} {f g : a ⟶ b} (η : f ⟶ g) :
        map₂ η = (σ f).hom ≫ Ψ.map₂ η ≫ (σ g).inv :=
      (Iso.eq_comp_inv (σ g)).2 ((θ a b).hom.naturality η) |>.trans (Category.assoc _ _ _)
    have kid (a : UdotSl ℤ m) : (σ (𝟙 a)).hom ≫ (Ψ.mapId a).hom = (mapId a).hom := hid a
    have kcomp {a b c : UdotSl ℤ m} (f : a ⟶ b) (g : b ⟶ c) :
        (σ (f ≫ g)).hom ≫ (Ψ.mapComp f g).hom =
          (mapComp f g).hom ≫ (σ f).hom ▷ map g ≫ Ψ.map f ◁ (σ g).hom := hcomp f g
    refine ⟨hΨ.obj_eq, fun {a b f g} η ζ => ?_, fun w lam mu hw t =>
      σ (UdotSl.word w lam mu hw t) ≪≫ κ w lam mu hw t, fun lam => ?_,
      fun w v lam mu nu hw hv s t => ?_, fun g mu hd hc s t hst => ?_⟩
    · change map₂ (η + ζ) = map₂ η + map₂ ζ
      rw [key, key, key, hΨ.map₂_add, Preadditive.add_comp, Preadditive.comp_add]
    · refine Eq.trans ?_ (hκ₁ lam)
      change ((κ [] lam lam rfl 0).inv ≫ (σ _).inv) ≫ map₂ _ ≫ (mapId (UdotSl.obj m lam)).hom = _
      rw [key, ← kid]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · refine Eq.trans ?_ (hκ₂ w v lam mu nu hw hv s t)
      change ((κ (v ++ w) lam nu _ (s + t)).inv ≫ (σ _).inv) ≫ map₂ _ ≫
        (mapComp (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)).hom ≫
          ((σ _).hom ≫ (κ w lam mu hw s).hom) ▷ map _ ≫
            _ ◁ ((σ _).hom ≫ (κ v mu nu hv t).hom) = _
      rw [key, comp_whiskerRight, whiskerLeft_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← whisker_exchange_assoc, ← reassoc_of% kcomp, Iso.inv_hom_id_assoc]
    · refine Eq.trans ?_ (hκ₃ g mu hd hc s t hst)
      change ((κ _ _ mu hd s).inv ≫ (σ _).inv) ≫ map₂ _ ≫ (σ _).hom ≫ (κ _ _ mu hc t).hom = _
      rw [key]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **A 2-functor is of skew Howe type if and only if it has the values of the foamation.** -/
theorem isSkewHowe_iff_hasFoamationValues :
    IsSkewHowe front N Φ ↔ HasFoamationValues front N Φ :=
  ⟨fun h => h.toHasFoamationValues, FurtherNotions.Foamation.isSkewHowe⟩

/-- **The 2-representations of skew Howe type are the 2-functors isomorphic to the foamation.** -/
theorem isSkewHowe_iff_foamation : IsSkewHowe true N Φ ↔ IconIsomorphic Φ (foamation N).1 :=
  isSkewHowe_iff_hasFoamationValues.trans
    (hasFoamationValues_iff_iconIsomorphic (FurtherNotions.Foamation.hasFoamationValues N))

/-- With the nodes numbered from the back, the 2-representations of skew Howe type are the
2-functors isomorphic to the foamation after turning the numbering around. -/
theorem isSkewHowe_false_iff_foamation : IsSkewHowe false N Φ ↔
    IconIsomorphic Φ ((FurtherTheory.NodeReversal.onUdot m).toPseudofunctor.comp (foamation N).1) :=
  isSkewHowe_iff_hasFoamationValues.trans (hasFoamationValues_iff_iconIsomorphic
    (FurtherTheory.NodeReversal.isSkewHowe (isSkewHowe_foamation N)).toHasFoamationValues)

end FoamCat.Sl2
