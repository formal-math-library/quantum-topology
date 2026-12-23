import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Quad

/-!
# The squares of a pentagon

The squares of the associators around a pentagon are crossings of its words of lines. We write them
with the four objects in one order.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]

theorem crossPair_target (f g : M) {h k A A' B B' B'' : M} (s : k ⊗ A' ≅ A ⊗ k)
    (t : h ⊗ B' ≅ B ⊗ h) (t' : k ⊗ B'' ≅ B' ⊗ k) :
    crossPair (whiskerRightIso (α_ (f ⊗ g) h k) A' ≪≫
        crossTensor (β_ (f ⊗ g) A) (crossTensor (β_ h A) s))
      (whiskerRightIso (α_ f g (h ⊗ k)) B'' ≪≫
        crossTensor (β_ f B) (crossTensor (β_ g B) (crossTensor t t'))) =
      whiskerRightIso (α_ (f ⊗ g) h k ≪≫ α_ f g (h ⊗ k)) (A' ⊗ B'') ≪≫
        crossPair (crossTensor (β_ f A) (crossTensor (β_ g A) (crossTensor (β_ h A) s)))
          (crossTensor (β_ f B) (crossTensor (β_ g B) (crossTensor t t'))) := by
  refine crossPair_conj _ _ _ ?_
  rw [braiding_tensor_left]
  exact Slides.associator _ _ _

theorem crossPair_source (f g : M) {h k A A' B B' C C' : M} (r : h ⊗ A' ≅ A ⊗ h)
    (r' : k ⊗ A' ≅ A' ⊗ k) (s : k ⊗ B' ≅ B ⊗ k) (t : k ⊗ C' ≅ C ⊗ k) :
    crossPair (crossTensor (whiskerRightIso (α_ f g h) A' ≪≫
        crossTensor (β_ f A) (crossTensor (β_ g A) r)) r')
      (crossPair (whiskerRightIso (α_ f (g ⊗ h) k) B' ≪≫
          crossTensor (β_ f B) (crossTensor (β_ (g ⊗ h) B) s))
        (crossTensor (β_ f C) (whiskerRightIso (α_ g h k) C' ≪≫
          crossTensor (β_ g C) (crossTensor (β_ h C) t)))) =
      whiskerRightIso (α_ (f ⊗ g) h k ≪≫ α_ f g (h ⊗ k)) (A' ⊗ (B' ⊗ C')) ≪≫
        crossPair (crossTensor (β_ f A) (crossTensor (β_ g A) (crossTensor r r')))
          (crossPair (crossTensor (β_ f B) (crossTensor (β_ g B) (crossTensor (β_ h B) s)))
            (crossTensor (β_ f C) (crossTensor (β_ g C) (crossTensor (β_ h C) t)))) := by
  have h₃ : crossTensor (β_ f C) (whiskerRightIso (α_ g h k) C' ≪≫
      crossTensor (β_ g C) (crossTensor (β_ h C) t)) =
      whiskerRightIso (whiskerLeftIso f (α_ g h k)) C' ≪≫
        crossTensor (β_ f C) (crossTensor (β_ g C) (crossTensor (β_ h C) t)) := by
    have e := crossTensor_whiskerRight (Iso.refl f) (β_ f C) (α_ g h k)
      (crossTensor (β_ g C) (crossTensor (β_ h C) t))
    rwa [show Iso.refl f ⊗ᵢ α_ g h k = whiskerLeftIso f (α_ g h k) by ext; simp,
      whiskerRightIso_refl, Iso.refl_trans] at e
  have h₁ : crossTensor (whiskerRightIso (α_ f g h) A' ≪≫
      crossTensor (β_ f A) (crossTensor (β_ g A) r)) r' =
      whiskerRightIso (whiskerRightIso (α_ f g h) k) A' ≪≫
        crossTensor (crossTensor (β_ f A) (crossTensor (β_ g A) r)) r' := by
    have e := crossTensor_whiskerRight (α_ f g h) (crossTensor (β_ f A) (crossTensor (β_ g A) r))
      (Iso.refl k) r'
    rwa [show α_ f g h ⊗ᵢ Iso.refl k = whiskerRightIso (α_ f g h) k by ext; simp,
      whiskerRightIso_refl, Iso.refl_trans] at e
  have h₂ : Slides (f ◁ (α_ g h k).hom) (f ◁ (α_ g h k).hom)
      (crossTensor (β_ f B) (crossTensor (β_ (g ⊗ h) B) s))
      (crossTensor (β_ f B) (crossTensor (β_ g B) (crossTensor (β_ h B) s))) := by
    rw [braiding_tensor_left]
    exact (Slides.associator _ _ _).whiskerLeft _
  rw [h₁, h₃, crossPair_conj (α_ f (g ⊗ h) k) (whiskerLeftIso f (α_ g h k)) _ h₂,
    crossPair_conj (whiskerRightIso (α_ f g h) k) (α_ f (g ⊗ h) k ≪≫ whiskerLeftIso f (α_ g h k)) _
      ((Slides.associator (β_ f A) (crossTensor (β_ g A) r) r').comp
        ((Slides.associator (β_ g A) r r').whiskerLeft (β_ f A)))]
  congr 2
  ext
  simp

end FurtherProofs.EmergentFermions
