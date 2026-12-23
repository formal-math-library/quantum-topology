/-
Whiskerings of transports along the tensor comparison.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SeparatingPoint

/-!
# Whiskered transports

The naturality squares of a transformation carry whiskerings of 2-morphisms between images to
whiskerings.  So the transport of whiskered 2-morphisms along the tensor comparison of a central
homomorphism is the whiskering of the transport.

## Main results

* `FarTopology.Fusion.LegsComm.imageLeft`, `FarTopology.Fusion.LegsComm.imageRight`: whiskerings and
  transformations.
* `FarTopology.Fusion.Transported.imageLeft`, `FarTopology.Fusion.Transported.imageRight`:
  whiskerings and transports.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Whisker

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

section Transformation

variable {F G : A ⥤ᵖ B} {t : F ⟶ G} {a b c : A} {f f' : a ⟶ b} {η : F.map f ⟶ F.map f'}
  {ζ : G.map f ⟶ G.map f'} (h : LegsComm (t.naturality f) (t.naturality f') η ζ)
include h

/-- A transformation carries whiskerings on the left to each other. -/
theorem LegsComm.imageLeft (x : c ⟶ a) : LegsComm (t.naturality (x ≫ f)) (t.naturality (x ≫ f'))
    (Fusion.imageLeft F x η) (Fusion.imageLeft G x ζ) := by
  unfold LegsComm at h ⊢
  simp only [Fusion.imageLeft, Pseudofunctor.StrongTrans.naturality_comp_hom, comp_whiskerRight,
    Category.assoc, whiskerLeft_comp]
  rw [inv_hom_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h,
    whiskerLeft_comp_assoc, whiskerLeft_inv_hom_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc]

/-- A transformation carries whiskerings on the right to each other. -/
theorem LegsComm.imageRight (x : b ⟶ c) : LegsComm (t.naturality (f ≫ x)) (t.naturality (f' ≫ x))
    (Fusion.imageRight F η x) (Fusion.imageRight G ζ x) := by
  unfold LegsComm at h ⊢
  simp only [Fusion.imageRight, Pseudofunctor.StrongTrans.naturality_comp_hom, comp_whiskerRight,
    Category.assoc, whiskerLeft_comp]
  rw [inv_hom_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, whiskerLeft_inv_hom_assoc]

end Transformation

variable (F : A ⥤ᵖ B) {a b c : A} {f f' : a ⟶ b}

theorem imageLeft_one (x : c ⟶ a) (f : a ⟶ b) : imageLeft F x (𝟙 (F.map f)) = 𝟙 _ := by
  simp [imageLeft]

theorem imageRight_one (f : a ⟶ b) (x : b ⟶ c) : imageRight F (𝟙 (F.map f)) x = 𝟙 _ := by
  simp [imageRight]

theorem imageLeft_id (p : F.map f ⟶ F.map f') :
    imageLeft F (𝟙 a) p = F.map₂ (λ_ f).hom ≫ p ≫ F.map₂ (λ_ f').inv := by
  rw [← cancel_mono (F.map₂ (λ_ f').hom), Category.assoc, Category.assoc, F.map₂_inv_hom,
    Category.comp_id]
  simp [imageLeft, Pseudofunctor.map₂_left_unitor, whisker_exchange_assoc]

theorem imageRight_id (p : F.map f ⟶ F.map f') :
    imageRight F p (𝟙 b) = F.map₂ (ρ_ f).hom ≫ p ≫ F.map₂ (ρ_ f').inv := by
  rw [← cancel_mono (F.map₂ (ρ_ f').hom), Category.assoc, Category.assoc, F.map₂_inv_hom,
    Category.comp_id]
  simp [imageRight, Pseudofunctor.map₂_right_unitor, ← whisker_exchange_assoc]

/-- Whiskerings on the two sides commute. -/
theorem imageRight_comp_imageLeft {g g' : b ⟶ c} (p : F.map f ⟶ F.map f')
    (q : F.map g ⟶ F.map g') :
    imageRight F p g ≫ imageLeft F f' q = imageLeft F f q ≫ imageRight F p g' := by
  simp [imageLeft, imageRight, whisker_exchange_assoc]

variable {C : Type u₃} [Bicategory.{w₃, v₃} C] (G : B ⥤ᵖ C)

/-- Whiskerings for a composite of pseudofunctors. -/
theorem imageLeft_comp (x : c ⟶ a) (p : G.map (F.map f) ⟶ G.map (F.map f')) :
    imageLeft (F.comp G) x p =
      G.map₂ (F.mapComp x f).hom ≫ imageLeft G (F.map x) p ≫ G.map₂ (F.mapComp x f').inv := by
  simp only [imageLeft, Category.assoc]
  exact Category.assoc _ _ _

theorem imageRight_comp (p : G.map (F.map f) ⟶ G.map (F.map f')) (x : b ⟶ c) :
    imageRight (F.comp G) p x =
      G.map₂ (F.mapComp f x).hom ≫ imageRight G p (F.map x) ≫ G.map₂ (F.mapComp f' x).inv := by
  simp only [imageRight, Category.assoc]
  exact Category.assoc _ _ _

theorem imageLeft_comp_map₂ (x : c ⟶ a) (p : F.map f ⟶ F.map f') :
    imageLeft (F.comp G) x (G.map₂ p) = G.map₂ (imageLeft F x p) := by
  rw [imageLeft_comp]
  simp only [imageLeft, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Category.assoc]
  rfl

theorem imageRight_comp_map₂ (p : F.map f ⟶ F.map f') (x : b ⟶ c) :
    imageRight (F.comp G) (G.map₂ p) x = G.map₂ (imageRight F p x) := by
  rw [imageRight_comp]
  simp only [imageRight, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Category.assoc]
  rfl

end Whisker

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br C} {b d b' d' c c' : Z} {f f' : b ⟶ d} {g g' : b' ⟶ d'}
  {η : K.map f ⟶ K.map f'} {θ : K.map g ⟶ K.map g'}
  {ζ : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g')} (h : Transported K η θ ζ)
include h

/-- **The transport of whiskerings on the left** is the whiskering of the transport. -/
theorem Transported.imageLeft (x : c ⟶ b) (y : c' ⟶ b') :
    Transported K (Fusion.imageLeft K.toPseudofunctor x η) (Fusion.imageLeft K.toPseudofunctor y θ)
      (K.map₂ (MZ.tensor.mapComp (x ×ₘ y) (f ×ₘ g)).hom ≫
        Fusion.imageLeft K.toPseudofunctor (MZ.tensorHom x y) ζ ≫
          K.map₂ (MZ.tensor.mapComp (x ×ₘ y) (f' ×ₘ g')).inv) :=
  (congrArg₂ (LegsComm _ _) (imageLeft_comp_map₂ (K.prod K.toPseudofunctor) C.tensor (f := f ×ₘ g)
    (f' := f' ×ₘ g') (x ×ₘ y) (η ×ₘ θ)) (imageLeft_comp MZ.tensor K.toPseudofunctor (x ×ₘ y) ζ)).mp
      (LegsComm.imageLeft h (x ×ₘ y))

/-- **The transport of whiskerings on the right** is the whiskering of the transport. -/
theorem Transported.imageRight (x : d ⟶ c) (y : d' ⟶ c') :
    Transported K (Fusion.imageRight K.toPseudofunctor η x)
      (Fusion.imageRight K.toPseudofunctor θ y) (K.map₂ (MZ.tensor.mapComp (f ×ₘ g) (x ×ₘ y)).hom ≫
        Fusion.imageRight K.toPseudofunctor ζ (MZ.tensorHom x y) ≫
          K.map₂ (MZ.tensor.mapComp (f' ×ₘ g') (x ×ₘ y)).inv) :=
  (congrArg₂ (LegsComm _ _) (imageRight_comp_map₂ (K.prod K.toPseudofunctor) C.tensor (f := f ×ₘ g)
    (f' := f' ×ₘ g') (η ×ₘ θ) (x ×ₘ y)) (imageRight_comp MZ.tensor K.toPseudofunctor ζ
      (x ×ₘ y))).mp (LegsComm.imageRight h (x ×ₘ y))

end FarTopology.Fusion

end
