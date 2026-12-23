/-
Whiskerings of 2-morphisms with the same presentation.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Presented
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.WhiskeredTransports

/-!
# Whiskerings of presented 2-morphisms

A presentation `1 ⊗ f ⟶ T ⊗ g`, whiskered by `1 ⊗ x` and read as `1 ⊗ (x ≫ f) ⟶ T ⊗ (x ≫ g)`, is a
presentation of the whiskered 2-morphism.  So matching 2-morphisms have matching whiskerings.

* `FurtherProofs.EmergentFermions.MatchedPoints.Matches.whiskerLeft`,
  `FurtherProofs.EmergentFermions.MatchedPoints.Matches.whiskerRight`: the whiskerings.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MZ : MonoidalBicategory Z} {MC : MonoidalBicategory M}
  {MD : MonoidalBicategory D}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br MC} {K' : CentralHomomorphism Br MD} {a b c i j : Z}

/-- The tensor of `T` with a composite, with the identity split off on the left. -/
def tensorSplitLeft (MZ : MonoidalBicategory Z) (T : i ⟶ j) (x : c ⟶ a) (f : a ⟶ b) :
    MZ.tensorHom (𝟙 i) x ≫ MZ.tensorHom T f ≅ MZ.tensorHom T (x ≫ f) :=
  tensorator MZ.tensor (𝟙 i) T x f ≪≫ MZ.tensorHomIso (λ_ T) (Iso.refl (x ≫ f))

/-- The tensor of `T` with a composite, with the identity split off on the right. -/
def tensorSplitRight (MZ : MonoidalBicategory Z) (T : i ⟶ j) (f : a ⟶ b) (x : b ⟶ c) :
    MZ.tensorHom T f ≫ MZ.tensorHom (𝟙 j) x ≅ MZ.tensorHom T (f ≫ x) :=
  tensorator MZ.tensor T (𝟙 j) f x ≪≫ MZ.tensorHomIso (ρ_ T) (Iso.refl (f ≫ x))

section Transport

variable {T T' : i ⟶ j} {f g : a ⟶ b} {η : K.map T ⟶ K.map T'} {θ : K.map f ⟶ K.map g}
  {ζ : K.map (MZ.tensorHom T f) ⟶ K.map (MZ.tensorHom T' g)} (h : Transported K η θ ζ)
include h

theorem transported_imageLeft (x : c ⟶ a) :
    Transported K η (imageLeft K.toPseudofunctor x θ) (K.map₂ (tensorSplitLeft MZ T x f).inv ≫
      imageLeft K.toPseudofunctor (MZ.tensorHom (𝟙 i) x) ζ ≫
        K.map₂ (tensorSplitLeft MZ T' x g).hom) := by
  have h₁ := ((Transported.image (K := K) (λ_ T).inv (𝟙 (x ≫ f))).comp
    (h.imageLeft (𝟙 i) x)).comp (Transported.image (λ_ T').hom (𝟙 (x ≫ g)))
  simp only [imageLeft_id, PrelaxFunctor.map₂_id, Category.id_comp, Category.comp_id,
    PrelaxFunctor.map₂_inv_hom_assoc, PrelaxFunctor.map₂_inv_hom, Category.assoc] at h₁
  convert h₁ using 1
  simp [tensorSplitLeft, tensorator, TensorAssociator.tensorHomIso]

theorem transported_imageRight (x : b ⟶ c) :
    Transported K η (imageRight K.toPseudofunctor θ x) (K.map₂ (tensorSplitRight MZ T f x).inv ≫
      imageRight K.toPseudofunctor ζ (MZ.tensorHom (𝟙 j) x) ≫
        K.map₂ (tensorSplitRight MZ T' g x).hom) := by
  have h₁ := ((Transported.image (K := K) (ρ_ T).inv (𝟙 (f ≫ x))).comp
    (h.imageRight (𝟙 j) x)).comp (Transported.image (ρ_ T').hom (𝟙 (g ≫ x)))
  simp only [imageRight_id, PrelaxFunctor.map₂_id, Category.id_comp, Category.comp_id,
    PrelaxFunctor.map₂_inv_hom_assoc, PrelaxFunctor.map₂_inv_hom, Category.assoc] at h₁
  convert h₁ using 1
  simp [tensorSplitRight, tensorator, TensorAssociator.tensorHomIso]

end Transport

section Presents

variable {f g : a ⟶ b} {T : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
  {r : K.map T ⟶ K.map (𝟙 MZ.tensorUnit.unit)}
  {θ : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g} {φ : K.map f ⟶ K.map g}
  (h : Presents K r θ φ)
include h

/-- The presentation of a whiskering on the left. -/
theorem Presents.whiskerLeft (x : c ⟶ a) :
    Presents K r ((tensorSplitLeft MZ (𝟙 _) x f).inv ≫ MZ.tensorHom (𝟙 _) x ◁ θ ≫
      (tensorSplitLeft MZ T x g).hom) (imageLeft K.toPseudofunctor x φ) := by
  obtain ⟨ζ, hr, hφ⟩ := h
  have h₁ := transported_imageLeft hr x
  rw [imageLeft_one] at h₁
  refine ⟨_, h₁, ?_⟩
  convert transported_imageLeft hφ x using 1
  simp only [← map₂_comp_imageLeft, PrelaxFunctor.map₂_comp, Category.assoc,
    PrelaxFunctor.map₂_hom_inv_assoc]

/-- The presentation of a whiskering on the right. -/
theorem Presents.whiskerRight (x : b ⟶ c) :
    Presents K r ((tensorSplitRight MZ (𝟙 _) f x).inv ≫ θ ▷ MZ.tensorHom (𝟙 _) x ≫
      (tensorSplitRight MZ T g x).hom) (imageRight K.toPseudofunctor φ x) := by
  obtain ⟨ζ, hr, hφ⟩ := h
  have h₁ := transported_imageRight hr x
  rw [imageRight_one] at h₁
  refine ⟨_, h₁, ?_⟩
  convert transported_imageRight hφ x using 1
  simp only [← map₂_comp_imageRight, PrelaxFunctor.map₂_comp, Category.assoc,
    PrelaxFunctor.map₂_hom_inv_assoc]

end Presents

variable {m : MatchedPoints K K'} {f g : a ⟶ b} {φ : K.map f ⟶ K.map g} {φ' : K'.map f ⟶ K'.map g}
  (h : m.Matches φ φ')
include h

/-- **Matching 2-morphisms have matching whiskerings on the left.** -/
theorem MatchedPoints.Matches.whiskerLeft (x : c ⟶ a) :
    m.Matches (imageLeft K.toPseudofunctor x φ) (imageLeft K'.toPseudofunctor x φ') :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.whiskerLeft x, h₂.whiskerLeft x⟩

/-- **Matching 2-morphisms have matching whiskerings on the right.** -/
theorem MatchedPoints.Matches.whiskerRight (x : b ⟶ c) :
    m.Matches (imageRight K.toPseudofunctor φ x) (imageRight K'.toPseudofunctor φ' x) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.whiskerRight x, h₂.whiskerRight x⟩

end FurtherProofs.EmergentFermions

end
