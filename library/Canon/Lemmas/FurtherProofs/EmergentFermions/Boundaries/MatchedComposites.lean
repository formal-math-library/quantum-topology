/-
Composites of matching 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Presented
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.WhiskeredTransports

/-!
# Composites of matching 2-morphisms

The image of a 2-morphism is presented by the unit of the algebra, and the composite of two
presented 2-morphisms by the composite of the presentations followed by the multiplication. So the
two images of a 2-morphism match, and so do composites of matching 2-morphisms.

* `FurtherProofs.EmergentFermions.Presents.image`: images are presented.
* `FurtherProofs.EmergentFermions.Presents.comp`: composites are presented.
* `FurtherProofs.EmergentFermions.MatchedPoints.Matches.map₂`: images match.
* `FurtherProofs.EmergentFermions.MatchedPoints.Matches.comp`: composites match.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MZ : MonoidalBicategory Z} {MC : MonoidalBicategory M}
  {MD : MonoidalBicategory D}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br MC} {K' : CentralHomomorphism Br MD} {b d : Z} {f g h : b ⟶ d}

section Presents

variable {T : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {r : K.map T ⟶ K.map (𝟙 MZ.tensorUnit.unit)}

/-- Images of 2-morphisms are presented by the unit of the algebra. -/
theorem Presents.image {one : 𝟙 MZ.tensorUnit.unit ⟶ T} (hone : K.map₂ one ≫ r = 𝟙 _) (η : f ⟶ g) :
    Presents K r (MZ.tensor.map₂ (one ×ₘ η)) (K.map₂ η) := by
  obtain ⟨ζ, hζ⟩ := exists_transported r (𝟙 (K.map g))
  refine ⟨ζ, hζ, ?_⟩
  have h1 := (Transported.image (K := K) one η).comp hζ
  rwa [hone, Category.comp_id] at h1

/-- The presentation of a composite: the composite of two presentations followed by a
multiplication of `T`. -/
def compPresentation (mul : T ≫ T ⟶ T)
    (θ : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g)
    (θ' : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) g ⟶ MZ.tensorHom T h) :
    MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T h :=
  θ ≫ MZ.tensor.map₂ (f := T ×ₘ g) (g := (T ×ₘ 𝟙 b) ≫ (𝟙 MZ.tensorUnit.unit ×ₘ g))
      ((ρ_ T).inv ×ₘ (λ_ g).inv) ≫
    (MZ.tensor.mapComp (T ×ₘ 𝟙 b) (𝟙 MZ.tensorUnit.unit ×ₘ g)).hom ≫ MZ.tensorHom T (𝟙 b) ◁ θ' ≫
      (MZ.tensor.mapComp (T ×ₘ 𝟙 b) (T ×ₘ h)).inv ≫
        MZ.tensor.map₂ (f := (T ×ₘ 𝟙 b) ≫ (T ×ₘ h)) (g := T ×ₘ h) (mul ×ₘ (λ_ h).hom)

/-- **Composites of presented 2-morphisms** are presented, when the point is multiplicative. -/
theorem Presents.comp {mul : T ≫ T ⟶ T} (hmul : K.map₂ mul ≫ r =
      imageRight K.toPseudofunctor r T ≫ imageLeft K.toPseudofunctor (𝟙 _) r ≫
        K.map₂ (λ_ (𝟙 MZ.tensorUnit.unit)).hom)
    {θ : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g}
    {θ' : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) g ⟶ MZ.tensorHom T h}
    {φ : K.map f ⟶ K.map g} {ψ : K.map g ⟶ K.map h} (h₁ : Presents K r θ φ)
    (h₂ : Presents K r θ' ψ) : Presents K r (compPresentation mul θ θ') (φ ≫ ψ) := by
  obtain ⟨ζ₁, hζ₁, hθ₁⟩ := h₁
  obtain ⟨ζ₂, hζ₂, hθ₂⟩ := h₂
  refine ⟨ζ₂, hζ₂, ?_⟩
  obtain ⟨Y, hY⟩ := exists_transported (K := K) (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) ψ
  obtain ⟨V, hV⟩ := exists_transported (K := K)
    (imageRight K.toPseudofunctor r (𝟙 _) ≫ K.map₂ (λ_ (𝟙 MZ.tensorUnit.unit)).hom)
      (K.map₂ (λ_ h).hom)
  have e₁ := ((Transported.image (K := K) mul (λ_ h).hom).comp hζ₂).unique (ζ' := _ ≫ V) (by
    convert (hζ₂.imageLeft T (𝟙 b)).comp hV using 1
    · rw [hmul, ← Category.assoc, imageRight_comp_imageLeft, Category.assoc]
    · simp [imageLeft])
  have e₂ := ((Transported.image (K := K) (ρ_ T).inv (λ_ g).inv).comp
    ((hθ₂.imageLeft T (𝟙 b)).comp hV)).unique (ζ' := ζ₁ ≫ Y) (by
      convert hζ₁.comp hY using 1
      · rw [imageRight_id, unitors_equal, imageLeft_one]
        simp only [Category.id_comp, Category.comp_id, Category.assoc,
          PrelaxFunctor.map₂_inv_hom_assoc, PrelaxFunctor.map₂_inv_hom]
      · rw [imageLeft_id]
        simp only [Category.id_comp, Category.comp_id, Category.assoc,
          PrelaxFunctor.map₂_inv_hom_assoc, PrelaxFunctor.map₂_inv_hom])
  have e₃ : K.map₂ (compPresentation mul θ θ') ≫ ζ₂ = (K.map₂ θ ≫ ζ₁) ≫ Y := by
    rw [Category.assoc, ← e₂, ← map₂_comp_imageLeft]
    simp only [compPresentation, PrelaxFunctor.map₂_comp, Category.assoc]
    rw [e₁, Category.assoc, Category.assoc, PrelaxFunctor.map₂_inv_hom_assoc]
  rw [e₃]
  simpa using hθ₁.comp hY

end Presents

namespace MatchedPoints

variable {m : MatchedPoints K K'}

/-- The two images of a 2-morphism match. -/
theorem Matches.map₂ (η : f ⟶ g) : m.Matches (K.map₂ η) (K'.map₂ η) :=
  ⟨_, .image m.one_point η, .image m.one_point' η⟩

/-- **Composites of matching 2-morphisms** match. -/
theorem Matches.comp {φ : K.map f ⟶ K.map g} {φ' : K'.map f ⟶ K'.map g} {ψ : K.map g ⟶ K.map h}
    {ψ' : K'.map g ⟶ K'.map h} (h₁ : m.Matches φ φ') (h₂ : m.Matches ψ ψ') :
    m.Matches (φ ≫ ψ) (φ' ≫ ψ') := by
  obtain ⟨θ₁, h₁, h₁'⟩ := h₁
  obtain ⟨θ₂, h₂, h₂'⟩ := h₂
  exact ⟨_, h₁.comp m.mul_point h₂, h₁'.comp m.mul_point' h₂'⟩

end MatchedPoints

end FurtherProofs.EmergentFermions

end
