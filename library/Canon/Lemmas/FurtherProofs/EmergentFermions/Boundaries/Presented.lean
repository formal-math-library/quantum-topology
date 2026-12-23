/-
2-morphisms between images presented by a point of the unit.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SeparatingPoint

/-!
# Presented 2-morphisms

Let `K` be a central homomorphism, `T` an endomorphism of the unit and `r` a 2-morphism from its
image to that of the identity. A 2-morphism `1 ⊗ f ⟶ T ⊗ g` followed by `r` gives a 2-morphism
between the images of `f` and `g`. If two homomorphisms have such points for one algebra `T`, then
2-morphisms between their images match when they have the same presentation.

* `FurtherProofs.EmergentFermions.Presents`: presented 2-morphisms.
* `FurtherProofs.EmergentFermions.MatchedPoints`: an algebra with a point for each of two
  homomorphisms.
* `FurtherProofs.EmergentFermions.MatchedPoints.Matches`: 2-morphisms with the same presentation.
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

/-- A 2-morphism `φ` between images is presented by `θ : 1 ⊗ f ⟶ T ⊗ g` and a point `r` of the image
of `T` when `1 ⊗ φ` is the image of `θ` followed by the transport of `r`. -/
def Presents (K : CentralHomomorphism Br MC) {T : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
    (r : K.map T ⟶ K.map (𝟙 MZ.tensorUnit.unit)) {a b : Z} {f g : a ⟶ b}
    (θ : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g) (φ : K.map f ⟶ K.map g) : Prop :=
  ∃ ζ, Transported K r (𝟙 (K.map g)) ζ ∧
    Transported K (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) φ (K.map₂ θ ≫ ζ)

/-- An algebra of endomorphisms of the unit, with a point of its image under each of two central
homomorphisms. The points represent all points of the images of endomorphisms of the unit. -/
structure MatchedPoints (K : CentralHomomorphism Br MC) (K' : CentralHomomorphism Br MD) where
  /-- The algebra. -/
  obj : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit
  /-- Its unit. -/
  one : 𝟙 MZ.tensorUnit.unit ⟶ obj
  /-- Its multiplication. -/
  mul : obj ≫ obj ⟶ obj
  /-- The point of its first image. -/
  point : K.map obj ⟶ K.map (𝟙 MZ.tensorUnit.unit)
  /-- The point of its second image. -/
  point' : K'.map obj ⟶ K'.map (𝟙 MZ.tensorUnit.unit)
  bijective (v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) :
    Function.Bijective fun φ : v ⟶ obj => K.map₂ φ ≫ point
  bijective' (v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) :
    Function.Bijective fun φ : v ⟶ obj => K'.map₂ φ ≫ point'
  one_point : K.map₂ one ≫ point = 𝟙 _
  one_point' : K'.map₂ one ≫ point' = 𝟙 _
  mul_point : K.map₂ mul ≫ point = imageRight K.toPseudofunctor point obj ≫
    imageLeft K.toPseudofunctor (𝟙 _) point ≫ K.map₂ (λ_ (𝟙 MZ.tensorUnit.unit)).hom
  mul_point' : K'.map₂ mul ≫ point' = imageRight K'.toPseudofunctor point' obj ≫
    imageLeft K'.toPseudofunctor (𝟙 _) point' ≫ K'.map₂ (λ_ (𝟙 MZ.tensorUnit.unit)).hom

variable {K : CentralHomomorphism Br MC} {K' : CentralHomomorphism Br MD}

/-- 2-morphisms between the images of the same 1-morphisms match when they have the same
presentation. -/
def MatchedPoints.Matches (m : MatchedPoints K K') {a b : Z} {f g : a ⟶ b} (φ : K.map f ⟶ K.map g)
    (φ' : K'.map f ⟶ K'.map g) : Prop :=
  ∃ θ, Presents K m.point θ φ ∧ Presents K' m.point' θ φ'

end FurtherProofs.EmergentFermions

end
