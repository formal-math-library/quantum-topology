import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.FurtherNotions.GrayMonoidal.StrictTensor

/-!
# Images of equalities under pseudofunctors

A pseudofunctor carries 1-morphisms that are marked by equalities of objects to such 1-morphisms,
and canonical 2-morphisms between them to canonical ones.  It carries squares between equal
1-morphisms to squares.

## Main results

* `CategoryTheory.Bicategory.isCanonical_map₂_image`: images of canonical 2-morphisms are canonical.
* `CategoryTheory.Bicategory.isSquare_mapSquare`: images of squares are squares.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B'] (F : B ⥤ᵖ B')

/-- The image of an equality of objects is the equality of their images. -/
def mapEqToHomIso {a b : B} (h : a = b) :
    F.map (eqToHom h) ≅ eqToHom (congrArg F.obj h) := by
  subst h
  exact F.mapId a

/-- The image of a marked 1-morphism is marked. -/
@[reducible]
def markedImage {a b : B} (f : a ⟶ b) [m : (equalityCompanionSystem B).Marked f] :
    (equalityCompanionSystem B').Marked (F.map f) :=
  ⟨⟨congrArg F.obj m.tight.down⟩, F.map₂Iso m.iso ≪≫ mapEqToHomIso F m.tight.down⟩

attribute [local instance] markedImage

/-- The image of a canonical 2-morphism is canonical. -/
theorem isCanonical_map₂_image {a b : B} {f g : a ⟶ b} [mf : (equalityCompanionSystem B).Marked f]
    [mg : (equalityCompanionSystem B).Marked g] (η : f ⟶ g)
    [hη : (equalityCompanionSystem B).IsCanonical η] :
    (equalityCompanionSystem B').IsCanonical (F.map₂ η) := by
  obtain ⟨h, e⟩ := hη.out
  refine ⟨⟨rfl, ?_⟩⟩
  change F.map₂ η ≫ F.map₂ mg.iso.hom ≫ (mapEqToHomIso F mg.tight.down).hom =
    (F.map₂ mf.iso.hom ≫ (mapEqToHomIso F mf.tight.down).hom) ≫ 𝟙 _
  rw [← PrelaxFunctor.map₂_comp_assoc, e]
  simp

/-- The comparison at an identity is canonical. -/
theorem isCanonical_mapId_image (a : B) :
    (equalityCompanionSystem B').IsCanonical (F.mapId a).hom := by
  refine ⟨⟨rfl, ?_⟩⟩
  change (F.mapId a).hom ≫ 𝟙 _ = (F.map₂ (𝟙 (𝟙 a)) ≫ (F.mapId a).hom) ≫ 𝟙 _
  simp

/-- The comparison at a composite of marked 1-morphisms is canonical. -/
theorem isCanonical_mapComp_image {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    [mf : (equalityCompanionSystem B).Marked f] [mg : (equalityCompanionSystem B).Marked g] :
    (equalityCompanionSystem B').IsCanonical (F.mapComp f g).hom := by
  refine ⟨⟨rfl, ?_⟩⟩
  obtain ⟨⟨rfl⟩, i⟩ := mf
  obtain ⟨⟨rfl⟩, j⟩ := mg
  change f ≅ 𝟙 a at i
  change g ≅ 𝟙 a at j
  change (F.mapComp f g).hom ≫ (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ F.map g ≫
      𝟙 (F.obj a) ◁ (F.map₂ j.hom ≫ (F.mapId a).hom) ≫ (λ_ (𝟙 (F.obj a))).hom =
    (F.map₂ (i.hom ▷ g ≫ 𝟙 a ◁ j.hom ≫ (λ_ (𝟙 a)).hom) ≫ (F.mapId a).hom) ≫ 𝟙 _
  simp [F.map₂_whisker_right, F.map₂_left_unitor]

/-- The image of a square is a square. -/
theorem isSquare_mapSquare {a b c d : B} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    [mx : (equalityCompanionSystem B).Marked x] [mx' : (equalityCompanionSystem B).Marked x']
    {n : p ≫ x' ≅ x ≫ q} (hn : (equalityCompanionSystem B).IsSquare n ⟨⟩) :
    (equalityCompanionSystem B').IsSquare (F.mapSquare n) ⟨⟩ := by
  obtain ⟨⟨rfl⟩, i⟩ := mx
  obtain ⟨⟨rfl⟩, i'⟩ := mx'
  obtain ⟨h, e⟩ := hn
  obtain rfl := eq_of_heq h
  refine ⟨HEq.rfl, ?_⟩
  change x ≅ 𝟙 a at i
  change x' ≅ 𝟙 b at i'
  change n.hom ≫ i.hom ▷ p = p ◁ i'.hom ≫ (ρ_ p).hom ≫ 𝟙 p ≫ (λ_ p).inv at e
  change ((F.mapComp p x').inv ≫ F.map₂ n.hom ≫ (F.mapComp x p).hom) ≫
      (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ F.map p =
    F.map p ◁ (F.map₂ i'.hom ≫ (F.mapId b).hom) ≫ (ρ_ (F.map p)).hom ≫ 𝟙 (F.map p) ≫
      (λ_ (F.map p)).inv
  have h₁ := mapComp_naturality F n.hom i.hom i'.hom _ e
  have h₂ := mapId_naturality F (𝟙 p)
  rw [F.map₂_id] at h₂
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Category.id_comp] at h₁ h₂ ⊢
  rw [h₂, reassoc_of% h₁]

end CategoryTheory.Bicategory
