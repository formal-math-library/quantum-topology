/-
Retracts of the images of a pseudofunctor.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SeparatingPoint
import Mathlib.CategoryTheory.Retract

/-!
# Retracts of images

Let `F` be a pseudofunctor. Retracts of the images of 1-morphisms compose, and a 2-morphism between
two of them extends to the images around them, compatibly with all operations.

## Main definitions

* `FurtherProofs.EmergentFermions.idRetract`, `FurtherProofs.EmergentFermions.compRetract`:
  identities and composites.
* `FurtherProofs.EmergentFermions.stretch`: the extension of a 2-morphism.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

section Category

variable {C : Type u₁} [Category.{v₁} C] {X Y X' Y' X'' Y'' : C}

/-- A morphism between retracts as a morphism between the objects around them. -/
def stretch (p : Retract X Y) (p' : Retract X' Y') (φ : X ⟶ X') : Y ⟶ Y' :=
  p.r ≫ φ ≫ p'.i

variable (p : Retract X Y) (p' : Retract X' Y') (p'' : Retract X'' Y'')

@[reassoc (attr := simp)]
theorem stretch_comp (φ : X ⟶ X') (ψ : X' ⟶ X'') :
    stretch p p' φ ≫ stretch p' p'' ψ = stretch p p'' (φ ≫ ψ) := by
  simp [stretch]

end Category

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M] (F : A ⥤ᵖ M)
  {a b c d : A}

/-- The identity as a retract of the image of the identity. -/
@[simps!]
def idRetract (a : A) : Retract (𝟙 (F.obj a)) (F.map (𝟙 a)) :=
  .ofIso (F.mapId a).symm

variable {F}

/-- The composite of retracts of images as a retract of the image of the composite. -/
@[simps]
def compRetract {f : a ⟶ b} {g : b ⟶ c} {x : F.obj a ⟶ F.obj b} {y : F.obj b ⟶ F.obj c}
    (p : Retract x (F.map f)) (q : Retract y (F.map g)) : Retract (x ≫ y) (F.map (f ≫ g)) where
  i := p.i ▷ y ≫ F.map f ◁ q.i ≫ (F.mapComp f g).inv
  r := (F.mapComp f g).hom ≫ F.map f ◁ q.r ≫ p.r ▷ y
  retract := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, q.retract, Bicategory.whiskerLeft_id, Category.id_comp,
      ← comp_whiskerRight, p.retract, id_whiskerRight]

variable {f f' : a ⟶ b} {g g' : b ⟶ c} {h : c ⟶ d} {x x' : F.obj a ⟶ F.obj b}
  {y y' : F.obj b ⟶ F.obj c} {z : F.obj c ⟶ F.obj d} (p : Retract x (F.map f))
  (p' : Retract x' (F.map f')) (q : Retract y (F.map g)) (q' : Retract y' (F.map g'))
  (s : Retract z (F.map h))

theorem stretch_whiskerLeft (ψ : y ⟶ y') :
    stretch (compRetract p q) (compRetract p q') (x ◁ ψ) =
      imageRight F (stretch p p (𝟙 x)) g ≫ imageLeft F f (stretch q q' ψ) := by
  simp [stretch, imageLeft, imageRight, whisker_exchange_assoc]

theorem stretch_whiskerRight (φ : x ⟶ x') :
    stretch (compRetract p q) (compRetract p' q) (φ ▷ y) =
      imageRight F (stretch p p' φ) g ≫ imageLeft F f' (stretch q q (𝟙 y)) := by
  simp [stretch, imageLeft, imageRight, whisker_exchange_assoc]

theorem associator_hom_comp_i :
    (α_ x y z).hom ≫ (compRetract p (compRetract q s)).i =
      (compRetract (compRetract p q) s).i ≫ F.map₂ (α_ f g h).hom := by
  simp [Pseudofunctor.map₂_associator, whisker_exchange_assoc]

theorem leftUnitor_hom_comp_i :
    (λ_ x).hom ≫ p.i = (compRetract (idRetract F a) p).i ≫ F.map₂ (λ_ f).hom := by
  simp [Pseudofunctor.map₂_left_unitor, whisker_exchange_assoc]

theorem rightUnitor_hom_comp_i :
    (ρ_ x).hom ≫ p.i = (compRetract p (idRetract F b)).i ≫ F.map₂ (ρ_ f).hom := by
  simp [Pseudofunctor.map₂_right_unitor]

end FurtherProofs.EmergentFermions
