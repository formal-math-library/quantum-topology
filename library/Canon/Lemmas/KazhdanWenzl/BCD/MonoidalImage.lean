import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.KazhdanWenzl.BCD.Rotation

/-!
# Rotations and monoidal functors

Let `F` be a monoidal functor and `X` an object with an exact pairing with itself. An
endomorphism `f` of `X ⊗ X` gives the endomorphism `TubaWenzl.mapSquare F f` of `F X ⊗ F X`.

* `TubaWenzl.mapSquare_comp`, `TubaWenzl.mapSquare_id`, `TubaWenzl.mapSquare_smul`: this respects
  composition and is linear when `F` is.
* `TubaWenzl.mapSquare_cupcap`, `TubaWenzl.mapSquare_rot`: for the image pairing it carries
  `ε ≫ η` and the rotations to those of `F X`.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {X : C}

/-- The endomorphism of `F X ⊗ F X` of an endomorphism of `X ⊗ X`. -/
def mapSquare (f : X ⊗ X ⟶ X ⊗ X) : F.obj X ⊗ F.obj X ⟶ F.obj X ⊗ F.obj X :=
  μ F X X ≫ F.map f ≫ δ F X X

/-- The square map respects composition. -/
theorem mapSquare_comp (f g : X ⊗ X ⟶ X ⊗ X) :
    mapSquare F (f ≫ g) = mapSquare F f ≫ mapSquare F g := by
  simp [mapSquare]

/-- The square map respects identities. -/
theorem mapSquare_id : mapSquare F (𝟙 (X ⊗ X)) = 𝟙 _ := by
  simp [mapSquare]

/-- The square map of a faithful functor is injective. -/
theorem mapSquare_injective [F.Faithful] :
    Function.Injective (mapSquare F (X := X)) := fun f g h => by
  apply F.map_injective
  rw [← cancel_epi (μ F X X), ← cancel_mono (δ F X X), Category.assoc, Category.assoc]
  exact h

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [F.Additive]

omit [Linear k C] [Linear k D] in
/-- The square map is additive. -/
theorem mapSquare_add (f g : X ⊗ X ⟶ X ⊗ X) :
    mapSquare F (f + g) = mapSquare F f + mapSquare F g := by
  simp [mapSquare]

omit [Linear k C] [Linear k D] in
/-- The square map sends zero to zero. -/
theorem mapSquare_zero : mapSquare F (0 : X ⊗ X ⟶ X ⊗ X) = 0 := by
  simp [mapSquare]

variable [F.Linear k]

omit [F.Additive] in
/-- The square map respects scalars. -/
theorem mapSquare_smul (c : k) (f : X ⊗ X ⟶ X ⊗ X) :
    mapSquare F (c • f) = c • mapSquare F f := by
  simp [mapSquare]

end Linear

variable [ExactPairing X X]

/-- The copy of `ε ≫ η` for the image pairing. -/
theorem mapSquare_cupcap :
    letI := mapExactPairing F X X
    mapSquare F (cupcap X) = cupcap (F.obj X) := by
  change _ = (μ F X X ≫ F.map (ε_ X X) ≫ η F) ≫ ε F ≫ F.map (η_ X X) ≫ δ F X X
  simp [mapSquare, cupcap]

/-- A rotation of the images is the image of the rotation. -/
theorem mapSquare_rot (g f : X ⊗ X ⟶ X ⊗ X) :
    letI := mapExactPairing F X X
    rot (mapSquare F g) (mapSquare F f) = mapSquare F (rot g f) := by
  let := mapExactPairing F X X
  let J : F.obj ((X ⊗ X) ⊗ X) ⟶ (F.obj X ⊗ F.obj X) ⊗ F.obj X :=
    δ F (X ⊗ X) X ≫ δ F X X ▷ F.obj X
  have hu : unbend (mapSquare F f) = F.map (unbend f) ≫ J := by
    change (ρ_ _).inv ≫ F.obj X ◁ (ε F ≫ F.map (η_ X X) ≫ δ F X X) ≫ (α_ _ _ _).inv ≫
      (μ F X X ≫ F.map f ≫ δ F X X) ▷ F.obj X = _
    simp only [J, unbend, Functor.map_comp, map_whiskerLeft, map_whiskerRight,
      map_associator_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc, μ_δ_assoc]
    simp
  have hg : J ≫ (α_ _ _ _).hom ≫ F.obj X ◁ mapSquare F g ≫ (α_ _ _ _).inv =
      F.map ((α_ X X X).hom ≫ X ◁ g ≫ (α_ X X X).inv) ≫ J := by
    simp only [J, mapSquare, Functor.map_comp, map_whiskerLeft, map_associator,
      map_associator_inv, whiskerLeft_comp, Category.assoc, μ_δ_assoc]
    simp
  have hb : ∀ h : X ⟶ (X ⊗ X) ⊗ X, bend (F.map h ≫ J) = mapSquare F (bend h) := fun h => by
    change (F.map h ≫ J) ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      (F.obj X ⊗ F.obj X) ◁ (μ F X X ≫ F.map (ε_ X X) ≫ η F) ≫ (ρ_ _).hom = _
    simp only [J, mapSquare, bend, Functor.map_comp, map_whiskerRight, map_whiskerLeft,
      map_associator, map_rightUnitor, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        μ_δ_assoc]
    simp [-MonoidalCategory.tensor_whiskerLeft]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality, map_rightUnitor, map_whiskerLeft]
    simp [-MonoidalCategory.tensor_whiskerLeft]
  rw [rot, hu, Category.assoc, hg, ← F.map_comp_assoc, hb]
  rfl

end TubaWenzl
