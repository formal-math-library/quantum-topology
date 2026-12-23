import Canon.Lemmas.Bicategory.OverCubes
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverTensorFamily
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.BraidingIso
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image

/-!
# Images of isomorphic half-braidings

Half-braidings that are isomorphic, compatibly with their naturality squares and monoidality cells,
have the same images. The squares of the images are composed with the isomorphisms.

## Main results

* `FurtherProofs.EmergentFermions.squaresNatural_isoSquares`,
  `FurtherProofs.EmergentFermions.squaresMonoidal_isoSquares`
* `FurtherProofs.EmergentFermions.cellsOver_of_iso`: cells over 1-morphisms.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u} [Bicategory.{w, v} D]

/-- An isomorphism lies over an identity. -/
theorem OverCell.of_whiskerLeftIso {F : A ⥤ᵖ D} {z w : D} {X Y : A} {e : z ⟶ F.obj X}
    {e' : w ⟶ F.obj Y} {u : z ⟶ w} {p p' : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) (r : p ≅ p') :
    F.OverCell n (n ≪≫ whiskerLeftIso e (F.map₂Iso r)) (𝟙 u) r.hom := by
  simp [OverCell, LegsComm]

end CategoryTheory.Pseudofunctor

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'}

section Squares

variable {a b : B} {z y : D} {e : z ⟶ H.obj a} {e' : y ⟶ H.obj b} {h h₁ : BraidFamily S a}
  {k k₁ : BraidFamily S b} {g : BraidFamily S' z} {l : BraidFamily S' y} (ρ : ∀ x, h₁ x ≅ h x)
  (σ : ∀ x, k₁ x ≅ k x) (sq : BraidSquares H e h g) (sk : BraidSquares H e' k l)

/-- The squares of an isomorphic family. -/
def isoSquares : BraidSquares H e h₁ g := fun _ x i =>
  sq i ≪≫ whiskerLeftIso _ (H.toPseudofunctor.map₂Iso (ρ x).symm)

/-- The isomorphism lies over an identity. -/
theorem overCell_isoSquares {w : D} {x : B} (i : w ⟶ H.obj x) :
    H.toPseudofunctor.OverCell (isoSquares ρ sq i) (sq i) (𝟙 _) (ρ x).hom :=
  Pseudofunctor.OverCell.inv (t := Iso.refl _) (s := (ρ x).symm)
    (Pseudofunctor.OverCell.of_whiskerLeftIso (sq i) (ρ x).symm)

/-- Isomorphic families have isomorphic composites. -/
def tensorFamilyIso (x : B) : tensorFamily h₁ k₁ x ≅ tensorFamily h k x :=
  whiskerLeftIso _ (whiskerRightIso (S.tensorHomIso (Iso.refl _) (σ x)) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (S.tensorHomIso (ρ x) (Iso.refl _)) _)))

/-- The isomorphism of the composites lies over an identity. -/
theorem overCell_tensorFamilyIso {w : D} {x : B} (i : w ⟶ H.obj x) :
    H.toPseudofunctor.OverCell (tensorBraidSquares (isoSquares ρ sq) (isoSquares σ sk) i)
      (tensorBraidSquares sq sk i) (𝟙 _) (tensorFamilyIso ρ σ x).hom := by
  have h₁ := overCell_leftMap₂ (overCell_isoSquares σ sk i) e
  have h₂ := overCell_rightMap₂ (overCell_isoSquares ρ sq i) e'
  have h := (h₁.whiskerRight _).comp (((h₂.whiskerRight (H.ωSquareAt i e e')).whiskerLeft
    (ωInvSquareAt e i e')).whiskerLeft (H.tensorSquare (H.toPseudofunctor.idOver e) (sk i)))
  refine (h.whiskerLeft (H.ωSquareAt e e' i)).of_eq ?_ rfl
  have hl : leftMap₂ (S := S') z (𝟙 (l w)) = 𝟙 _ := S'.tensor.map₂_id _
  have hr : rightMap₂ (S := S') (𝟙 (g w)) y = 𝟙 _ := S'.tensor.map₂_id _
  simp [tensorFamily, hl, hr]

variable {ρ σ sq sk}

/-- Cells over a 1-morphism of isomorphic families. -/
theorem cellsOver_of_iso {p : a ⟶ b} {f : z ⟶ y} {n : f ≫ e' ≅ e ≫ H.map p}
    {γ : CellOver S h k p} {δ : CellOver S' g l f} {γ₁ : CellOver S h₁ k₁ p}
    {sq₁ : BraidSquares H e h₁ g} {sk₁ : BraidSquares H e' k₁ l}
    (hρ : ∀ ⦃w : D⦄ ⦃x : B⦄ (i : w ⟶ H.obj x),
      H.toPseudofunctor.OverCell (sq₁ i) (sq i) (𝟙 _) (ρ x).hom)
    (hσ : ∀ ⦃w : D⦄ ⦃x : B⦄ (i : w ⟶ H.obj x),
      H.toPseudofunctor.OverCell (sk₁ i) (sk i) (𝟙 _) (σ x).hom)
    (hγ : CellsOver sq sk n γ δ) (hc : ∀ x, S.tensorHom p (𝟙 x) ◁ (σ x).hom ≫ (γ x).hom =
      (γ₁ x).hom ≫ (ρ x).hom ▷ S.tensorHom (𝟙 x) p) : CellsOver sq₁ sk₁ n γ₁ δ := fun _ x i hi => by
  have h := ((hσ i).whiskerLeft (H.tensorSquare n (H.toPseudofunctor.idOver i))).comp
    ((hγ i hi).comp (Pseudofunctor.OverCell.whiskerRight
      (Pseudofunctor.OverCell.inv (t := Iso.refl _) (hρ i)) _))
  refine h.of_eq (by simp) (congrArg H.map₂ ?_)
  rw [reassoc_of% hc x, hom_inv_whiskerRight, Category.comp_id]

end Squares

variable {a : B} {z : D} {e : z ⟶ H.obj a} {X X' : BraidingCells S a} {Z : BraidingCells S' z}
  {ρ : ∀ y, X'.app y ≅ X.app y} {sq : BraidSquares H e X.app Z.app}

/-- The squares of an isomorphic half-braiding are natural. -/
theorem squaresNatural_isoSquares (hsq : SquaresNatural sq X.squares Z.squares)
    (hn : ∀ ⦃x y : B⦄ (f : x ⟶ y), SquareComm (X'.squares f) (X.squares f) (ρ x).hom (ρ y).hom) :
    SquaresNatural (isoSquares ρ sq) X'.squares Z.squares := fun _ _ x x' i i' hi u g n => by
  have h := ((overCell_isoSquares ρ sq i').whiskerLeft
    (H.tensorSquare (H.toPseudofunctor.idOver e) n)).comp ((hsq i i' hi n).comp
      (Pseudofunctor.OverCell.whiskerRight (Pseudofunctor.OverCell.inv (t := Iso.refl _)
        (overCell_isoSquares ρ sq i)) (H.tensorSquare n (H.toPseudofunctor.idOver e))))
  have h' : _ = _ := hn g
  refine h.of_eq (by simp) (congrArg H.map₂ ?_)
  rw [← Category.assoc, h', Category.assoc, hom_inv_whiskerRight, Category.comp_id]

/-- The squares of an isomorphic half-braiding are monoidal. -/
theorem squaresMonoidal_isoSquares (hsq : SquaresMonoidal sq X.monoidality Z.monoidality)
    (hm : ∀ x y, BraidsPaste (X'.monoidality x y) (X.monoidality x y) (ρ x) (ρ y)
      (ρ (S.tensorObj x y))) :
    SquaresMonoidal (isoSquares ρ sq) X'.monoidality Z.monoidality := fun _ _ x y i j hi hj => by
  have over {t : D} {y : B} (i : t ⟶ H.obj y) :=
    Pseudofunctor.OverCell.inv (t := Iso.refl _) (overCell_isoSquares ρ sq i)
  have h := (((overCell_isoSquares ρ sq (H.tensorEnd i j)).whiskerRight
      (H.ωSquareAt i j e)).whiskerLeft (H.ωSquareAt e i j)).comp ((hsq i j hi hj).comp
        ((((overCell_tensorHomIso_inv (t := Iso.refl _) (t' := Iso.refl _) (s := Iso.refl _)
            (s' := ρ y) (.refl (H.toPseudofunctor.idOver i)) (over j)).whiskerLeft
              (H.ωSquareAt i e j)).whiskerLeft
                (H.tensorSquare (sq i) (H.toPseudofunctor.idOver j))).comp
          ((overCell_tensorHomIso_inv (t := Iso.refl _) (t' := Iso.refl _) (s := ρ x)
            (s' := Iso.refl _) (over i) (.refl (H.toPseudofunctor.idOver j))).whiskerRight _)))
  have h' : _ = _ := hm x y
  refine h.of_eq (by simp [TensorAssociator.tensorHomIso_refl]) (congrArg H.map₂ ?_)
  rw [← Category.assoc, h']
  simp

end FurtherProofs.EmergentFermions
