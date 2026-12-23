/-
Half-braidings over half-braidings, read through isomorphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverFamily
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.BraidingIso

/-!
# Squares between half-braidings, read through isomorphisms

Squares that put a half-braiding over another one along a monoidal homomorphism can be read through
an isomorphism of the first half-braiding. They stay natural and monoidal.

* `CategoryTheory.Pseudofunctor.OverCell.of_iso`,
  `CategoryTheory.Pseudofunctor.OverCell.of_squareComm`: the same for cells over cells.
* `FurtherProofs.EmergentFermions.BraidingIso.braidSquares`: the squares.
* `FurtherProofs.EmergentFermions.BraidingIso.squaresNatural`,
  `FurtherProofs.EmergentFermions.BraidingIso.squaresMonoidal`: their laws.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.OverCell

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D}
  {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}

/-- A square read through an isomorphism. -/
theorem of_iso {u v : z ⟶ w} {p : X ⟶ Y} (r : u ≅ v) (m : v ≫ e' ≅ e ≫ F.map p) :
    F.OverCell (whiskerRightIso r e' ≪≫ m) m r.hom (𝟙 p) := by
  simp [OverCell, LegsComm]

variable {z' w' : D} {X' Y' : A} {i : z' ⟶ F.obj X'} {i' : w' ⟶ F.obj Y'} {u : z ⟶ z'} {p : X ⟶ X'}
  {a : u ≫ i ≅ e ≫ F.map p} {v : w ⟶ w'} {q : Y ⟶ Y'} {b : v ≫ i' ≅ e' ≫ F.map q} {x y : z ⟶ w}
  {x' y' : z' ⟶ w'} {s : X ⟶ Y} {s' : X' ⟶ Y'} {m : y ≫ e' ≅ e ≫ F.map s}
  {m' : y' ≫ i' ≅ i ≫ F.map s'}

/-- A square that commutes with isomorphisms, read through them. -/
theorem of_squareComm {n : u ≫ y' ≅ y ≫ v} {t : p ≫ s' ⟶ s ≫ q}
    (h : F.OverCell (F.compOver a m') (F.compOver m b) n.hom t) {r : x ≅ y} {r' : x' ≅ y'}
    {n' : u ≫ x' ≅ x ≫ v} (hn : SquareComm n' n r.hom r'.hom) :
    F.OverCell (F.compOver a (whiskerRightIso r' i' ≪≫ m'))
      (F.compOver (whiskerRightIso r e' ≪≫ m) b) n'.hom t := by
  have h₁ := ((of_iso r' m').whiskerLeft a).comp <|
    h.comp ((of_iso r m).inv (s := Iso.refl _).whiskerRight b)
  refine h₁.of_eq ?_ (congrArg F.map₂ (by simp))
  have h₂ : _ = _ := hn
  rw [reassoc_of% h₂, hom_inv_whiskerRight, Category.comp_id]

end CategoryTheory.Pseudofunctor.OverCell

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {S : TensorAssociator B} {MD : MonoidalBicategory D} {U : TensorUnit S}
  {H : MonoidalHomomorphismData U MD.tensorUnit} {P : D} {X : B} {e : P ⟶ H.obj X}
  {hA : BraidFamily S X} {h h' : TwoHalfBraiding MD P}

/-- The squares over a half-braiding, read through an isomorphism. -/
def BraidingIso.braidSquares (ρ : BraidingIso h h') (sq : BraidSquares H e hA h'.app) :
    BraidSquares H e hA h.app := fun z _ i => whiskerRightIso (ρ.app z) _ ≪≫ sq i

variable {sq : BraidSquares H e hA h'.app} (ρ : BraidingIso h h')

/-- Naturality squares lie over one another after an isomorphism. -/
theorem BraidingIso.squaresNatural {nA : FamilySquares S hA}
    (hn : SquaresNatural sq nA h'.squares) : SquaresNatural (ρ.braidSquares sq) nA h.squares :=
  fun _ _ _ _ i i' hi u _ n => (hn i i' hi n).of_squareComm (ρ.natural u)

/-- Isomorphisms at the factors of a monoidality cell lie over identities. -/
theorem overCell_factors {z w : D} {x y : B} {i : z ⟶ H.obj x} {j : w ⟶ H.obj y}
    {hD hD' : BraidFamily MD.toTensorAssociator P} (r : hD z ≅ hD' z) (r' : hD w ≅ hD' w)
    (m : hD' z ≫ H.tensorEnd i e ≅ H.tensorEnd e i ≫ H.map (hA x))
    (m' : hD' w ≫ H.tensorEnd j e ≅ H.tensorEnd e j ≫ H.map (hA y)) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (whiskerRightIso r _ ≪≫ m) (H.toPseudofunctor.idOver j))
        (H.toPseudofunctor.compOver (H.ωSquareAt i e j)
          (H.tensorSquare (H.toPseudofunctor.idOver i) (whiskerRightIso r' _ ≪≫ m'))))
      (H.toPseudofunctor.compOver (H.tensorSquare m (H.toPseudofunctor.idOver j))
        (H.toPseudofunctor.compOver (H.ωSquareAt i e j)
          (H.tensorSquare (H.toPseudofunctor.idOver i) m')))
      ((MD.tensorHomIso r (Iso.refl (𝟙 w))).hom ▷
          (MD.assocApp z P w ≫ MD.tensorHom (𝟙 z) (hD w)) ≫
        MD.tensorHom (hD' z) (𝟙 w) ◁ MD.assocApp z P w ◁ (MD.tensorHomIso (Iso.refl (𝟙 z)) r').hom)
      (𝟙 _) := by
  have h := (((overCell_tensor (Pseudofunctor.OverCell.of_iso r m)
    (.refl (H.toPseudofunctor.idOver j))).whiskerRight _).comp
      (((overCell_tensor (.refl (H.toPseudofunctor.idOver i))
        (Pseudofunctor.OverCell.of_iso r' m')).whiskerLeft (H.ωSquareAt i e j)).whiskerLeft
          (H.tensorSquare m (H.toPseudofunctor.idOver j))))
  have e {b b' c c' : B} (f : b ⟶ b') (g : c ⟶ c') :
      S.tensor.map₂ (𝟙 f ×ₘ 𝟙 g) = 𝟙 (S.tensorHom f g) := S.tensor.map₂_id _
  exact h.of_eq rfl (congrArg H.map₂ (by simp [e]))

/-- Monoidality cells lie over one another after an isomorphism. -/
theorem BraidingIso.squaresMonoidal {RA : ∀ x y, MonoidalityCell S hA x y}
    (hm : SquaresMonoidal sq RA h'.monoidality) :
    SquaresMonoidal (ρ.braidSquares sq) RA h.monoidality := by
  intro z w x y i j hi hj
  have h₁ := (((Pseudofunctor.OverCell.of_iso (ρ.app _) (sq (H.tensorEnd i j))).whiskerRight
    (H.ωSquareAt i j e)).whiskerLeft (H.ωSquareAt e i j)).comp (hm i j hi hj)
  have h₂ := Pseudofunctor.OverCell.inv (s := Iso.refl _)
    (t := whiskerRightIso (MD.tensorHomIso (ρ.app z) (Iso.refl (𝟙 w))) _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (MD.tensorHomIso (Iso.refl (𝟙 z)) (ρ.app w))))
    (overCell_factors (ρ.app z) (ρ.app w) (sq i) (sq j))
  exact (h₁.comp h₂).of_eq ((Iso.comp_inv_eq _).2 (ρ.monoidal z w)) (congrArg H.map₂ (by simp))

end FurtherProofs.EmergentFermions
