/-
The two ways of merging three equivariance cells, and squares that lift them.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.TensorSquares

/-!
# The two ways of merging three cells

The coherence of an equivariance datum compares two composites of invertible 2-cells: one merges
the inner pair first and uses the image of a cell, the other uses an associativity cell and a
naturality cell.  Squares over all the 1-morphisms involved that lift the cells lift both
composites.

* `HigherFusion.Reduction.wayFirst`, `HigherFusion.Reduction.waySecond`: the composites.
* `HigherFusion.Reduction.wayFirst_squareComm`, `HigherFusion.Reduction.waySecond_squareComm`:
  lifted cells lift the composites.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B]

section First

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (P : B ⥤ᵖ C)

/-- Merging the inner pair first: the image of its cell, then the outer cell. -/
def wayFirst {W : C} {X X₁ X₂ X₃ : B} {Y : C} {a : X ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃}
    {e : X ⟶ X₃} (μ₁ : (a ≫ b) ≫ c ≅ e) {e₀ : W ⟶ P.obj X} {r : P.obj X₃ ⟶ Y} {en : W ⟶ Y}
    (μ₂ : (e₀ ≫ P.map e) ≫ r ≅ en) :
    (e₀ ≫ (P.map a ≫ P.map b) ≫ P.map c) ≫ r ≅ en :=
  whiskerRightIso (whiskerLeftIso e₀ (whiskerRightIso (P.mapComp a b).symm (P.map c) ≪≫
    ((P.mapComp (a ≫ b) c).symm ≪≫ P.map₂Iso μ₁))) r ≪≫ μ₂

/-- Squares that lift the two cells lift the composite. -/
theorem wayFirst_squareComm {W W' : C} {X X₁ X₂ X₃ X' X₁' X₂' X₃' : B} {Y Y' : C}
    {a : X ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {e : X ⟶ X₃} {a' : X' ⟶ X₁'} {b' : X₁' ⟶ X₂'}
    {c' : X₂' ⟶ X₃'} {e' : X' ⟶ X₃'} {μ₁ : (a ≫ b) ≫ c ≅ e} {μ₁' : (a' ≫ b') ≫ c' ≅ e'}
    {e₀ : W ⟶ P.obj X} {r : P.obj X₃ ⟶ Y} {en : W ⟶ Y} {e₀' : W' ⟶ P.obj X'}
    {r' : P.obj X₃' ⟶ Y'} {en' : W' ⟶ Y'} {μ₂ : (e₀ ≫ P.map e) ≫ r ≅ en}
    {μ₂' : (e₀' ≫ P.map e') ≫ r' ≅ en'} {u : X ⟶ X'} {u₁ : X₁ ⟶ X₁'} {u₂ : X₂ ⟶ X₂'}
    {u₃ : X₃ ⟶ X₃'} {w : W ⟶ W'} {y : Y ⟶ Y'} {na : u ≫ a' ≅ a ≫ u₁}
    {nb : u₁ ≫ b' ≅ b ≫ u₂} {nc : u₂ ≫ c' ≅ c ≫ u₃} {ne : u ≫ e' ≅ e ≫ u₃}
    {n₀ : w ≫ e₀' ≅ e₀ ≫ P.map u} {nr : P.map u₃ ≫ r' ≅ r ≫ y} {nn : w ≫ en' ≅ en ≫ y}
    (h₁ : SquareComm (pasteNat (pasteNat na nb) nc) ne μ₁.hom μ₁'.hom)
    (h₂ : SquareComm (pasteNat (pasteNat n₀ (P.mapSquare ne)) nr) nn μ₂.hom μ₂'.hom) :
    SquareComm
      (pasteNat (pasteNat n₀ (pasteNat (pasteNat (P.mapSquare na) (P.mapSquare nb))
        (P.mapSquare nc))) nr) nn
      (wayFirst P μ₁ μ₂).hom (wayFirst P μ₁' μ₂').hom :=
  (SquareComm.whiskerRight
    (SquareComm.whiskerLeft n₀
      ((SquareComm.whiskerRight
        (SquareComm.inv _ _ (SquareComm.mapComp_hom P na nb)) _).comp
        ((SquareComm.inv _ _ (SquareComm.mapComp_hom P (pasteNat na nb) nc)).comp
          (SquareComm.map P h₁)))) nr).comp h₂

end First

/-- Merging through an associativity cell `α` and a naturality cell `N`. -/
def waySecond {W P₀ P₁ P₂ P₃ Q Q' Y : B} {e₀ : W ⟶ P₀} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂}
    {c : P₂ ⟶ P₃} {r : P₃ ⟶ Y} {q' : P₂ ⟶ Q'} {s : Q' ⟶ Y} (α : c ≫ r ≅ q' ≫ s)
    {q : P₁ ⟶ Q} {E : Q ⟶ Q'} (N : b ≫ q' ≅ q ≫ E) {ev : W ⟶ Q} (μ₁ : (e₀ ≫ a) ≫ q ≅ ev)
    {en : W ⟶ Y} (μ₂ : (ev ≫ E) ≫ s ≅ en) :
    (e₀ ≫ (a ≫ b) ≫ c) ≫ r ≅ en :=
  α_ e₀ ((a ≫ b) ≫ c) r ≪≫ whiskerLeftIso e₀ (α_ (a ≫ b) c r ≪≫ α_ a b (c ≫ r)) ≪≫
    (α_ e₀ a _).symm ≪≫
    whiskerLeftIso (e₀ ≫ a)
      (whiskerLeftIso b α ≪≫ (α_ b q' s).symm ≪≫ whiskerRightIso N s ≪≫ α_ q E s) ≪≫
    (α_ (e₀ ≫ a) q (E ≫ s)).symm ≪≫ whiskerRightIso μ₁ (E ≫ s) ≪≫ (α_ ev E s).symm ≪≫ μ₂

/-- Squares that lift the four cells lift the composite. -/
theorem waySecond_squareComm {W P₀ P₁ P₂ P₃ Q Q₁ Y W' P₀' P₁' P₂' P₃' Q' Q₁' Y' : B}
    {e₀ : W ⟶ P₀} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂} {c : P₂ ⟶ P₃} {r : P₃ ⟶ Y} {q₁ : P₂ ⟶ Q₁}
    {s : Q₁ ⟶ Y} {α : c ≫ r ≅ q₁ ≫ s} {q : P₁ ⟶ Q} {E : Q ⟶ Q₁} {N : b ≫ q₁ ≅ q ≫ E}
    {ev : W ⟶ Q} {μ₁ : (e₀ ≫ a) ≫ q ≅ ev} {en : W ⟶ Y} {μ₂ : (ev ≫ E) ≫ s ≅ en}
    {e₀' : W' ⟶ P₀'} {a' : P₀' ⟶ P₁'} {b' : P₁' ⟶ P₂'} {c' : P₂' ⟶ P₃'} {r' : P₃' ⟶ Y'}
    {q₁' : P₂' ⟶ Q₁'} {s' : Q₁' ⟶ Y'} {α' : c' ≫ r' ≅ q₁' ≫ s'} {q' : P₁' ⟶ Q'}
    {E' : Q' ⟶ Q₁'} {N' : b' ≫ q₁' ≅ q' ≫ E'} {ev' : W' ⟶ Q'}
    {μ₁' : (e₀' ≫ a') ≫ q' ≅ ev'} {en' : W' ⟶ Y'} {μ₂' : (ev' ≫ E') ≫ s' ≅ en'}
    {w : W ⟶ W'} {p₀ : P₀ ⟶ P₀'} {p₁ : P₁ ⟶ P₁'} {p₂ : P₂ ⟶ P₂'} {p₃ : P₃ ⟶ P₃'}
    {z : Q ⟶ Q'} {z₁ : Q₁ ⟶ Q₁'} {y : Y ⟶ Y'} {n₀ : w ≫ e₀' ≅ e₀ ≫ p₀}
    {na : p₀ ≫ a' ≅ a ≫ p₁} {nb : p₁ ≫ b' ≅ b ≫ p₂} {nc : p₂ ≫ c' ≅ c ≫ p₃}
    {nr : p₃ ≫ r' ≅ r ≫ y} {nq₁ : p₂ ≫ q₁' ≅ q₁ ≫ z₁} {ns : z₁ ≫ s' ≅ s ≫ y}
    {nq : p₁ ≫ q' ≅ q ≫ z} {nE : z ≫ E' ≅ E ≫ z₁} {nv : w ≫ ev' ≅ ev ≫ z}
    {nn : w ≫ en' ≅ en ≫ y}
    (hα : SquareComm (pasteNat nc nr) (pasteNat nq₁ ns) α.hom α'.hom)
    (hN : SquareComm (pasteNat nb nq₁) (pasteNat nq nE) N.hom N'.hom)
    (h₁ : SquareComm (pasteNat (pasteNat n₀ na) nq) nv μ₁.hom μ₁'.hom)
    (h₂ : SquareComm (pasteNat (pasteNat nv nE) ns) nn μ₂.hom μ₂'.hom) :
    SquareComm (pasteNat (pasteNat n₀ (pasteNat (pasteNat na nb) nc)) nr) nn
      (waySecond α N μ₁ μ₂).hom (waySecond α' N' μ₁' μ₂').hom :=
  (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _
      ((SquareComm.associator_hom _ _ _).comp (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerLeft _
      ((hα.whiskerLeft nb).comp <| (SquareComm.associator_inv _ _ _).comp <|
        (hN.whiskerRight ns).comp (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.associator_inv _ _ _).comp <| (h₁.whiskerRight _).comp <|
    (SquareComm.associator_inv _ _ _).comp h₂

end HigherFusion.Reduction
