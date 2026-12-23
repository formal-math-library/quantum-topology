import Canon.Lemmas.FurtherTheory.CrossedRibbon.Examples
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Eval

/-!
# Graphs coloured by lines

The one-dimensional spaces labelled by the elements of a group `A` form a pointed crossed category,
for an action of `G` on `A` and a braiding with scalars `c a b`.  The morphism of a graph that they
colour is a scalar.

* `FurtherTheory.GraphHQFT.GraphDiagram.eval_crossing_val`: the scalar of a crossing.
* `FurtherTheory.GraphHQFT.GraphDiagram.eval_closure_val`: the scalar of a closure.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G]
  (d : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
  (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹)
  (hP : ∀ a b : A, Φ (d a) b * a = a * b)
  (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b)
  (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b)

/-- The comparison of the line of a row with its image under the action is the identity. -/
theorem moveIso_hom_val (g : G) : ∀ X : Row (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃),
    (moveIso g X).hom.1 = 1
  | .of (V, true) => rfl
  | .of (V, false) => by
    have h : (V.moveDualIso g).hom.1 * 1 *
        (1 * (1 * (Functor.OplaxMonoidal.η (F := (PointedSkel.action k Φ).F g)).1)) = 1 :=
      congrArg Subtype.val (moveDualIso_hom_evaluation g V)
    have h' : (Functor.OplaxMonoidal.η (F := (PointedSkel.action k Φ).F g)).1 = 1 :=
      PointedSkel.action_η_val Φ g
    have e : (V.moveDualIso g).hom.1 = 1 := by simpa [h'] using h
    exact e
  | .unit => rfl
  | .tensor X Y => by
    have h : (moveIso g (X.tensor Y)).hom.1 = (moveIso g X).hom.1 * (moveIso g Y).hom.1 * 1 := rfl
    rw [h, moveIso_hom_val g X, moveIso_hom_val g Y, mul_one, mul_one]

/-- The inverse of the comparison of the line of a row with its image is the identity, too. -/
theorem moveIso_inv_val (g : G) (X : Row (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃)) :
    (moveIso g X).inv.1 = 1 := by
  have h : (moveIso g X).hom.1 * (moveIso g X).inv.1 = 1 :=
    congrArg Subtype.val (moveIso g X).hom_inv_id
  rwa [moveIso_hom_val, one_mul] at h

namespace GraphDiagram

variable [PivotalCategoryB (PointedSkel k A)]

/-- **The scalar of a crossing** of rows with the labels `a` and `b` is `c a b`. -/
theorem eval_crossing_val (X Y Y' : Row (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃))
    (h : (moveRow _ (rowDegree X)).obj Y = Y') : (GraphDiagram.crossing X Y Y' h).eval.1 =
      (c ((rowFunctor _).obj X).as ((rowFunctor _).obj Y).as : k) := by
  subst h
  have e : (GraphDiagram.crossing X Y _ rfl).eval.1 =
      (c ((rowFunctor _).obj X).as ((rowFunctor _).obj Y).as : k) *
        (moveIso (rowDegree X) Y).inv.1 := rfl
  rw [e, moveIso_inv_val, mul_one]

/-- The scalar of an opposite crossing. -/
theorem eval_crossingInv_val (X Y Y' : Row (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃))
    (h : (moveRow _ (rowDegree X)).obj Y = Y') : (GraphDiagram.crossingInv X Y Y' h).eval.1 =
      ((c ((rowFunctor _).obj X).as ((rowFunctor _).obj Y).as)⁻¹ : kˣ) := by
  have e : (GraphDiagram.crossing X Y Y' h).eval.1 * (GraphDiagram.crossingInv X Y Y' h).eval.1 =
    1 := congrArg Subtype.val (eval_crossing_comp_eval_crossingInv X Y Y' h)
  rw [eval_crossing_val] at e
  exact Units.mul_eq_one_iff_eq_inv.1 ((mul_comm _ _).trans e)

/-- **The scalar of a closure.** -/
theorem eval_closure_val {X : Row (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃)}
    (f : GraphDiagram _ X X) : f.closure.eval.1 =
      (PivotalCategoryB.pivotalIso ((rowFunctor _).obj X)).inv.1 * f.eval.1 := by
  rw [eval_closure]
  exact PointedSkel.leftTrace_val _

end GraphDiagram

end FurtherTheory.GraphHQFT

end
