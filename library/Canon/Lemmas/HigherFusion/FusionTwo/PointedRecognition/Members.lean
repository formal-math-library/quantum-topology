/-
Charts of the members and cells with a prescribed part.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Lifts

/-!
# Charts of the members

A member `X g` has a chart over the point in degree `g`, and every summand of a chart of degree
`g` gives a lift out of it. Cells are also given here with a prescribed part on the nose.

## Main definitions

* `HigherFusion.Chart.member`: the chart of a member.
* `HigherFusion.Chart.memberLift`: the lift out of it that a summand gives.
* `HigherFusion.Chart.Cell.ofShape`, `HigherFusion.Chart.Cell.isoOfShape`: cells with a given
  natural transformation.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

variable (k) in
/-- The legs of a member over the point of its degree. -/
def Legs.member (X : G → D) (g : G) : Legs X (GradedTwoVect.point (k := k) g) (X g) where
  leg _ := 𝟙 _
  proj _ := 𝟙 _
  unit _ := ⟨λ_ _⟩
  orth x y h := absurd (Subsingleton.elim (α := Unit) x y) h
  total := ⟨fun _ => (λ_ _).inv, fun _ => (λ_ _).hom, by
    change ∑ _x : Unit, _ = _
    rw [Fintype.sum_unique]
    exact (λ_ (𝟙 (X g))).inv_hom_id⟩

namespace GradedTwoVect

variable {A : GradedTwoVect k G}

/-- The vector of a summand after the one vector of its point is that vector. -/
theorem nonempty_point_comp_single {g : G} (x : A.ι) (h : A.deg x = g) :
    Nonempty (single (pointPlace (A := point (k := k) g) () rfl) ≫
      single (pointPlace x h) ≅ single (pointPlace x h)) :=
  ⟨relabel
    { toFun := fun _ => ()
      invFun := fun _ => Meet.mk () () rfl
      left_inv := fun _ => Meet.ext (Subsingleton.elim (α := Unit) _ _)
        (Subsingleton.elim (α := Unit) _ _)
      right_inv := fun _ => Subsingleton.elim (α := Unit) _ _ }
    (fun _ => Subsingleton.elim (α := Unit) _ _) fun _ => rfl⟩

end GradedTwoVect

variable [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] [LocallyLinear k D] {X : G → D}

namespace Chart

variable (k X) in
/-- The chart of a member. -/
@[implicit_reducible]
def member (g : G) : Chart k X :=
  ⟨GradedTwoVect.point g, X g, Legs.member k X g⟩

/-- The lift out of the chart of a member that a summand gives. -/
@[implicit_reducible]
def memberLift (A : Chart k X) {g : G} (x : A.shape.ι) (h : A.shape.deg x = g) :
    member k X g ⟶ A :=
  liftOfLegs (A := member k X g) (A.legs.legAt x h) (single (pointPlace x h)) fun _ =>
    ⟨λ_ _ ≪≫ (A.evalSingle x h).symm ≪≫
      (A.eval g).mapIso (nonempty_point_comp_single x h).some.symm⟩

variable (hX : IsSimpleFamily k X) {A B : Chart k X} {p q : A ⟶ B}
include hX

/-- The cell with a given natural transformation. -/
@[implicit_reducible]
def Cell.ofShape (p q : A ⟶ B) (ξ : p.shape ⟶ q.shape) : p ⟶ q :=
  ⟨(Cell.exists_of_shape hX p q ξ).choose.hom, ξ, fun g u => by
    have h := (Cell.exists_of_shape hX p q ξ).choose.over g u
    rwa [(Cell.exists_of_shape hX p q ξ).choose_spec] at h⟩

/-- The isomorphism of lifts with a given natural isomorphism. -/
@[implicit_reducible]
def Cell.isoOfShape (p q : A ⟶ B) (ξ : p.shape ≅ q.shape) : p ≅ q where
  hom := Cell.ofShape hX p q ξ.hom
  inv := Cell.ofShape hX q p ξ.inv
  hom_inv_id := Cell.ext_shape ξ.hom_inv_id
  inv_hom_id := Cell.ext_shape ξ.inv_hom_id

end Chart

end HigherFusion

end
