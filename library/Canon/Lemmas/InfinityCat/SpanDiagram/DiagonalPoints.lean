import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.SpanDiagram.LevelTuples
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleEvaluation

/-!
# Sections on constant tuples act on pointed maps

A point of an object over `B` and a chain of pointed maps out of a pointed set give a point of
the constant tuple, the same at every live position.  So a section on the constant tuple gives,
over every such chain, a family of sections on the object, strictly naturally in the pointed set.

## Main definitions and results

* `InfinityCat.PointedTuple.constantTuples Y`: the constant tuples, as a functor.
* `InfinityCat.PointedTuple.diagonalPoints Y a`.
* `InfinityCat.PointedTuple.constantSections q Y a`, with its projection and its naturality.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat.PointedTuple

variable {B : SSet.{w}} (Y : Over B)

/-- The tuples with every entry the same object, on pointed finite sets of the universe of the
simplices. -/
def constantTuples : FinPtd.{w} ⥤ PointedTuple (Over B) :=
  FinPtd.changeUniverse.{w + 1, w} ⋙ everywhere Y

/-- A point and a chain of pointed maps give a point at every live position: the spread point of
the chains out of the positions. -/
def diagonalPoints (a : FinPtd.{w}) :
    Y.left ⊗ nerve (Under a) ⟶ ((constantTuples Y).obj a).points :=
  spread (n := a.card) Y (𝟙 (nerve (Under a)))

/-- The base of a diagonal point. -/
theorem diagonalPoints_base (a : FinPtd.{w}) :
    diagonalPoints Y a ≫ ((constantTuples Y).obj a).pointsBase =
      (Y.hom ⊗ₘ nerveMap (Under.forget a)) :=
  rfl

/-- Diagonal points are natural in the pointed set. -/
theorem diagonalPoints_map {a b : FinPtd.{w}} (f : a ⟶ b) :
    diagonalPoints Y b ≫ pointsMap ((constantTuples Y).map f) =
      Y.left ◁ nerveMap (Under.map f) ≫ diagonalPoints Y a := by
  refine livePoints.hom_ext rfl rfl fun {d m} z i θ h h' => ?_
  obtain ⟨j, hj, -⟩ := exists_live_of_precomp ((constantTuples Y).map f) (h 0)
  exact (pointsMap_point ((constantTuples Y).map f) ((diagonalPoints Y b).app d z) hj θ h
    fun k => by
      obtain ⟨j', hj', hl⟩ := exists_live_of_precomp ((constantTuples Y).map f) (h k)
      obtain rfl : j = j' := Option.some.inj (hj.symm.trans hj')
      exact hl).trans rfl

variable {E : SSet.{w}} (q : E ⟶ B ⊗ NFin.{w})

/-- The diagonal points lie over the chains. -/
theorem diagonalPoints_over (a : FinPtd.{w}) :
    diagonalPoints Y a ≫ ((constantTuples Y).obj a).pointsBase =
      Y.left ◁ nerveMap (Under.forget a) ≫ Y.hom ▷ NFin.{w} :=
  (diagonalPoints_base Y a).trans
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The sections on constant tuples act on the chains of pointed maps out of their positions: the
sections along the diagonal points. -/
def constantSections (a : FinPtd.{w}) :
    (tupleSections q).obj ((constantTuples Y).obj a) ⊗ nerve (Under a) ⟶
      (coCartesianSections q (Y.hom ▷ NFin.{w}) : SSet.{w}) :=
  MarkedPair.sectionsAlong q (diagonalPoints Y a) (diagonalPoints_over Y a)

/-- The family of a section on a constant tuple, over the chains out of its positions. -/
abbrev constantFamily (a : FinPtd.{w}) :
    Y.left ⊗ ((tupleSections q).obj ((constantTuples Y).obj a) ⊗ nerve (Under a)) ⟶ E :=
  MarkedPair.alongFamily q ((constantTuples Y).obj a).pointsBase (diagonalPoints Y a)

/-- The action lies over the chains. -/
theorem constantSections_proj (a : FinPtd.{w}) :
    constantSections Y q a ≫ coCartesianSectionsProj q (Y.hom ▷ NFin.{w}) =
      snd _ _ ≫ nerveMap (Under.forget a) :=
  MarkedPair.sectionsAlong_proj (diagonalPoints Y a) (diagonalPoints_over Y a)

/-- The family of the action. -/
theorem uncurry_constantSections (a : FinPtd.{w}) :
    MonoidalClosed.uncurry (constantSections Y q a ≫
      (coCartesianSections q (Y.hom ▷ NFin.{w})).ι ≫ fst _ _) = constantFamily Y q a :=
  MarkedPair.sectionsAlong_family (diagonalPoints Y a) (diagonalPoints_over Y a)

/-- Families read at moved points and restricted sections are the families of the moved chains. -/
theorem lift_comp_restricted {P Pa Pb Sa Sb Ua Ub : SSet.{w}} {R : Sa ⟶ Sb} {pm : Pb ⟶ Pa}
    {Fa : Pa ⊗ Sa ⟶ E} {Fb : Pb ⊗ Sb ⟶ E} (da : P ⊗ Ua ⟶ Pa) (db : P ⊗ Ub ⟶ Pb) (g : Ub ⟶ Ua)
    (hF : Pb ◁ R ≫ Fb = pm ▷ Sa ≫ Fa) (hd : db ≫ pm = P ◁ g ≫ da) :
    P ◁ (R ▷ Ub) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ db) (snd _ _ ≫ fst _ _) ≫ Fb =
      P ◁ (Sa ◁ g) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ da) (snd _ _ ≫ fst _ _) ≫ Fa := by
  let A := lift (fst P (Sa ⊗ Ub)) (snd _ _ ≫ snd _ _)
  let t := snd P (Sa ⊗ Ub) ≫ fst _ _
  have hl : P ◁ (R ▷ Ub) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ db) (snd _ _ ≫ fst _ _) =
      lift (A ≫ db) t ≫ Pb ◁ R := by
    simp [A, t, comp_lift, comp_lift_assoc]
  have hr : P ◁ (Sa ◁ g) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ da) (snd _ _ ≫ fst _ _) =
      lift (A ≫ P ◁ g ≫ da) t := by
    simp [A, t, comp_lift, comp_lift_assoc]
  rw [reassoc_of% hl, reassoc_of% hr, hF, ← hd]
  simp [comp_lift_assoc]

/-- The action is strictly natural in the pointed set. -/
theorem constantSections_map {a b : FinPtd.{w}} (f : a ⟶ b) :
    (tupleSections q).map ((constantTuples Y).map f) ▷ nerve (Under b) ≫ constantSections Y q b =
      (tupleSections q).obj ((constantTuples Y).obj a) ◁ nerveMap (Under.map f) ≫
        constantSections Y q a := by
  refine coCartesianSections_hom_ext ?_ ?_
  · have key : ∀ (c : FinPtd.{w}) {L : SSet.{w}}
        (g : L ⟶ (tupleSections q).obj ((constantTuples Y).obj c) ⊗ nerve (Under c)),
        MonoidalClosed.uncurry ((g ≫ constantSections Y q c) ≫
          (coCartesianSections q (Y.hom ▷ NFin.{w})).ι ≫ fst _ _) =
            Y.left ◁ g ≫ constantFamily Y q c := fun c _ g => by
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, uncurry_constantSections]
    refine (key b _).trans (Eq.trans ?_ (key a _).symm)
    exact lift_comp_restricted (diagonalPoints Y a) (diagonalPoints Y b) (nerveMap (Under.map f))
      (MarkedPair.restriction_family (q := q) (pointsMap ((constantTuples Y).map f))
        (pointsMap_base ((constantTuples Y).map f))) (diagonalPoints_map Y f)
  · simp only [Category.assoc]
    change _ ≫ _ ≫ coCartesianSectionsProj q _ = _ ≫ _ ≫ coCartesianSectionsProj q _
    rw [constantSections_proj, constantSections_proj]
    rfl

end InfinityCat.PointedTuple
