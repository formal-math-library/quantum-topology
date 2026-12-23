import Canon.Lemmas.LanglandsTheory.GraphUnion.Cofinal
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Ranked

/-!
# The relative determinant of a run read at the stages of one rank

## Main definitions

* `LanglandsStatement.ChainPoint.rankedFamily`: the maps of an element of the relative determinant
  of two bundles at the common lattices whose quotients have one rank.
* `LanglandsStatement.ChainPoint.RunDet.family`: the same for a run.
* `LanglandsStatement.ChainPoint.IsFamilyComposite`: composites of these maps for a split run.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsTheory

namespace LanglandsStatement.ChainPoint

open FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The relative determinant of the adjoint sections of two bundles identified off the points of
some labels, on the disc around these points. -/
abbrev detLine (A : ChainPoint.{u, w} X (hopfGroup k H)) {L : Set (Label A.operation)}
    {n n' : ChainNode A.operation} (h : ChainNode.AgreesOff n n' L) :
    Submodule A.algebra (RelativeDet.Family A.algebra (A.graphsUnionIdeal L) (A.agreeing h)) :=
  relativeDetLine A.algebra (A.graphsUnionIdeal L) (A.agreeing h)

/-- The isomorphism takes relative determinants on a smaller disc to those on a larger one, for
bundles identified off the points of the smaller disc. -/
abbrev IsDiscExtension {A : ChainPoint.{u, w} X (hopfGroup k H)} {L L' : Set (Label A.operation)}
    {m n m' n' : ChainNode A.operation} {h : ChainNode.AgreesOff m n L}
    {h' : ChainNode.AgreesOff m' n' L'} (e : A.detLine h' ≃ₗ[A.algebra] A.detLine h) (hL : L' ⊆ L)
    (hm : m.around L ≤ m'.around L') (hn : n.around L ≤ n'.around L') : Prop :=
  RelativeDet.IsExtensionOf (A.sectionsRestrict hL hm) (A.sectionsRestrict hL hn) e

/-- The maps of an element of the relative determinant of two bundles at the stages of one rank. -/
def rankedFamily {A : ChainPoint.{u, w} X (hopfGroup k H)} {L : Set (Label A.operation)}
    {n n' : ChainNode A.operation} {h : ChainNode.AgreesOff n n' L} (ω : A.detLine h) :
    RankedDet.Family A.algebra (A.graphsSumIdeal L) (A.agreeing h) :=
  RelativeDet.ranked (GraphUnion.exists_graphsUnionIdeal_pow_le A L) ω.1

/-- The maps of an element of the relative determinant of a run at the stages of one rank. -/
def RunDet.family {A : ChainPoint.{u, w} X (hopfGroup k H)} {D : RootSet A.operation}
    (ω : A.RunDet D) :
    RankedDet.Family A.algebra (A.graphsSumIdeal D.labels) (A.agreeing D.agreesOff_before_after) :=
  rankedFamily (h := D.agreesOff_before_after) ω

/-- The maps of the parts at the stages of one rank, extended to the disc of the whole run, compose
to those of the whole. -/
def IsFamilyComposite (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃)
    (ζ₁ : RankedDet.Family P.algebra (P.graphsSumIdeal D₁.labels)
      (P.agreeing D₁.agreesOff_before_after))
    (ζ₂ : RankedDet.Family P.algebra (P.graphsSumIdeal D₂.labels)
      (P.agreeing D₂.agreesOff_before_after))
    (ζ₃ : RankedDet.Family P.algebra (P.graphsSumIdeal D₃.labels)
      (P.agreeing D₃.agreesOff_before_after)) :
    Prop :=
  ∃ (η₁ : rankedDetLine P.algebra (P.graphsSumIdeal D₃.labels)
    (P.agreeing h.agreesOff_before_middle))
    (η₂ : rankedDetLine P.algebra (P.graphsSumIdeal D₃.labels)
      (P.agreeing h.agreesOff_middle_after)),
    RankedDet.IsExtensionOf (P.sectionsRestrict (n := D₃.before) (n' := D₁.before) h.labels_left
      h.before_le_left)
        (P.sectionsRestrict (n := h.middle) (n' := D₁.after) h.labels_left
          h.middle_le_left) η₁.1 ζ₁ ∧
      RankedDet.IsExtensionOf (P.sectionsRestrict (n := h.middle) (n' := D₂.before) h.labels_right
        h.middle_le_right)
        (P.sectionsRestrict (n := D₃.after) (n' := D₂.after) h.labels_right
          h.after_le_right) η₂.1 ζ₂ ∧
      RankedDet.IsComposite η₁.1 η₂.1 ζ₃

end LanglandsStatement.ChainPoint
