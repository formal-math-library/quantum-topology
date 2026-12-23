/-
The elementary moves between standard pants decompositions with seams are moves between markings by
straight triangles.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.FurtherTheory.GraphMarking.SeamMoves
import Canon.Lemmas.FurtherNotions.SeamMoves

/-!
# Straight triangles and the elementary moves

A standard pants decomposition with seams is a marking by straight triangles.  Under this
correspondence each elementary move of the one kind is an elementary move of the other kind.  So
markings by straight triangles are connected by moves as soon as the standard pants decompositions
with seams are.

## Main results

* `FurtherNotions.TriangleMoves.isDehnTwistMove`, `isBraidingMove`, `isAssociativityMove`, `isSMove`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory FurtherTheory.Marking

noncomputable section

namespace FurtherNotions.TriangleMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M M' : Surface.Marking X} {N N' : FurtherTheory.Marking X IsStraightTriangle}

/-- **Braiding moves** between standard pants decompositions with seams are braiding moves between
the markings by straight triangles. -/
theorem isBraidingMove (hN : IsOfSeams M N) (hN' : IsOfSeams M' N') (h : M.IsBraidingMove M') :
    IsBraidingMove N N' :=
  isBraidingMove_iff.2 ((isBraidingMove_iff_of_seams hN hN').2 h)

/-- **Fusion moves** between standard pants decompositions with seams are associativity moves
between the markings by straight triangles. -/
theorem isAssociativityMove (hN : IsOfSeams M N) (hN' : IsOfSeams M' N') (h : M.IsFusionMove M') :
    IsAssociativityMove N N' :=
  isAssociativityMove_iff.2 (isFusionMove_of_seams hN hN' h)

variable [FiniteDimensional ℝ E] [T2Space S]

/-- **Twist moves** between standard pants decompositions with seams are twist moves between the
markings by straight triangles. -/
theorem isDehnTwistMove (hN : IsOfSeams M N) (hN' : IsOfSeams M' N') (h : M.IsTwistMove M') :
    IsDehnTwistMove N N' := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  exact ⟨c, t, hN.1 ▸ hc, ht, (isImage_iff_of_seams hN hN').2 hi⟩

/-- **S-moves** between standard pants decompositions with seams are S-moves between the markings by
straight triangles. -/
theorem isSMove (hN : IsOfSeams M N) (hN' : IsOfSeams M' N') (h : M.IsSMove M') :
    IsSMove N N' :=
  isSMove_iff.2 ((isSMove_iff_of_seams hN hN').2 h)

/-- The markings by straight triangles are **connected by moves** if the standard pants
decompositions with seams are. -/
theorem connected_of_legoGraph {g n : ℕ} (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (h : (legoGraph X).Connected) :
    (SimpleGraph.fromRel fun a b : FurtherTheory.MarkingClass X IsStraightTriangle =>
      ∃ N N' : FurtherTheory.Marking X IsStraightTriangle, ⟦N⟧ = a ∧ ⟦N'⟧ = b ∧
        (IsDehnTwistMove N N' ∨ IsBraidingMove N N' ∨ IsAssociativityMove N N' ∨
          IsSMove N N')).Connected := by
  let e := seamTriangleEquiv (X := X) hS hgn
  -- the markings of a standard class are standard
  have hstd {a : StandardMarkingClass X} {M : Surface.Marking X} (hM : M.toClass = a.1) :
      M.IsStandard := by
    obtain ⟨M₀, h0, h1⟩ := a.2
    obtain ⟨k, -, rfl⟩ := BordismPresentation.Markings.exists_imageMarking_eq (h0.trans hM.symm)
    exact BordismPresentation.isStandard_imageMarking k h1
  have he {M M' : {M : Surface.Marking X // M.IsStandard}} :
      (⟦e M⟧ : FurtherTheory.MarkingClass X IsStraightTriangle) = ⟦e M'⟧ ↔
        M.1.toClass = M'.1.toClass :=
    Quotient.eq.trans ((seamTriangleEquiv_equiv_iff hS hgn).trans Quotient.eq.symm)
  let f (a : StandardMarkingClass X) : FurtherTheory.MarkingClass X IsStraightTriangle :=
    ⟦e ⟨a.2.choose, a.2.choose_spec.2⟩⟧
  have hf {a : StandardMarkingClass X} {M : Surface.Marking X} (hM : M.toClass = a.1) :
      ⟦e ⟨M, hstd hM⟩⟧ = f a := he.2 (hM.trans a.2.choose_spec.1.symm)
  refine h.map ⟨f, fun {a b} hab => ?_⟩ fun N => ?_
  · obtain ⟨hne, hab⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h1 => hne (Subtype.ext ?_), ?_⟩
    · exact a.2.choose_spec.1.symm.trans ((he.1 h1).trans b.2.choose_spec.1)
    refine hab.imp ?_ ?_ <;>
    · rintro ⟨M, M', hM, hM', h⟩
      exact ⟨_, _, hf hM, hf hM', h.imp (isDehnTwistMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)
        (Or.imp (isBraidingMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)
          (Or.imp (isAssociativityMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)
            (isSMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)))⟩
  · obtain ⟨N, rfl⟩ := Quotient.exists_rep N
    obtain ⟨M, rfl⟩ := e.surjective N
    exact ⟨⟨M.1.toClass, M.1, rfl, M.2⟩, (hf rfl).symm⟩

end FurtherNotions.TriangleMoves
