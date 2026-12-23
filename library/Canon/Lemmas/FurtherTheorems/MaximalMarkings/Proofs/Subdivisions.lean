/-
Any two maximal subdivisions of a marking are joined by moves of its subdivisions.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.RefiningSteps
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ZMoves
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The maximal subdivisions of a marking

Two maximal subdivisions of a marking are joined by Z-, F- and A-moves between such subdivisions.

## Main result

* `FurtherTheorems.MaximalMarkings.preconnected_subdivisions`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory Relation
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N P Q K : Marking X}

/-- A refinement is a subdivision. -/
theorem Refines.subdivides (h : Refines N M) : Subdivides ⟦N⟧ (⟦M⟧ : MarkingClass X) := by
  obtain ⟨N', M', h₁, h₂, h₃⟩ := h
  exact (h₁.subdivides.tail ⟨N', M', .inl h₂, rfl, rfl⟩).trans h₃.subdivides

/-- A maximal marking which subdivides `M`. -/
def IsSubdivision (M P : Marking X) : Prop :=
  size P = 0 ∧ Subdivides ⟦P⟧ (⟦M⟧ : MarkingClass X)

/-- The finest refinements of a marking are maximal subdivisions. -/
theorem isSubdivision_of_mem_finest (h : N ∈ finest Refines size M) : IsSubdivision M N := by
  refine ⟨h.1, ?_⟩
  have := h.2
  clear h
  induction this with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans h.subdivides

/-- The vertex of a maximal subdivision. -/
def IsSubdivision.vertex (h : IsSubdivision M P) : subdivisions (⟦M⟧ : MarkingClass X) :=
  ⟨⟨⟦P⟧, P, rfl, size_eq_zero_iff.1 h.1⟩, h.2⟩

variable (M) in
/-- Two maximal subdivisions of `M` are joined by moves between such subdivisions. -/
def IsReachable (P Q : Marking X) : Prop :=
  ∃ (hP : IsSubdivision M P) (hQ : IsSubdivision M Q),
    ((SimpleGraph.fromEdgeSet (cutMoves X)).induce (subdivisions ⟦M⟧)).Reachable hP.vertex hQ.vertex

namespace IsReachable

/-- Being joined is reflexive. -/
theorem refl (hP : IsSubdivision M P) : IsReachable M P P :=
  ⟨hP, hP, .refl _⟩

/-- Being joined is symmetric. -/
theorem symm (h : IsReachable M P Q) : IsReachable M Q P := by
  obtain ⟨hP, hQ, h⟩ := h
  exact ⟨hQ, hP, h.symm⟩

/-- Being joined is transitive. -/
theorem trans (h : IsReachable M P Q) (h' : IsReachable M Q K) : IsReachable M P K := by
  obtain ⟨hP, hQ, h⟩ := h
  obtain ⟨_, hK, h'⟩ := h'
  exact ⟨hP, hK, h.trans h'⟩

/-- A move joins two maximal subdivisions. -/
theorem of_move (hP : IsSubdivision M P) (hQ : IsSubdivision M Q)
    (h : IsZMove P Q ∨ IsFMove P Q ∨ IsAMove P Q) : IsReachable M P Q := by
  refine ⟨hP, hQ, ?_⟩
  by_cases e : hP.vertex.1 = hQ.vertex.1
  · rw [Subtype.ext e]
  · exact SimpleGraph.Adj.reachable
      ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨_, _, rfl, P, Q, h, rfl, rfl⟩, e⟩)

end IsReachable

variable [FiniteDimensional ℝ E]

/-- **The F-moves of a subdivision** are refinements. -/
theorem Subdivides.isSame_or_transGen {x y : MarkingClass X} (h : Subdivides x y) :
    ∀ {N M : Marking X}, ⟦N⟧ = x → ⟦M⟧ = y → IsSame N M ∨ TransGen Refines N M := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact fun hN hM => .inl (isSame_of_equiv (Quotient.exact (hN.trans hM.symm)))
  | head h _ ih =>
    intro N M hN hM
    obtain ⟨A, B, hAB, hA, hB⟩ := h
    have e : IsSame N A := isSame_of_equiv (Quotient.exact (hN.trans hA.symm))
    obtain h₁ | h₁ := hAB <;> obtain h₂ | h₂ := ih hB hM
    · exact .inr (.single ((Refines.of_isFMove h₁).congr e h₂.symm))
    · exact .inr (.head ((Refines.of_isFMove h₁).congr e (.refl B)) h₂)
    · exact .inl ((e.trans h₁.isSame).trans h₂)
    · obtain ⟨C, hC, hC'⟩ := TransGen.head'_iff.1 h₂
      exact .inr (.head' (hC.congr (e.trans h₁.isSame) (.refl C)) hC')

namespace IsReachable

/-- Maximal subdivisions which agree up to isotopy and the distinguished edges are joined. -/
theorem of_isSame (h : IsSame P Q) (hQ : IsSubdivision M Q) : IsReachable M P Q := by
  obtain ⟨P', h, hc, hp, he⟩ := h
  have h' : IsReachable M P' Q := by
    have hZ := reflTransGen_isZMove hc hp he
    clear h hc hp he
    induction hZ using ReflTransGen.head_induction_on with
    | refl => exact .refl hQ
    | @head A B hAB _ ih =>
      have hB := ih.choose
      exact (of_move ⟨size_eq_of_isSame hAB.isSame ▸ hB.1, hAB.isSame.subdivides.trans hB.2⟩ hB
        (.inl hAB)).trans ih
  obtain ⟨hP', hQ', h'⟩ := h'
  have e : (⟦P⟧ : MarkingClass X) = ⟦P'⟧ := Quotient.sound h
  refine ⟨⟨(size_eq_of_isSame (isSame_of_equiv h)).trans hP'.1, e ▸ hP'.2⟩, hQ', ?_⟩
  convert h' using 1
  exact Subtype.ext (Subtype.ext e)

/-- A refinement joins two maximal subdivisions. -/
theorem of_refines (h : Refines P Q) (hP : IsSubdivision M P) (hQ : IsSubdivision M Q) :
    IsReachable M P Q := by
  obtain ⟨N', M', h₁, h₂, h₃⟩ := h
  have h₁ := of_isSame h₁.symm hP
  have h₃ := of_isSame h₃ hQ
  exact (h₁.symm.trans (of_move h₁.choose h₃.choose (.inr (.inl h₂)))).trans h₃

/-- An exchange by an A-move joins two maximal subdivisions. -/
theorem of_isExchange (h : IsExchange P Q) (hP : IsSubdivision M P) (hQ : IsSubdivision M Q) :
    IsReachable M P Q := by
  obtain h | ⟨K, K', h₁, h₂, h⟩ := h
  · exact of_isSame h hQ
  · have h₁ := of_isSame h₁.symm hP
    have h₂ := of_isSame h₂.symm hQ
    refine (h₁.symm.trans ?_).trans h₂
    exact h.elim (fun h => of_move h₁.choose h₂.choose (.inr (.inr h)))
      fun h => (of_move h₂.choose h₁.choose (.inr (.inr h))).symm

/-- Finest refinements which are joined by refinements and exchanges are joined by moves. -/
theorem of_joinedIn (h : JoinedIn Refines IsExchange (finest Refines size M) P Q)
    (hP : P ∈ finest Refines size M) : IsReachable M P Q := by
  induction h with
  | refl => exact .refl (isSubdivision_of_mem_finest hP)
  | tail _ h ih =>
    obtain ⟨⟨h₁, h₂⟩, h⟩ := h
    have h₁ := isSubdivision_of_mem_finest h₁
    have h₂ := isSubdivision_of_mem_finest h₂
    refine ih.trans ?_
    obtain h | h | h | h := h
    exacts [of_refines h h₁ h₂, (of_refines h h₂ h₁).symm, of_isExchange h h₁ h₂,
      (of_isExchange h h₂ h₁).symm]

end IsReachable

variable [T2Space S]

/-- **The maximal subdivisions of a marking are joined** by Z-, F- and A-moves between such
subdivisions. -/
theorem preconnected_subdivisions (m : subdivisionOrder X) :
    ((SimpleGraph.fromEdgeSet (cutMoves X)).induce (subdivisions m)).Preconnected := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep m
  have key : ∀ a : subdivisions (⟦M⟧ : MarkingClass X), ∃ P A : Marking X, ⟦P⟧ = a.1.1 ∧
      A ∈ finest Refines size M ∧ IsReachable M P A := by
    rintro ⟨⟨_, P, rfl, hP⟩, ha⟩
    have hP := size_eq_zero_iff.2 hP
    obtain h | h := Subdivides.isSame_or_transGen ha rfl rfl
    · have hM := (size_eq_of_isSame h).symm.trans hP
      exact ⟨P, M, rfl, ⟨hM, .refl⟩, .of_isSame h ⟨hM, .refl⟩⟩
    · exact ⟨P, P, rfl, ⟨hP, h.to_reflTransGen⟩, .refl ⟨hP, ha⟩⟩
  intro a b
  obtain ⟨P, A, ha, hA, hPA⟩ := key a
  obtain ⟨Q, B, hb, hB, hQB⟩ := key b
  obtain ⟨hP, hQ, h⟩ := (hPA.trans (.of_joinedIn ((isRefinement X).joined hA hB) hA)).trans hQB.symm
  have ea : hP.vertex = a := Subtype.ext (Subtype.ext ha)
  have eb : hQ.vertex = b := Subtype.ext (Subtype.ext hb)
  exact ea ▸ eb ▸ h

end FurtherTheorems.MaximalMarkings
