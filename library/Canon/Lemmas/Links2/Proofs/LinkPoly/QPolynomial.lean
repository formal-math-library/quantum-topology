import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Links2.Proofs.Diagram.SkeinQuadruple
import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketRecursion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes

/-!
# The Q polynomial as a function of links and as a function of diagrams

`LinkPoly.IsQPolynomial` describes the Q polynomial as a function of diagrams, and
`Canon.IsQInvariant` as a function of the types of nonempty links without orientation.  A function
of link types gives one of diagrams, whose value at a diagram is the value at the link drawn there;
the empty diagram may have any value.

## Main results

* `Published2.Links.QPolynomial.isQInvariant_iff`: under this translation the two notions agree.
* `Published2.Links.QPolynomial.exists_readsLink`: every function of link types is translated.
* `Published2.Links.QPolynomial.existsUnique_readsLink`: every Q polynomial of diagrams is the
  translation of exactly one function of link types.
-/

open Diagram
open scoped Manifold

namespace Published2.Links.QPolynomial

variable {R : Type*}

/-- The function `Q'` of diagrams reads off the function `Q` of the types of nonempty links without
orientation: its value at every diagram of a link is the value of `Q` at the type of the link. -/
def ReadsLink (Q' : PD → R) (Q : Canon.NonemptyUnorientedLinkType → R) : Prop :=
  ∀ (P : PD) (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
    (∃ o, P.IsDiagramOf o L) → Q' P = Q (.of L.toPeriodOne n.succ_ne_zero)

/-- Links without orientation that are equivalent have the same type. -/
theorem of_toPeriodOne_eq {n : ℕ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : L.UnorientedEquivalent L') :
    Canon.NonemptyUnorientedLinkType.of L.toPeriodOne n.succ_ne_zero =
      .of L'.toPeriodOne n.succ_ne_zero :=
  Subtype.ext (Quotient.sound (Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2 h))

/-- Every nonempty link of period one is the form of period one of a link. -/
theorem exists_toPeriodOne_eq (M : Canon.Link) (h : M.numComponents ≠ 0) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)), L.toPeriodOne = M := by
  have key := Knot.Link.toPeriodOne_ofPeriodOne M
  generalize Knot.Link.ofPeriodOne M (Equiv.refl _) = L at key
  generalize M.numComponents = m at h L
  cases m with
  | zero => exact absurd rfl h
  | succ n => exact ⟨n, L, key⟩

/-- A diagram that is not empty is a diagram of a nonempty link. -/
theorem exists_link (P : PD) (h : P.numCrossings ≠ 0 ∨ P.loops ≠ 0) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
      ∃ o, P.IsDiagramOf o L := by
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨k, L, hL⟩ := P.exists_isDiagramOf o
  cases k with
  | zero =>
    have := P.numComponents_eq_zero_iff.1 hL.numComponents_eq
    omega
  | succ n => exact ⟨n, L, o, hL⟩

/-- Two empty diagrams are the same. -/
theorem eq_of_isEmpty {P P' : PD} (h : ¬(P.numCrossings ≠ 0 ∨ P.loops ≠ 0))
    (h' : ¬(P'.numCrossings ≠ 0 ∨ P'.loops ≠ 0)) : P = P' := by
  obtain ⟨k, e, h₁, h₂, v, h₃, l, h₄⟩ := P
  obtain ⟨k', e', h₁', h₂', v', h₃', l', h₄'⟩ := P'
  simp only [not_or, not_not] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  obtain rfl : e = e' := funext fun d => d.1.elim0
  obtain rfl : v = v' := funext fun d => d.1.elim0
  rfl

/-- Two nonempty links with a common diagram have the same type. -/
theorem of_toPeriodOne_eq_of_isDiagramOf {P : PD} {n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n' + 1)}
    (hL : ∃ o, P.IsDiagramOf o L) (hL' : ∃ o, P.IsDiagramOf o L') :
    Canon.NonemptyUnorientedLinkType.of L.toPeriodOne n.succ_ne_zero =
      .of L'.toPeriodOne n'.succ_ne_zero := by
  obtain ⟨o, h⟩ := hL
  obtain ⟨o', h'⟩ := hL'
  obtain rfl : n = n' := Nat.succ_injective (h.numComponents_eq.symm.trans h'.numComponents_eq)
  exact of_toPeriodOne_eq
    ((Checks.CodeMoves.reidemeisterEquivalent_iff_unorientedEquivalent h h').1 (.refl P))

/-- A diagram without crossings that is one circle is a diagram of every unknot. -/
theorem exists_isDiagramOf_of_isUnknot {P : PD} (h : P.numCrossings = 0) (hl : P.loops = 1) {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.toPeriodOne.IsUnknot) :
    ∃ o, P.IsDiagramOf o L := by
  refine PD.exists_isDiagramOf_iff_represents.2
    (.of_linkDiagram (Canon.represents_circles_of_isUnknot hL) ?_)
  obtain ⟨k, e, h₁, h₂, v, h₃, l, h₄⟩ := P
  obtain rfl : k = 0 := h
  exact ⟨hl.symm, Equiv.refl _, fun i => i.elim0, fun x => x.1.elim0⟩

/-- A smoothing of a diagram at a crossing is not empty. -/
theorem resolve_ne_zero_or (P : PD) (c : P.Crossing) (b : Bool) :
    (P.resolve c b).numCrossings ≠ 0 ∨ (P.resolve c b).loops ≠ 0 := by
  have h := P.toUnoriented.smooth_numCrossings_ne_zero_or c b
  rwa [(Smoothing.isIso_smooth P c b).1] at h

variable [CommRing R] {z : R} {Q : Canon.NonemptyUnorientedLinkType → R} {Q' : PD → R}

/-- **The Q polynomial on links and on diagrams.** If a function of diagrams reads off a function of
link types, then the first is the Q polynomial exactly when the second is. -/
theorem isQInvariant_iff (h : ReadsLink Q' Q) :
    Canon.IsQInvariant z Q ↔ LinkPoly.IsQPolynomial z Q' := by
  constructor
  · intro hQ
    refine ⟨fun D D' _ _ hD => ?_, fun D h₀ h₁ => ?_, fun Dp Dm D₀ Di _ _ _ _ hD => ?_⟩
    · have hlink : ∀ {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n},
          (∃ o, D.IsDiagramOf o L) ↔ ∃ o, D'.IsDiagramOf o L :=
        hD.elim Checks.CodeMoves.exists_isDiagramOf_iff_of_iso
          Checks.CodeMoves.exists_isDiagramOf_iff_of_isReidemeisterMove
      by_cases hne : D.numCrossings ≠ 0 ∨ D.loops ≠ 0
      · obtain ⟨n, L, hL⟩ := exists_link D hne
        rw [h D n L hL, h D' n L (hlink.1 hL)]
      by_cases hne' : D'.numCrossings ≠ 0 ∨ D'.loops ≠ 0
      · obtain ⟨n, L, hL⟩ := exists_link D' hne'
        rw [h D n L (hlink.2 hL), h D' n L hL]
      · rw [eq_of_isEmpty hne hne']
    · have hu : (Knot.unlink 1).toPeriodOne.IsUnknot := by
        rw [Knot.Link.toPeriodOne_unlink]
        exact Canon.Link.isIsotopicUnoriented_refl _
      exact (h D 0 _ (exists_isDiagramOf_of_isUnknot h₀ h₁ hu)).trans (hQ.unknot _ _ hu)
    · obtain ⟨c, rfl, rfl, rfl⟩ := id hD
      obtain ⟨n₁, L₁, hL₁⟩ := exists_link Dp (Or.inl (Fin.pos c).ne')
      obtain ⟨n₂, L₂, hL₂⟩ := exists_link (Dp.crossingChange c) (Or.inl (Fin.pos c).ne')
      obtain ⟨m₁, LA, hLA⟩ := exists_link _ (resolve_ne_zero_or Dp c false)
      obtain ⟨m₂, LB, hLB⟩ := exists_link _ (resolve_ne_zero_or Dp c true)
      rw [h _ _ _ hL₁, h _ _ _ hL₂, h _ _ _ hLA, h _ _ _ hLB]
      exact hQ.skein _ _ _ _ _ _ _ _ (SkeinQuadruple.isSkeinQuadruple_toPeriodOne_iff.2
        ⟨_, _, _, _, hD, hL₁, hL₂, hLA, hLB⟩)
  · rintro ⟨-, hc, hs⟩
    refine ⟨fun M hM hu => ?_, fun M₁ M₂ MA MB h₁ h₂ hA hB hM => ?_⟩
    · obtain ⟨n, L, rfl⟩ := exists_toPeriodOne_eq M hM
      let P : PD := ⟨0, id, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
        fun c => c.elim0, 1⟩
      exact (h P n L (exists_isDiagramOf_of_isUnknot rfl rfl hu)).symm.trans (hc P rfl rfl)
    · obtain ⟨n₁, L₁, rfl⟩ := exists_toPeriodOne_eq M₁ h₁
      obtain ⟨n₂, L₂, rfl⟩ := exists_toPeriodOne_eq M₂ h₂
      obtain ⟨m₁, LA, rfl⟩ := exists_toPeriodOne_eq MA hA
      obtain ⟨m₂, LB, rfl⟩ := exists_toPeriodOne_eq MB hB
      obtain ⟨Dp, Dm, D₀, Di, hD, hL₁, hL₂, hLA, hLB⟩ :=
        SkeinQuadruple.isSkeinQuadruple_toPeriodOne_iff.1 hM
      have key := hs Dp Dm D₀ Di Dp.planar.out Dm.planar.out D₀.planar.out Di.planar.out hD
      rwa [h _ _ _ hL₁, h _ _ _ hL₂, h _ _ _ hLA, h _ _ _ hLB] at key

/-- Every function of the types of nonempty links without orientation is read off by a function of
diagrams. -/
theorem exists_readsLink (Q : Canon.NonemptyUnorientedLinkType → R) : ∃ Q', ReadsLink Q' Q := by
  classical
  refine ⟨fun P => if hP : P.numCrossings ≠ 0 ∨ P.loops ≠ 0 then
    Q (.of (exists_link P hP).choose_spec.choose.toPeriodOne (Nat.succ_ne_zero _)) else 0,
    fun P n L hL => ?_⟩
  have hP : P.numCrossings ≠ 0 ∨ P.loops ≠ 0 := by
    by_contra hP
    obtain ⟨o, hL⟩ := hL
    have h := P.numComponents_eq_zero_iff.2 (by simpa only [not_or, not_not] using hP)
    exact n.succ_ne_zero (hL.numComponents_eq.symm.trans h)
  exact (dif_pos hP).trans (congrArg Q
    (of_toPeriodOne_eq_of_isDiagramOf (exists_link P hP).choose_spec.choose_spec hL))

/-- **A Q polynomial of diagrams is a function of links**: it reads off exactly one function of the
types of nonempty links without orientation. -/
theorem existsUnique_readsLink (h : LinkPoly.IsQPolynomial z Q') : ∃! Q, ReadsLink Q' Q := by
  have hmove : ∀ {P P' : PD}, P.ReidemeisterEquivalent P' → Q' P = Q' P' := by
    intro P P' hP
    induction hP with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (h.1 _ _ (PD.planar _).out (PD.planar _).out hs)
  have hlink : ∀ T : Canon.NonemptyUnorientedLinkType,
      ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
        .of L.toPeriodOne n.succ_ne_zero = T := by
    rintro ⟨T, hT⟩
    induction T using Quotient.ind with | _ M
    obtain ⟨n, L, rfl⟩ := exists_toPeriodOne_eq M hT
    exact ⟨n, L, rfl⟩
  choose n L hL using hlink
  choose P o hP using fun T => PD.exists_isDiagramOf_link (L T)
  refine ⟨fun T => Q' (P T), fun P' n' L' hL' => ?_, fun Q hQ => funext fun T => ?_⟩
  · obtain ⟨o', hL'⟩ := hL'
    let T : Canon.NonemptyUnorientedLinkType := .of L'.toPeriodOne n'.succ_ne_zero
    have hT : (L T).toPeriodOne.IsIsotopicUnoriented L'.toPeriodOne :=
      Quotient.exact (congrArg Subtype.val (hL T))
    obtain ⟨o₁, h₁⟩ := PD.exists_isDiagramOf_iff_represents.2
      ((PD.exists_isDiagramOf_iff_represents.1 ⟨o T, hP T⟩).of_isIsotopicUnoriented hT)
    exact hmove ((Checks.CodeMoves.reidemeisterEquivalent_iff_unorientedEquivalent hL' h₁).2
      (.refl L'))
  · rw [hQ (P T) _ (L T) ⟨o T, hP T⟩, hL T]

end Published2.Links.QPolynomial
