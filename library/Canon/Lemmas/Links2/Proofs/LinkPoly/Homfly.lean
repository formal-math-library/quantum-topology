import Canon.LinkPoly.Homfly
import Canon.Lemmas.Links2.Proofs.LinkPoly.QPolynomial
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.LinkSkeinTriple

/-!
# The HOMFLY-PT polynomial as a function of links and as a function of diagrams

`LinkPoly.IsHomflyPT` describes the HOMFLY-PT polynomial as a function of oriented diagrams, and
`Canon.IsHomflyInvariant` as a function of the types of nonempty oriented links.  A function of link
types gives one of diagrams, whose value at a diagram is the value at the link drawn there; the
empty diagram may have any value.  The parameter `a` of the first is the inverse of the parameter
`v` of the second.

## Main results

* `Published2.Links.HomflyPolynomial.isHomflyInvariant_iff`: under this translation the two notions
  agree.
* `Published2.Links.HomflyPolynomial.exists_readsLink`: every function of link types is translated.
* `Published2.Links.HomflyPolynomial.existsUnique_readsLink`: every HOMFLY-PT polynomial of diagrams
  is the translation of exactly one function of link types.
-/

open Diagram
open Published3.Links.SkeinTriple (isSkeinTriple_toPeriodOne_iff_exists)
open scoped Manifold

namespace Published2.Links.HomflyPolynomial

variable {n n' m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- A directed diagram that is not empty is a diagram of a nonempty link. -/
theorem exists_link (D : Σ D : PD, D.Orientation) (h : D.1.numCrossings ≠ 0 ∨ D.1.loops ≠ 0) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)), D.1.IsDiagramOf D.2 L := by
  obtain ⟨k, L, hL⟩ := D.1.exists_isDiagramOf D.2
  cases k with
  | zero =>
    have := D.1.numComponents_eq_zero_iff.1 hL.numComponents_eq
    omega
  | succ n => exact ⟨n, L, hL⟩

/-- Two empty directed diagrams are the same. -/
theorem eq_of_numComponents_eq_zero {D D' : Σ D : PD, D.Orientation} (h : D.1.numComponentsB = 0)
    (h' : D'.1.numComponentsB = 0) : D = D' := by
  obtain ⟨P, f, hf, hg, l⟩ := D
  obtain ⟨P', f', hf', hg', l'⟩ := D'
  obtain ⟨hc, hl⟩ := P.numComponents_eq_zero_iff.1 h
  obtain ⟨hc', hl'⟩ := P'.numComponents_eq_zero_iff.1 h'
  obtain rfl : P = P' := QPolynomial.eq_of_isEmpty (by omega) (by omega)
  obtain rfl : f = f' := funext fun d => absurd (Fin.pos d.1) (by omega)
  obtain rfl : l = l' := funext fun i => absurd (Fin.pos i) (by omega)
  rfl

/-- Two nonempty links with a common directed diagram have the same type. -/
theorem of_toPeriodOne_eq {D : Σ D : PD, D.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n' + 1)}
    (h : D.1.IsDiagramOf D.2 L) (h' : D.1.IsDiagramOf D.2 L') :
    Canon.NonemptyLinkType.of L.toPeriodOne n.succ_ne_zero =
      .of L'.toPeriodOne n'.succ_ne_zero := by
  obtain rfl : n = n' := Nat.succ_injective (h.numComponents_eq.symm.trans h'.numComponents_eq)
  exact Canon.NonemptyLinkType.of_eq_of_isIsotopic
    (Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.2 (h.equivalent h'))

/-- A diagram without crossings that is one circle, with either direction, is a diagram of every
unknot. -/
theorem isDiagramOf_of_isUnknot {D : Σ D : PD, D.Orientation} (h : D.1.numCrossings = 0)
    (hl : D.1.loops = 1) (hL : L.toPeriodOne.IsUnknot) : D.1.IsDiagramOf D.2 L := by
  refine PD.isDiagramOf_iff_represents.2
    ((Canon.represents_circles_of_isUnknot hL).of_isIso ?_)
  obtain ⟨⟨k, e, h₁, h₂, v, h₃, l, h₄⟩, o⟩ := D
  obtain rfl : k = 0 := h
  exact ⟨hl.symm, Equiv.refl _, fun i => i.elim0, fun x => x.1.elim0⟩

variable {R : Type*}

/-- The function `F` of directed diagrams reads off the function `P` of the types of nonempty
oriented links: its value at every diagram of a link is the value of `P` at the type of the
link. -/
def ReadsLink (F : (Σ D : PD, D.Orientation) → R) (P : Canon.NonemptyLinkType → R) : Prop :=
  ∀ (D : Σ D : PD, D.Orientation) (n : ℕ)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
    D.1.IsDiagramOf D.2 L → F D = P (.of L.toPeriodOne n.succ_ne_zero)

/-- Every function of the types of nonempty oriented links is read off by a function of directed
diagrams. -/
theorem exists_readsLink [Zero R] (P : Canon.NonemptyLinkType → R) : ∃ F, ReadsLink F P := by
  classical
  refine ⟨fun D => if hD : D.1.numCrossings ≠ 0 ∨ D.1.loops ≠ 0 then
    P (.of (exists_link D hD).choose_spec.choose.toPeriodOne (Nat.succ_ne_zero _)) else 0,
    fun D n L hL => ?_⟩
  have hD : D.1.numCrossings ≠ 0 ∨ D.1.loops ≠ 0 := by
    by_contra hD
    have h := D.1.numComponents_eq_zero_iff.2 (by simpa only [not_or, not_not] using hD)
    exact n.succ_ne_zero (hL.numComponents_eq.symm.trans h)
  exact (dif_pos hD).trans (congrArg P
    (of_toPeriodOne_eq (exists_link D hD).choose_spec.choose_spec hL))

variable [CommRing R] {v : Rˣ} {z : R} {F : (Σ D : PD, D.Orientation) → R}
  {P : Canon.NonemptyLinkType → R}

/-- **The HOMFLY-PT polynomial on links and on diagrams.** If a function of directed diagrams reads
off a function of link types, then the first is a HOMFLY-PT polynomial with the parameters `v⁻¹` and
`z` exactly when the second is one with the parameters `v` and `z`. -/
theorem isHomflyInvariant_iff (h : ReadsLink F P) :
    Canon.IsHomflyInvariant v z P ↔ LinkPoly.IsHomflyPT v⁻¹ z F := by
  constructor
  · intro hP
    refine ⟨fun D D' _ _ hD => ?_, fun D h₀ h₁ => ?_, fun Dp Dm D₀ _ hD => ?_⟩
    · obtain ⟨k, L, hL⟩ := D.1.exists_isDiagramOf D.2
      have hL' := (Checks.CodeMoves.isDiagramOf_iff_of_orientedReidemeisterEquivalent
        (S := Set.univ) (.single (hD.imp_right fun ⟨τ, hτ⟩ => ⟨τ, trivial, hτ⟩))).1 hL
      cases k with
      | zero => rw [eq_of_numComponents_eq_zero hL.numComponents_eq hL'.numComponents_eq]
      | succ n => rw [h D n L hL, h D' n L hL']
    · have hu : (Knot.unlink 1).toPeriodOne.IsUnknot := by
        rw [Knot.Link.toPeriodOne_unlink]
        exact Canon.Link.isIsotopicUnoriented_refl _
      exact (h D 0 _ (isDiagramOf_of_isUnknot h₀ h₁ hu)).trans (hP.unknot _ _ hu)
    · obtain ⟨c, hc, rfl, o', ho', rfl⟩ := id hD
      obtain ⟨n₁, L₁, hL₁⟩ := exists_link Dp (Or.inl (Fin.pos c).ne')
      obtain ⟨n₂, L₂, hL₂⟩ := exists_link ⟨Dp.1.crossingChange c, Dp.2.crossingChange c⟩
        (Or.inl (Fin.pos c).ne')
      obtain ⟨m, L₀, hL₀⟩ := exists_link ⟨_, o'⟩ (QPolynomial.resolve_ne_zero_or Dp.1 c _)
      rw [h _ _ _ hL₁, h _ _ _ hL₂, h _ _ _ hL₀, inv_inv]
      exact hP.skein _ _ _ _ _ _
        (isSkeinTriple_toPeriodOne_iff_exists.2 ⟨_, _, _, hD, hL₁, hL₂, hL₀⟩)
  · rintro ⟨-, hc, hs⟩
    refine ⟨fun M hM hu => ?_, fun Mp Mm M₀ hp hm h₀ hM => ?_⟩
    · obtain ⟨n, L, rfl⟩ := QPolynomial.exists_toPeriodOne_eq M hM
      let D : PD := ⟨0, id, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
        fun c => c.elim0, 1⟩
      obtain ⟨o⟩ := D.nonempty_orientation
      exact (h ⟨D, o⟩ n L (isDiagramOf_of_isUnknot rfl rfl hu)).symm.trans (hc ⟨D, o⟩ rfl rfl)
    · obtain ⟨n₁, L₁, rfl⟩ := QPolynomial.exists_toPeriodOne_eq Mp hp
      obtain ⟨n₂, L₂, rfl⟩ := QPolynomial.exists_toPeriodOne_eq Mm hm
      obtain ⟨m, L₀, rfl⟩ := QPolynomial.exists_toPeriodOne_eq M₀ h₀
      obtain ⟨Dp, Dm, D₀, hD, hL₁, hL₂, hL₀⟩ := isSkeinTriple_toPeriodOne_iff_exists.1 hM
      have key := hs Dp Dm D₀ Dp.1.planar.out hD
      rwa [h _ _ _ hL₁, h _ _ _ hL₂, h _ _ _ hL₀, inv_inv] at key

/-- **A HOMFLY-PT polynomial of diagrams is a function of links**: it reads off exactly one function
of the types of nonempty oriented links. -/
theorem existsUnique_readsLink (h : LinkPoly.IsHomflyPT v z F) : ∃! P, ReadsLink F P := by
  have hmove : ∀ {D D' : Σ D : PD, D.Orientation},
      PD.OrientedReidemeisterEquivalent Set.univ D D' → F D = F D' := by
    intro D D' hD
    induction hD with
    | refl => rfl
    | tail _ hs ih =>
      exact ih.trans (h.invariant _ _ (PD.planar _).out (PD.planar _).out
        (hs.imp_right fun ⟨τ, _, hτ⟩ => ⟨τ, hτ⟩))
  have hlink : ∀ T : Canon.NonemptyLinkType,
      ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
        .of L.toPeriodOne n.succ_ne_zero = T := by
    rintro ⟨T, hT⟩
    induction T using Quotient.ind with | _ M
    obtain ⟨n, L, rfl⟩ := QPolynomial.exists_toPeriodOne_eq M hT
    exact ⟨n, L, rfl⟩
  choose n L hL using hlink
  choose D o hD using fun T => PD.exists_isDiagramOf_link (L T)
  refine ⟨fun T => F ⟨D T, o T⟩, fun D' n' L' hL' => ?_, fun P hP => funext fun T => ?_⟩
  · let T : Canon.NonemptyLinkType := .of L'.toPeriodOne n'.succ_ne_zero
    have hT : (L T).toPeriodOne.IsIsotopic L'.toPeriodOne :=
      Quotient.exact (congrArg Subtype.val (hL T))
    have h₁ : D'.1.IsDiagramOf D'.2 (L T) := PD.isDiagramOf_iff_represents.2
      ((PD.isDiagramOf_iff_represents.1 hL').of_isIsotopic hT.symm)
    exact hmove ((Checks.CodeMoves.orientedReidemeisterEquivalent_iff_equivalent
      (Y := ⟨D T, o T⟩) h₁ (hD T)).2 (.refl _))
  · exact ((hP ⟨D T, o T⟩ _ (L T) (hD T)).trans (congrArg P (hL T))).symm

end Published2.Links.HomflyPolynomial
