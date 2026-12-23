/-
The links of reduced Montesinos diagrams.
-/
import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Diagram.MontesinosDiagram
import Canon.Lemmas.Links2.Proofs.Montesinos.RationalWord
import Canon.Lemmas.Links3.Proofs.Knot.MontesinosLength
import Canon.Lemmas.FurtherProofs.Slope.Proofs.MontesinosReduced

/-!
# The links of reduced Montesinos diagrams

In a reduced Montesinos diagram the crossings of a band may lie on either side of what is inside the
band.  A half turn of the plane takes a crossing on the left of a tangle to one on its right, and
one at the bottom to one on top; up to isotopy a rational tangle does not change under half turns.
So each side gives the rational tangle of the slope, and the diagram is one of the Montesinos link
of its slopes.

## Main results

* `FurtherTheory.IsReducedMontesinos.exists_isDiagramOfSphere_iff`: a reduced Montesinos diagram
  with slopes `r` is a diagram of the Montesinos link with slopes `r`, and of no other link.
* `FurtherTheory.exists_isReducedMontesinos_iff`: the links with such diagrams are the Montesinos
  links made of at least three tangles.
* `FurtherTheory.IsReducedMontesinos.exists_isAdmissibleMontesinos`: every reduced diagram can be
  made admissible.
-/

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram
open scoped Manifold

namespace FurtherTheory

open Diagram Published2.Links.TangleWord

variable {U V : UnorientedVirtualTangleDiagram 4} {T : TangleB.PD 2 2} {v : ℤ × ℤ} {p q : ℤ}

/-! ### Turned codes -/

/-- The code `U` is drawn by a word of the rational tangle of the pair `v`. -/
def IsDrawn (v : ℤ × ℤ) (U : UnorientedVirtualTangleDiagram 4) : Prop :=
  ∃ A, DrawsTangle U A ∧ IsRational v A

theorem IsDrawn.of_isIso (h : IsDrawn v U) (hi : U.IsIso V) : IsDrawn v V :=
  let ⟨A, hA, hr⟩ := h
  ⟨A, (drawsTangle_iff_isIso hA).2 hi, hr⟩

theorem IsDrawn.neg (h : IsDrawn v U) : IsDrawn (-v) U :=
  let ⟨A, hA, hr⟩ := h
  ⟨A, hA, hr.neg⟩

/-- The pair of a tangle after `k` quarter turns, up to sign. -/
def turnPair (k : Fin 4) (v : ℤ × ℤ) : ℤ × ℤ := if k = 0 ∨ k = 2 then v else (v.2, -v.1)

/-- Two turns after each other. -/
theorem isIso_turn_turn (U : UnorientedVirtualTangleDiagram 4) (i j : Fin 4) :
    ((U.renumberEnds (Equiv.addRight i)).renumberEnds (Equiv.addRight j)).IsIso
      (U.renumberEnds (Equiv.addRight (i + j))) := by
  have h := isIso_renumberEnds_renumberEnds U (Equiv.addRight i) (Equiv.addRight j)
  rwa [show (Equiv.addRight i).trans (Equiv.addRight j) = Equiv.addRight (i + j) from
    Equiv.ext fun k => add_assoc k i j] at h

/-- No turn. -/
theorem isIso_turn_zero (U : UnorientedVirtualTangleDiagram 4) :
    (U.renumberEnds (Equiv.addRight 0)).IsIso U := by
  rw [show Equiv.addRight (0 : Fin 4) = Equiv.refl _ from Equiv.ext fun k => add_zero k]
  exact isIso_renumberEnds_refl U

/-- A turned code is drawn by a word of the turned pair. -/
theorem IsDrawn.turn (h : IsDrawn v U) (k : Fin 4) :
    IsDrawn (turnPair k v) (U.renumberEnds (Equiv.addRight k)) := by
  have one : ∀ {v U}, IsDrawn v U →
      IsDrawn (v.2, -v.1) (U.renumberEnds (Equiv.addRight (1 : Fin 4))) :=
    fun ⟨_, hA, hr⟩ => ⟨_, hA.turnWord, hr.turnWord⟩
  have two := (one (one h)).neg.of_isIso (isIso_turn_turn U 1 1)
  have three := (one (one (one h))).neg.of_isIso
    (((isIso_turn_turn U 1 1).renumberEnds _).trans (isIso_turn_turn U 2 1))
  fin_cases k
  · exact h.of_isIso (isIso_turn_zero U).symm
  · exact one h
  · simpa [turnPair] using two
  · simpa [turnPair] using three

/-- A crossing of a code that stands on the right after `k` quarter turns. -/
theorem IsDrawn.crossing (h : IsDrawn v U) (k : Fin 4) (pos : Bool)
    (hi : ((U.renumberEnds (Equiv.addRight k)).sum (singleCrossing pos)).IsIso
      (V.renumberEnds (Equiv.addRight k))) :
    IsDrawn (turnPair k ((turnPair k v).1,
      (turnPair k v).2 + (if pos then 1 else -1) * (turnPair k v).1)) V := by
  obtain ⟨A, hA, hr⟩ := h.turn k
  have h₁ : IsDrawn ((turnPair k v).1,
      (turnPair k v).2 + (if pos then 1 else -1) * (turnPair k v).1)
      (V.renumberEnds (Equiv.addRight k)) := by
    refine IsDrawn.of_isIso ⟨_, hA.addWord (drawsTangle_singleCrossing pos), ?_⟩ hi
    have := (IsRational.addWord_crossing (q := (turnPair k v).1) (p := (turnPair k v).2) hr hA.1
      (!pos)).1
    cases pos <;> simpa [sub_eq_add_neg] using this
  have e : ∀ (k : Fin 4) w, turnPair (-k) w = turnPair k w := fun k w => by fin_cases k <;> rfl
  refine (e k _ ▸ h₁.turn (-k)).of_isIso ((isIso_turn_turn V k (-k)).trans ?_)
  rw [add_neg_cancel]
  exact isIso_turn_zero V

/-- A crossing at the right or at the left of a rational tangle adds one to the fraction or takes
one away. -/
theorem IsDrawn.horizontal (h : IsDrawn (q, p) T.toUnoriented) (s pos : Bool) :
    IsDrawn (q, p + (if pos then 1 else -1) * q)
      ((if s then hTwist else leftTwist) pos T).toUnoriented := by
  cases s
  · exact h.crossing 2 pos (isIso_sum_singleCrossing_addCrossing T (fun i => 3 - i) (by decide)
      (by decide) endSW endNW 1 0 pos _ pos (!pos) (Equiv.addRight 2).symm 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by cases pos <;> decide))
  · exact h.crossing 0 pos (isIso_sum_singleCrossing_addCrossing T (fun i => 3 - i) (by decide)
      (by decide) endNE endSE 3 2 pos _ pos pos (Equiv.addRight 0).symm 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by cases pos <;> decide))

/-- A crossing on top or at the bottom of a rational tangle adds one to the inverse of the fraction
or takes one away. -/
theorem IsDrawn.vertical (h : IsDrawn (q, p) T.toUnoriented) (s pos : Bool) :
    IsDrawn (q + (if pos then 1 else -1) * p, p)
      ((if s then vTwist else bottomTwist) pos T).toUnoriented := by
  cases s
  · have := (h.crossing (V := (bottomTwist pos T).toUnoriented) 1 (!pos)
      (isIso_sum_singleCrossing_addCrossing T (fun i => 1 - i) (by decide) (by decide) endSE endSW
        2 1 pos _ (!pos) false (Equiv.addRight 1).symm 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by cases pos <;> decide))).neg
    cases pos <;> simpa [turnPair, add_comm] using this
  · have := (h.crossing (V := (vTwist pos T).toUnoriented) 3 (!pos)
      (isIso_sum_singleCrossing_addCrossing T (fun i => 1 - i) (by decide) (by decide) endNW endNE
        0 3 pos _ (!pos) true (Equiv.addRight 3).symm 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by cases pos <;> decide))).neg
    cases pos <;> simpa [turnPair, add_comm] using this

private theorem iterate_band {f : Bool → TangleB.PD 2 2 → TangleB.PD 2 2} {g : ℤ → ℤ × ℤ}
    (hf : ∀ (k : ℤ) (pos : Bool) {T : TangleB.PD 2 2}, IsDrawn (g k) T.toUnoriented →
      IsDrawn (g (k + if pos then 1 else -1)) (f pos T).toUnoriented)
    (h : IsDrawn (g 0) T.toUnoriented) (a : ℤ) :
    IsDrawn (g a) ((f (decide (0 < a)))^[a.natAbs] T).toUnoriented := by
  have key : ∀ (pos : Bool) (n : ℕ),
      IsDrawn (g (n * if pos then 1 else -1)) ((f pos)^[n] T).toUnoriented := fun pos n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_one_mul]
      exact hf _ pos ih
  have e : (a.natAbs : ℤ) * (if decide (0 < a) then 1 else -1) = a := by
    rcases lt_or_ge 0 a with ha | ha
    · simp [ha, abs_of_pos ha]
    · simp [not_lt.2 ha, abs_of_nonpos ha]
  have h' := key (decide (0 < a)) a.natAbs
  rwa [e] at h'

/-- The bands of a continued fraction, each with its crossings on any side, draw the rational tangle
of its value. -/
theorem isDrawn_bandTangle : ∀ (b : Bool) (l : List (ℤ × Bool)),
    IsDrawn (if b then ((fraction (l.map Prod.fst)).2, (fraction (l.map Prod.fst)).1)
      else fraction (l.map Prod.fst)) (bandTangle b l).toUnoriented
  | true, [] => by
    obtain ⟨A, hA, hr⟩ := exists_drawsTangle_rationalTangleAux true []
    exact IsDrawn.of_isIso ⟨A, hA, hr⟩ (isIso_rationalTangleAux_toUnoriented true [])
  | false, [] => by
    obtain ⟨A, hA, hr⟩ := exists_drawsTangle_rationalTangleAux false []
    exact IsDrawn.of_isIso ⟨A, hA, hr⟩ (isIso_rationalTangleAux_toUnoriented false [])
  | true, (a, s) :: l => by
    have ih := isDrawn_bandTangle false l
    have h := iterate_band (f := if s then hTwist else leftTwist)
      (g := fun k => ((fraction (l.map Prod.fst)).1,
        (fraction (l.map Prod.fst)).2 + k * (fraction (l.map Prod.fst)).1))
      (fun k pos T hT => by
        have := hT.horizontal s pos
        rwa [add_assoc, ← add_mul] at this) (by simpa using ih) a
    simpa [bandTangle, fraction, add_comm] using h
  | false, (a, s) :: l => by
    have ih := isDrawn_bandTangle true l
    have h := iterate_band (f := if s then vTwist else bottomTwist)
      (g := fun k => ((fraction (l.map Prod.fst)).2 + k * (fraction (l.map Prod.fst)).1,
        (fraction (l.map Prod.fst)).1))
      (fun k pos T hT => by
        have := hT.vertical s pos
        rwa [add_assoc, ← add_mul] at this) (by simpa using ih) a
    simpa [bandTangle, fraction, add_comm] using h

/-! ### The link of a reduced diagram -/

/-- A row of diagrams of constant-sign continued fractions is drawn by a row of tangle words of
their values. -/
theorem exists_drawsTangle_bandRow {r : List ℚ} {bs : List (List (ℤ × Bool))}
    (h : List.Forall₂ IsConstantSign r bs) : ∃ A, IsRowOf r A ∧
      DrawsTangle ((bs.map (bandTangle true)).foldr tangleSum zeroTangle).toUnoriented A := by
  induction h with
  | nil => exact ⟨_, isRowOf_nil, (drawsTangle_iff_isIso drawsTangle_zero).2
      (isIso_rationalTangleAux_toUnoriented false [])⟩
  | @cons x l _ _ h _ ih =>
    obtain ⟨A, hA, hT⟩ := ih
    obtain ⟨B, hB, hr⟩ := isDrawn_bandTangle true l
    refine ⟨_, hA.cons ⟨hB.1, ?_⟩, (drawsTangle_iff_isIso (hB.addWord hT)).2
      (Published2.Links.TangleSum.isIso_sum_tangleSum (isIso_refl _) (isIso_refl _))⟩
    have hv : HasValue (l.map Prod.fst) x.num x.den := by
      have h₁ : ((fraction (l.map Prod.fst)).1 * x.den : ℚ) =
          (fraction (l.map Prod.fst)).2 * x.num := by
        rw [h.2.2, ← x.mul_den_eq_num]
        ring
      exact_mod_cast h₁
    rcases fraction_eq_or (Rat.isCoprime_num_den x) hv with e | e
    · simpa [e] using hr
    · simpa [e] using hr.neg

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **A reduced Montesinos diagram is a diagram of the Montesinos link of its slopes**, whichever
sides its crossings are on, and of no other link: a link of the 3-sphere has it as a diagram, for
some choice of directions, exactly when it is the Montesinos link with slopes `r`. -/
theorem IsReducedMontesinos.exists_isDiagramOfSphere_iff {P : PD} {r : List ℚ}
    (h : IsReducedMontesinos P r) :
    (∃ o, P.IsDiagramOfSphere o L) ↔ Knot.IsMontesinosLink 0 r L := by
  obtain ⟨bs, hbs, hP⟩ := h.isCyclicSum
  obtain ⟨A, hA, hT⟩ := exists_drawsTangle_bandRow hbs
  have hrep (L₀ : Canon.Link) : P.toUnoriented.Represents L₀ ↔
      (montesinosOfRat 0 r).toUnoriented.Represents L₀ := by
    rw [montesinosOfRat, closedRow_append_zero,
      Published3.Links.MontesinosLength.represents_closedRow_iff
        (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ =>
          Published3.Links.MontesinosLength.hasValue_continuedFraction x)) hA,
      ← Published3.Links.MontesinosLength.represents_numerator_iff hT (isIso_refl _)]
    exact ⟨fun h' => h'.of_isIso hP.isIso_toUnoriented.symm,
      fun h' => h'.of_isIso hP.isIso_toUnoriented⟩
  have hdiag (P' : PD) : (∃ o, P'.IsDiagramOfSphere o L) ↔
      ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L₀.toSphere ∧ P'.toUnoriented.Represents L₀.toPeriodOne := by
    simp only [← PD.exists_isDiagramOf_iff_represents]
    exact ⟨fun ⟨o, L₀, h₀, ho⟩ => ⟨L₀, h₀, o, ho⟩, fun ⟨L₀, h₀, o, ho⟩ => ⟨o, L₀, h₀, ho⟩⟩
  have h3 := h.three_le_length
  rw [Knot.IsMontesinosLink, and_iff_right (List.ne_nil_of_length_pos (by omega)),
    and_iff_right fun x hx => by
      have := h.den_ne_one x hx
      have := x.den_pos
      omega, hdiag, hdiag]
  simp only [hrep]

/-- **The links with reduced Montesinos diagrams** made of `m` tangles are the Montesinos links made
of `m` tangles, if `m` is at least `3`: integers can be moved from one slope to another until the
slopes have one sign or are smaller than `1`. -/
theorem exists_isReducedMontesinos_iff {m : ℕ} :
    (∃ P r, IsReducedMontesinos P r ∧ r.length = m ∧ ∃ o, P.IsDiagramOfSphere o L) ↔
      3 ≤ m ∧ ∃ e r, r.length = m ∧ Knot.IsMontesinosLink e r L := by
  constructor
  · rintro ⟨P, r, h, rfl, ho⟩
    exact ⟨h.three_le_length, 0, r, rfl, h.exists_isDiagramOfSphere_iff.1 ho⟩
  · rintro ⟨hm, e, r, rfl, hL⟩
    obtain ⟨r', hf, hsum, hden, hs⟩ := FurtherProofs.exists_slopes (e := e) hm hL.2.1
    have hlen : r'.length = r.length := by simpa using congrArg List.length hf
    have h := FurtherProofs.isReducedMontesinos_montesinosOfRat (r := r') (by omega)
      (fun x hx => by have := hden x hx; omega) (hs.imp_right (.imp_right And.left))
    exact ⟨_, r', h, hlen, h.exists_isDiagramOfSphere_iff.2
      (FurtherProofs.isMontesinosLink_of_invariants_eq (e' := 0) hL
        (List.ne_nil_of_length_pos (by omega)) hden (by rw [hsum, Int.cast_zero, zero_add])
        (.inl (hf ▸ List.IsRotated.refl _)))⟩

/-! ### Admissible sides -/

/-- The bands `l` with the prescribed sides. -/
def withSides (right : Bool) : Bool → List (ℤ × Bool) → List (ℤ × Bool)
  | _, [] => []
  | true, b :: l => (b.1, right) :: withSides right false l
  | false, b :: l => (b.1, true) :: withSides right true l

theorem map_fst_withSides (right : Bool) :
    ∀ b l, (withSides right b l).map Prod.fst = l.map Prod.fst
  | _, [] => rfl
  | true, b :: l => congrArg (b.1 :: ·) (map_fst_withSides right false l)
  | false, b :: l => congrArg (b.1 :: ·) (map_fst_withSides right true l)

theorem hasAdmissibleSides_withSides (right : Bool) :
    ∀ b l, HasAdmissibleSides right b (withSides right b l)
  | _, [] => trivial
  | true, _ :: l => ⟨rfl, hasAdmissibleSides_withSides right false l⟩
  | false, _ :: l => ⟨rfl, hasAdmissibleSides_withSides right true l⟩

/-- Continued fractions do not see the sides. -/
theorem IsConstantSign.of_map_fst {x : ℚ} {l l' : List (ℤ × Bool)} (h : IsConstantSign x l)
    (e : l'.map Prod.fst = l.map Prod.fst) : IsConstantSign x l' := by
  have key : ∀ l, IsConstantSign x l ↔ (∀ a ∈ (l.map Prod.fst).tail, a ≠ 0) ∧
      (∀ a ∈ l.map Prod.fst, a ≠ 0 → (0 < a ↔ 0 < x)) ∧
        ((fraction (l.map Prod.fst)).1 : ℚ) = x * (fraction (l.map Prod.fst)).2 := fun l => by
    rw [← List.map_tail, List.forall_mem_map, List.forall_mem_map, IsConstantSign]
  rw [key, e]
  exact (key l).1 h

/-- **Every reduced Montesinos diagram can be made admissible**: there is an admissible diagram with
the same slopes, and it is a diagram of the same links. -/
theorem IsReducedMontesinos.exists_isAdmissibleMontesinos {P : PD} {r : List ℚ}
    (h : IsReducedMontesinos P r) : ∃ Q, IsAdmissibleMontesinos Q r ∧
      ∀ {n : ℕ} (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        (∃ o, P.IsDiagramOfSphere o L) ↔ ∃ o, Q.IsDiagramOfSphere o L := by
  obtain ⟨bs, hbs, -⟩ := h.isCyclicSum
  have hs : List.Forall₂ (fun x l => IsConstantSign x l ∧
      (|x| < 1 → HasAdmissibleSides (decide (0 < x)) true l)) r
      (List.zipWith (fun x l => withSides (decide (0 < x)) true l) r bs) := by
    clear h
    induction hbs with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨h.of_map_fst (map_fst_withSides _ _ _),
        fun _ => hasAdmissibleSides_withSides _ _ _⟩ ih
  have hQ : IsAdmissibleMontesinos _ r :=
    { three_le_length := h.three_le_length
      den_ne_one := h.den_ne_one
      slopes := h.slopes
      isCyclicSum := ⟨_, hs.imp fun _ _ => And.left, PD.Iso.refl _⟩
      hasAdmissibleSides := ⟨_, hs, PD.Iso.refl _⟩ }
  exact ⟨_, hQ, fun L => h.exists_isDiagramOfSphere_iff.trans
    hQ.toIsReducedMontesinos.exists_isDiagramOfSphere_iff.symm⟩

end FurtherTheory
