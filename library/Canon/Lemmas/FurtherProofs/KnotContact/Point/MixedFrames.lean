/-
Coordinates for the discs of a thin knot and a point of its axis, in both directions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Reversed

/-!
# Coordinates for mixed discs in both directions

A disc with a chord from a thin knot to the origin on top is a disc backwards, with a chord from the
origin on top.  The covectors of its chords make half a turn.  There are framed chords for these
coordinates, too, so that the words of discs in both directions follow from one theorem.

## Main results

* `KnotContact.Thin.AxisKnot.IsThin.isFramedBy`: the framed chords of a thin knot.
* `KnotContact.Thin.AxisKnot.IsThin.exists_isFramedBy_reverse`: those for the opposite direction.
* `KnotContact.Thin.AxisKnot.IsThin.reverse_name`,
  `KnotContact.Thin.AxisKnot.IsThin.reverse_axisName`: the chords backwards.
-/

open Filter Set Topology Braid
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n m q : ℕ} {K : SpaceKnot} {N : ℝ → Space} {Θ : (Fin 3 → ℝ) → ℝ}

/-- The opposite covector has the opposite angle. -/
private theorem HasAngle.neg {θ φ : ℝ} {p : Space} (h : HasAngle θ φ p) :
    HasAngle θ (φ + Real.pi) (-p) := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨s, hs, ?_, ?_⟩
  · rw [inner_neg_right, h1, Real.cos_add_pi, mul_neg]
  · rw [Real.sin_add_pi, mul_neg, ← h2]
    rfl

/-- **Half a turn** of the covector changes its angle by `-π`. -/
theorem angle_add_pi (hN : IsSeifertNormal K N) (hΘ : Continuous Θ)
    (hΘ' : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K N (v 0) (v 1)).2) {e : ℤ}
    (hturn : ∀ v a, Θ (v + turns a) = Θ v + 2 * Real.pi * (e * a 0 - a 1)) {v w : Fin 3 → ℝ}
    (h0 : w 0 = v 0) (h1 : w 1 = v 1 + Real.pi) : Θ w = Θ v - Real.pi := by
  have hv (v : Fin 3 → ℝ) : Θ v = Θ ![v 0, v 1, 0] := by
    rw [← angle_eq_of_continuous hN hΘ hΘ' (v 0) (v 1) (v 2)]
    congr 1
    ext j
    fin_cases j <;> rfl
  have h2 (t : ℝ) : ∃ q : ℤ, Θ ![v 0, v 1 + t + Real.pi, 0] - (Θ ![v 0, v 1 + t, 0] + Real.pi) =
      q * (2 * Real.pi) := by
    have h3 : (torusPoint K N (v 0) (v 1 + t + Real.pi)).2 =
        -(torusPoint K N (v 0) (v 1 + t)).2 := by
      simp only [torusPoint, Real.cos_add_pi, Real.sin_add_pi]
      module
    exact (hΘ' ![v 0, v 1 + t, 0]).neg.exists_int (h3 ▸ hΘ' ![v 0, v 1 + t + Real.pi, 0]) rfl
  choose q hq using h2
  have hc : Continuous q := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have : ((↑) : ℤ → ℝ) ∘ q = fun t =>
        (Θ ![v 0, v 1 + t + Real.pi, 0] - (Θ ![v 0, v 1 + t, 0] + Real.pi)) / (2 * Real.pi) := by
      funext t
      rw [hq, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', Function.comp_apply]
    rw [this]
    refine Continuous.div_const (Continuous.sub (hΘ.comp ?_) ((hΘ.comp ?_).add continuous_const)) _
      <;> refine continuous_pi fun j => ?_ <;> fin_cases j <;> simp <;> fun_prop
  have h3 := hq 0
  have h4 := hq Real.pi
  rw [PreconnectedSpace.constant inferInstance hc (x := Real.pi) (y := 0)] at h4
  have h5 := hturn ![v 0, v 1, 0] ![0, 1, 0]
  have h6 : ![v 0, v 1, 0] + turns ![0, 1, 0] = ![v 0, v 1 + Real.pi + Real.pi, 0] := by
    ext j
    fin_cases j <;> simp [turns]
    ring
  rw [h6] at h5
  rw [add_zero] at h3
  have h7 : (q 0 : ℝ) = -1 := by
    refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
    simp at h5
    linarith
  rw [hv w, hv v, h0, h1]
  rw [h7] at h3
  linarith

/-- The name of a short chord backwards. -/
def SlicedChord.reverse : SlicedChord n m → SlicedChord n m
  | .a s p => .a s ⟨p.1.swap, p.2.symm⟩
  | .b s p => .b s ⟨p.1.swap, p.2.symm⟩
  | x => x

/-- The name of a chord between the knot and the point backwards. -/
def AxisChord.reverse : AxisChord n m → AxisChord n m
  | .toNarrow s i => .fromNarrow s i
  | .toWide s i => .fromWide s i
  | .fromNarrow s i => .toNarrow s i
  | .fromWide s i => .toWide s i

/-- Chords with the same ends are the same. -/
theorem LinkChord.eq_of_ends {p : Space} {c d : LinkChord K p} (h : c.start.1 = d.start.1)
    (h' : c.finish.1 = d.finish.1) : c = d := by
  obtain ⟨h1, h2⟩ := eq_of_ends_eq c.length_pos d.length_pos
    (Compactness.Chord.ofLinkChord c).norm_start (Compactness.Chord.ofLinkChord d).norm_start h h'
  exact LinkChord.ext h1 h2

section Framed

variable {A : AxisKnot n m} {β : Blocks n} {δ b c ε : ℝ} (hA : A.IsThin β q δ b c ε) (hε : 0 < ε)
include hA hε

/-- A short chord begins with the angle at its end, plus a full turn if it goes down. -/
theorem AxisKnot.IsThin.angle_right {x : SlicedChord n m} (hx : ¬ x.IsLong) :
    A.angle (A.framing ((A.name x).toLinkChord 0)).right =
      A.angle (A.framing ((A.name x).toLinkChord 0)).left + 2 * Real.pi * A.down x := by
  have hpure := (A.name x).isPure_toLinkChord (p := 0)
  have h1 := hA.isEndCoordinates.torusPoint_eq _ true hpure.2
  have h2 := hA.isEndCoordinates.torusPoint_eq _ false hpure.1
  rw [← (hA.isChordFraming _).2.2.2 hpure.2] at h1
  rw [← (hA.isChordFraming _).2.2.1 hpure.1] at h2
  obtain ⟨-, k, hk⟩ := eq_of_point_eq hA.isSliced.toIsConfLoop hε
    ((hA.knot_eq _).symm.trans ((congrArg Prod.fst h1).trans (hA.isNaming.finish x)))
  obtain ⟨-, l, hl⟩ := eq_of_point_eq hA.isSliced.toIsConfLoop hε
    ((hA.knot_eq _).symm.trans ((congrArg Prod.fst h2).trans (hA.isNaming.start x)))
  have h3 : (x.startAt (β.strandAt q)).2 = (x.finishAt (β.strandAt q)).2 := by
    rcases x with _ | _ | _ | _
    exacts [rfl, rfl, absurd trivial hx, absurd trivial hx]
  refine (hA.isAxisFraming.right_eq hA.hasAngle hA.isEndCoordinates hA.isChordFraming hpure
    (q := l - k) ?_).trans (congrArg _ ?_)
  · rw [h3] at hl
    push_cast
    linarith
  · rw [AxisKnot.down]
    split_ifs <;> simp

/-- The framed chords of a thin knot round the origin have such coordinates. -/
theorem AxisKnot.IsThin.isFramedBy : A.IsFramedBy A.coord A.framing A.down where
  isEndCoordinates := hA.isEndCoordinates
  isChordFraming := hA.isChordFraming
  left_mem := hA.isAxisFraming.left_mem
  right_mem c hc := (hA.isAxisFraming.right_mem c hc).1
  angle_right _ := hA.angle_right hε

omit hε in
/-- A short chord backwards is a short chord. -/
theorem AxisKnot.IsThin.reverse_name {x : SlicedChord n m} (hx : ¬ x.IsLong) :
    ((A.name x).toLinkChord 0).reverse = (A.name x.reverse).toLinkChord 0 := by
  obtain ⟨h1, h2⟩ : x.reverse.startAt (β.strandAt q) = x.finishAt (β.strandAt q) ∧
      x.reverse.finishAt (β.strandAt q) = x.startAt (β.strandAt q) := by
    rcases x with _ | _ | _ | _
    exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, absurd trivial hx, absurd trivial hx]
  refine LinkChord.eq_of_ends ?_ ?_
  · exact (hA.isNaming.finish x).trans (h1 ▸ (hA.isNaming.start x.reverse).symm)
  · rw [LinkChord.finish_reverse]
    exact (hA.isNaming.start x).trans (h2 ▸ (hA.isNaming.finish x.reverse).symm)

omit hε in
/-- The chords to the origin are those from it backwards. -/
theorem AxisKnot.IsThin.reverse_axisName (x : AxisChord n m) :
    (A.axisName x).reverse = A.axisName x.reverse := by
  have h (x : AxisChord n m) (hx : x.IsTo) : (A.axisName x).reverse = A.axisName x.reverse := by
    have hx' : ¬ x.reverse.IsTo := by
      rcases x with _ | _ | _ | _
      exacts [id, id, hx.elim, hx.elim]
    have hfoot : x.reverse.foot (β.strandAt q) = x.foot (β.strandAt q) := by
      rcases x with _ | _ | _ | _ <;> rfl
    obtain ⟨h1, h2⟩ := hA.isAxisNaming.isToKnot x hx
    obtain ⟨h3, h4⟩ := hA.isAxisNaming.isFromKnot x.reverse hx'
    refine LinkChord.eq_of_ends (h2.trans (hfoot ▸ h4.symm)) ?_
    rw [LinkChord.finish_reverse]
    exact h1.1.1.trans h3.2.1.symm
  by_cases hx : x.IsTo
  · exact h x hx
  · have h1 := h x.reverse (by
      rcases x with _ | _ | _ | _
      exacts [hx trivial, hx trivial, trivial, trivial])
    rw [show x.reverse.reverse = x by rcases x with _ | _ | _ | _ <;> rfl] at h1
    rw [← h1, LinkChord.reverse_reverse]

/-- There are framed chords for the opposite direction. -/
theorem AxisKnot.IsThin.exists_isFramedBy_reverse :
    ∃ F, A.IsFramedBy (reverseCoordinates A.coord) F fun x => -A.down x.reverse := by
  obtain ⟨F, hF⟩ := A.coordinates.exists_isChordFraming hA.isEndCoordinates.reverse
  have hangle := fun v w => angle_add_pi A.coordinates.isSeifertNormal hA.continuous_angle
    hA.hasAngle hA.angle_add_turns (v := v) (w := w)
  have hleft (c : LinkChord A.knot 0) (hc : c.finish ∈ unitConormal A.knot) :
      (F c).left 0 = (A.framing c.reverse).right 0 ∧
        A.angle (F c).left = A.angle (A.framing c.reverse).right - Real.pi := by
    have h1 := (hF c).2.2.2 hc
    rw [reverseCoordinates, Bool.not_true, ← (hA.isChordFraming c.reverse).2.2.1
      (reverseCovector_mem_unitConormal hc), Prod.mk_add_mk, add_zero, Prod.mk.injEq] at h1
    exact ⟨h1.1, hangle _ _ h1.1 h1.2⟩
  have hright (c : LinkChord A.knot 0) (hc : c.start ∈ unitConormal A.knot) :
      (F c).right 0 = (A.framing c.reverse).left 0 ∧
        A.angle (F c).right = A.angle (A.framing c.reverse).left - Real.pi := by
    have h1 := (hF c).2.2.1 hc
    rw [reverseCoordinates, Bool.not_false, ← (hA.isChordFraming c.reverse).2.2.2
      (c.finish_reverse ▸ reverseCovector_mem_unitConormal hc), Prod.mk_add_mk, add_zero,
      Prod.mk.injEq] at h1
    exact ⟨h1.1, hangle _ _ h1.1 h1.2⟩
  refine ⟨F, hA.isEndCoordinates.reverse, hF, fun c hc => ?_, fun c hc => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hleft c hc
    obtain ⟨h3, h4, h5⟩ := hA.isAxisFraming.right_mem c.reverse
      (reverseCovector_mem_unitConormal hc)
    rw [h1, h2]
    exact ⟨h3, by linarith, by linarith⟩
  · rw [(hright c hc).1]
    exact (hA.isAxisFraming.left_mem c.reverse
      (c.finish_reverse ▸ reverseCovector_mem_unitConormal hc)).1
  · have hpure := (A.name x).isPure_toLinkChord (p := 0)
    rw [(hleft _ hpure.2).2, (hright _ hpure.1).2, hA.reverse_name hx, hA.angle_right hε
      (x := x.reverse) (by rcases x with _ | _ | _ | _ <;> exact hx)]
    push_cast
    ring

end Framed

end KnotContact.Thin

end
