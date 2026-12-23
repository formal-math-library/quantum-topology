import Canon.Lemmas.KhovanovRozansky.LinkCube
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.Iso
import Canon.KhovanovRozansky.LinkHomology
import Canon.KhovanovRozansky.LinkResolution
import Canon.Diagram.Circle

/-!
# The cube of resolutions read in the Khovanov cube of the mirror image

The complex of Khovanov and Rozansky of an oriented link diagram `D`, marked once on every arc
between two crossings, is compared with the Khovanov cube of the mirror image of `D`.  This file
is the dictionary between the two: the marks are the arcs through the crossings
(`KhovanovRozansky.markEdge`), and at every crossing

* the four marks `x₁`, `x₂`, `x₃`, `x₄` lie on the circles of a state of the mirror image as the
  resolution of the crossing prescribes (`KhovanovRozansky.circleOf_markEdge_crossingMarks`);
* on a planar code the arcs carry checkerboard signs with `η x₁ = η x₄ = -η x₂ = -η x₃`
  (`KhovanovRozansky.exists_checkerboard_sign`);
* the arcs at the ends `0` and `2` are those of `x₁`, `x₃` or of `x₂`, `x₄`
  (`KhovanovRozansky.edgeOf_zero_two_eq`);
* the crossing is positive for Khovanov and Rozansky exactly when it is a positive crossing of
  the mirror image (`KhovanovRozansky.isPositive_iff_sign_mirror`).
-/

namespace KhovanovRozansky

open complex

variable (D : Diagram.PD) (o : D.Orientation)

/-- The arc of the mirror image on which a mark of the minimal marking lies. -/
def markEdge :
    (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o) → D.mirror.Edge
  | Sum.inl p => p.elim Fin.elim0 Fin.elim0
  | Sum.inr (Sum.inl ⟨⟨Sum.inl d, _⟩, _⟩) => D.mirror.edgeOf d
  | Sum.inr (Sum.inl ⟨⟨Sum.inr p, _⟩, _⟩) => p.elim Fin.elim0 Fin.elim0
  | Sum.inr (Sum.inr ⟨_, r⟩) => r.elim0

/-- The mark of the minimal marking on the segment that starts at a dart lies on the arc of that
dart. -/
theorem markEdge_arcMark (d : D.Dart)
    (h : (linkOrientation D o).out (Sum.inl d) = true)
    (r : Fin ((Marking.minimal (TangleB.PD.ofLinkCode D)).marks (Sum.inl d))) :
    markEdge D o ((Marking.minimal (TangleB.PD.ofLinkCode D)).arcMark (linkOrientation D o)
      ⟨Sum.inl d, h⟩ r) = D.mirror.edgeOf d :=
  rfl

/-- The marks on a segment of a link diagram with the minimal marking are the marks in its
interior. -/
theorem exists_eq_arcMark_of_mem_arcMarks
    (e : {d : (TangleB.PD.ofLinkCode D).Dart // (linkOrientation D o).out d = true})
    (x : (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o))
    (hx : x ∈ (Marking.minimal (TangleB.PD.ofLinkCode D)).arcMarks (linkOrientation D o) e) :
    ∃ r, x = (Marking.minimal (TangleB.PD.ofLinkCode D)).arcMark (linkOrientation D o) e r := by
  obtain ⟨d | p, h⟩ := e
  · unfold Marking.arcMarks at hx
    have hx' : x ∈ List.ofFn ((Marking.minimal (TangleB.PD.ofLinkCode D)).arcMark
        (linkOrientation D o) ⟨Sum.inl d, h⟩) := by simpa using hx
    obtain ⟨r, hr⟩ := (List.mem_ofFn' _ _).1 hx'
    exact ⟨r, hr.symm⟩
  · exact p.elim (fun i => i.elim0) fun i => i.elim0

/-- The two ends of an arc lie on the same arc of the mirror image. -/
theorem mirror_edgeOf_edge (d : D.Dart) : D.mirror.edgeOf (D.edge d) = D.mirror.edgeOf d :=
  congrArg Sum.inl (Quotient.sound ((D.mirror.edgeSetoid_iff _ _).2 (Or.inr (D.edge_edge d).symm)))

/-- The mark next to an end at a crossing lies on the arc of that end. -/
theorem markEdge_nearMark (c : D.Crossing) (i : ZMod 4) :
    markEdge D o ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
      (Sum.inl (c, i))) = D.mirror.edgeOf (c, i) := by
  unfold Marking.nearMark
  split_ifs with h
  · obtain ⟨r, hr⟩ := exists_eq_arcMark_of_mem_arcMarks D o _ _
      (List.head_mem ((Marking.minimal (TangleB.PD.ofLinkCode D)).arcMarks_ne_nil
        (linkOrientation D o) ⟨Sum.inl (c, i), h⟩))
    unfold Marking.firstMark
    rw [hr]
    exact markEdge_arcMark D o (c, i) h r
  · obtain ⟨r, hr⟩ := exists_eq_arcMark_of_mem_arcMarks D o _ _
      (List.getLast_mem ((Marking.minimal (TangleB.PD.ofLinkCode D)).arcMarks_ne_nil
        (linkOrientation D o) ⟨(TangleB.PD.ofLinkCode D).edge (Sum.inl (c, i)),
          by rw [(linkOrientation D o).out_edge]; simpa using h⟩))
    unfold Marking.lastMark
    rw [hr]
    exact (markEdge_arcMark D o (D.edge (c, i)) _ r).trans (mirror_edgeOf_edge D (c, i))

/-- Every mark lies on an arc through a crossing. -/
theorem exists_markEdge_eq_edgeOf
    (x : (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) :
    ∃ d : D.mirror.Dart, markEdge D o x = D.mirror.edgeOf d := by
  rcases x with p | ⟨⟨d | p, h⟩, r⟩ | ⟨l, r⟩
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact ⟨d, rfl⟩
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact r.elim0

/-- Different marks lie on different arcs. -/
theorem markEdge_injective : Function.Injective (markEdge D o) := by
  intro x y hxy
  rcases x with p | ⟨⟨d | p, h⟩, r⟩ | ⟨l, r⟩
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · rcases y with p | ⟨⟨d' | p, h'⟩, r'⟩ | ⟨l, r'⟩
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · have hdd : d' = d ∨ d' = D.edge d :=
        Quotient.exact (Sum.inl_injective (hxy : D.mirror.edgeOf d = D.mirror.edgeOf d'))
      rcases hdd with rfl | rfl
      · have hle : ∀ z, (Marking.minimal (TangleB.PD.ofLinkCode D)).marks z ≤ 1 := by
          intro z
          unfold Marking.minimal
          dsimp only
          split_ifs <;> omega
        have h1 := lt_of_lt_of_le r.2 (hle _)
        have h2 := lt_of_lt_of_le r'.2 (hle _)
        have hr : r = r' := Fin.ext (by omega)
        rw [hr]
      · exfalso
        have h2 : o.out (D.edge d) = true := h'
        have h1 : o.out d = true := h
        rw [o.out_edge, h1] at h2
        exact Bool.false_ne_true h2
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · exact r'.elim0
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact r.elim0

/-- At a crossing smoothed so that an end is joined to the next one counterclockwise, this end
and the next lie on one circle, and so do the two other ends. -/
theorem dartCircle_of_isOver_eq (P : Diagram.PD) (s : P.State) (c : P.Crossing) (j : ZMod 4)
    (h : P.isOver (c, j) = s c) :
    P.dartCircle s (c, j + 1) = P.dartCircle s (c, j) ∧
      P.dartCircle s (c, j + 3) = P.dartCircle s (c, j + 2) := by
  have h2 : P.isOver (c, j + 2) = s c := by
    have e : j + 2 = j + 1 + 1 := by ring
    rw [e, P.isOver_rot, P.isOver_rot, Bool.not_not, h]
  have e1 : P.smooth s (c, j) = (c, j + 1) := if_pos h
  have e2 : P.smooth s (c, j + 2) = (c, j + 3) :=
    (if_pos h2).trans (congrArg (Prod.mk c) (by ring))
  have k1 := P.dartCircle_smooth s (c, j)
  have k2 := P.dartCircle_smooth s (c, j + 2)
  rw [e1] at k1
  rw [e2] at k2
  exact ⟨k1, k2⟩

/-- At a crossing smoothed so that an end is joined to the next one clockwise, the end after it
and the opposite end lie on one circle, and so do this end and the one before it. -/
theorem dartCircle_of_isOver_ne (P : Diagram.PD) (s : P.State) (c : P.Crossing) (j : ZMod 4)
    (h : P.isOver (c, j) ≠ s c) :
    P.dartCircle s (c, j + 1) = P.dartCircle s (c, j + 2) ∧
      P.dartCircle s (c, j) = P.dartCircle s (c, j + 3) := by
  have h1 : P.isOver (c, j + 1) = s c := by
    rw [P.isOver_rot]
    revert h
    cases P.isOver (c, j) <;> cases s c <;> simp
  have h3 : P.isOver (c, j + 3) = s c := by
    have e : j + 3 = j + 1 + 1 + 1 := by ring
    rw [e, P.isOver_rot, P.isOver_rot, Bool.not_not, h1]
  have e1 : P.smooth s (c, j + 1) = (c, j + 2) :=
    (if_pos h1).trans (congrArg (Prod.mk c) (by ring))
  have e3 : P.smooth s (c, j + 3) = (c, j) :=
    (if_pos h3).trans (congrArg (Prod.mk c) (by
      have : ∀ i : ZMod 4, i + 3 + 1 = i := by decide
      exact this j))
  have k1 := P.dartCircle_smooth s (c, j + 1)
  have k3 := P.dartCircle_smooth s (c, j + 3)
  rw [e1] at k1
  rw [e3] at k3
  exact ⟨k1.symm, k3⟩

/-- A crossing is positive in the convention of Khovanov and Rozansky exactly when, in the
mirror image, the strand that leaves at the first outgoing end passes in front. -/
theorem isPositive_eq_mirror_isOver (c : D.Crossing) :
    isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c
      = D.mirror.isOver (c, outIndex (linkOrientation D o) c) := by
  show (!(decide (outIndex (linkOrientation D o) c = 1 ∨ outIndex (linkOrientation D o) c = 3)
    == D.oddOver c)) = !D.isOver (c, outIndex (linkOrientation D o) c)
  rw [D.isOver_eq]

/-- Circles at a crossing.  In the state `s` of the mirror image, the crossing `c` is
smoothed along the orientation exactly when `s c` is not the Khovanov–Rozansky sign of `c`:
then the marks `x₁`, `x₄` lie on one circle and `x₂`, `x₃` on one circle; otherwise `x₁`, `x₂`
lie on one circle and `x₃`, `x₄` on one circle. -/
theorem circleOf_markEdge_crossingMarks (s : D.mirror.State) (c : D.Crossing) :
    (((isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) = true →
      D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1)
        = D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.1) ∧
      D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.1)
        = D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.2)) ∧
    ((isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) = false →
      D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1)
        = D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.2) ∧
      D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.1)
        = D.mirror.circleOf s (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.1))) := by
  simp only [crossingMarks, markEdge_nearMark, Diagram.PD.circleOf_edgeOf,
    isPositive_eq_mirror_isOver]
  constructor
  · intro h
    exact dartCircle_of_isOver_eq D.mirror s c _ (by simpa using h)
  · intro h
    exact dartCircle_of_isOver_ne D.mirror s c _ (by simpa using h)

/-- The first outgoing end at a crossing of a link diagram, in the two notations. -/
theorem outIndex_linkOrientation (c : D.Crossing) :
    outIndex (linkOrientation D o) c = linkOutIndex D o c :=
  rfl

/-- Checkerboard signs.  On a planar code there are signs `η = ±1` on the arcs with
`η x₁ = η x₄ = -η x₂ = -η x₃` at every crossing. -/
theorem exists_checkerboard_sign (hD : D.IsPlanar) :
    ∃ η : D.mirror.Edge → ℚ, (∀ e, η e * η e = 1) ∧ ∀ c : D.Crossing,
      η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.2)
        = η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1) ∧
      η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.1)
        = -η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1) ∧
      η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.1)
        = -η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1) := by
  obtain ⟨χ, h1, h2⟩ := hD.exists_checkerboard
  have hrot : ∀ (c : D.Crossing) (i : ZMod 4), χ (c, i + 1) = !χ (c, i) := fun c i =>
    D.checkerboard_rot h1 h2 (c, i)
  obtain ⟨f, hf⟩ : ∃ f : D.Dart → ℚ, ∀ d, f d = if χ d = o.out d then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hfedge : ∀ d : D.Dart, f d = f (D.edge d) := by
    intro d
    rw [hf (D.edge d), h2 d, o.out_edge d, hf]
    cases χ d <;> cases o.out d <;> simp
  have hsq : ∀ d : D.Dart, f d * f d = 1 := by
    intro d
    rw [hf]
    split_ifs <;> norm_num
  have hfe : ∀ d d' : D.Dart, D.mirror.edgeSetoid d d' → f d = f d' := by
    intro d d' hdd
    rcases (D.mirror.edgeSetoid_iff d d').1 hdd with rfl | rfl
    · rfl
    · exact hfedge d
  refine ⟨Sum.elim (Quotient.lift f hfe) fun _ => 1, ?_, fun c => ?_⟩
  · rintro (q | l)
    · induction q using Quotient.inductionOn with
      | _ d => exact hsq d
    · show (1 : ℚ) * 1 = 1
      norm_num
  · simp only [crossingMarks, markEdge_nearMark, outIndex_linkOrientation]
    show f (c, linkOutIndex D o c + 2) = f (c, linkOutIndex D o c + 1) ∧
      f (c, linkOutIndex D o c) = -f (c, linkOutIndex D o c + 1) ∧
      f (c, linkOutIndex D o c + 3) = -f (c, linkOutIndex D o c + 1)
    have hj0 : o.out (c, linkOutIndex D o c) = true :=
      (out_iff_linkOutIndex D o c _).2 (Or.inr rfl)
    have hj1 : o.out (c, linkOutIndex D o c + 1) = true :=
      (out_iff_linkOutIndex D o c _).2 (Or.inl rfl)
    have hj2 : o.out (c, linkOutIndex D o c + 2) = false :=
      (out_eq_false_iff_linkOutIndex D o c _).2 (Or.inl rfl)
    have hj3 : o.out (c, linkOutIndex D o c + 3) = false :=
      (out_eq_false_iff_linkOutIndex D o c _).2 (Or.inr rfl)
    have k1 := hrot c (linkOutIndex D o c)
    have k2 := hrot c (linkOutIndex D o c + 1)
    have k3 := hrot c (linkOutIndex D o c + 2)
    have e2 : linkOutIndex D o c + 1 + 1 = linkOutIndex D o c + 2 := by ring
    have e3 : linkOutIndex D o c + 2 + 1 = linkOutIndex D o c + 3 := by ring
    rw [e2] at k2
    rw [e3] at k3
    rw [hf, hf, hf, hf, hj0, hj1, hj2, hj3, k3, k2, k1]
    cases χ (c, linkOutIndex D o c) <;> simp

/-- The two arcs that the Khovanov cube marks at a crossing, those of the ends `0` and `2`,
are the arcs of `x₁` and `x₃`, or of `x₂` and `x₄`, in one of the two orders. -/
theorem edgeOf_zero_two_eq (c : D.Crossing) :
    ∃ y y' : (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o),
      D.mirror.edgeOf (c, 0) = markEdge D o y ∧ D.mirror.edgeOf (c, 2) = markEdge D o y' ∧
      ((y = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).1 ∧
          y' = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).2.2.1) ∨
        (y = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).2.2.1 ∧
          y' = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).1) ∨
        (y = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).2.1 ∧
          y' = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).2.2.2) ∨
        (y = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).2.2.2 ∧
          y' = (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) c).2.1)) := by
  have hj : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  simp only [crossingMarks]
  rcases hj (outIndex (linkOrientation D o) c) with h | h | h | h
  · refine ⟨_, _, ?_, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · rw [markEdge_nearMark, h]
    · rw [markEdge_nearMark, h]
      rfl
  · refine ⟨_, _, ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [markEdge_nearMark, h]
      rfl
    · rw [markEdge_nearMark, h]
      rfl
  · refine ⟨_, _, ?_, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · rw [markEdge_nearMark, h]
      rfl
    · rw [markEdge_nearMark, h]
  · refine ⟨_, _, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · rw [markEdge_nearMark, h]
      rfl
    · rw [markEdge_nearMark, h]
      rfl

/-- Signs.  The crossings that are positive in the convention of Khovanov and Rozansky are
the positive crossings of the mirror image, with the same directions of the strands. -/
theorem isPositive_iff_sign_mirror (c : D.Crossing) :
    isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true ↔
      D.mirror.sign ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ c = 1 := by
  rw [isPositive_eq_mirror_isOver, outIndex_linkOrientation,
    D.mirror_sign o ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ rfl c]
  show (!D.isOver (c, linkOutIndex D o c)) = true ↔ -D.sign o c = 1
  rw [D.isOver_eq]
  unfold linkOutIndex Diagram.PD.sign
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases D.oddOver c <;> simp <;> decide

/-- The degree of a term of the complex of a crossing: `0` and `1` for the two terms of a
positive crossing, `-1` and `0` for those of a negative crossing. -/
theorem crossingCube_deg (c : D.Crossing) (b : Bool) :
    (crossingCube 2 (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _) c).2.deg b
      = (bif b then 1 else 0)
        - (bif isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c then 0 else 1) := by
  refine (crossingSplitting_deg _ _ _ _ _ _ _).trans ?_
  cases b <;> cases isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c <;> rfl

end KhovanovRozansky
