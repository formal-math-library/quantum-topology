/-
The drawn diagram of a drawing of a code.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodedRealisationPieces
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Order.Field

/-!
# The drawn diagram of a drawing

The pieces of a drawing, cut close enough to the crossings, and one triangle far to the right for
each loop of the code make an uncoloured drawn diagram.

* `GlFoam.Realisation.IsClose`, `GlFoam.Realisation.exists_isClose`: the cut is close enough.
* `GlFoam.Realisation.drawnDiagram`: the diagram.
-/

open Diagram Diagram.PD Filter Topology

namespace GlFoam.Realisation

variable {P : PD} {path : P.Dart → List (ℝ × ℝ)} (h : P.IsDrawing path) (o : P.Orientation)

/-- The parallelograms of width `ε` meet no edge away from their crossing and no other one. -/
def IsClose (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 / 2 ∧
    (∀ (c : P.Crossing) (w : DrawingVertex path o.out), ¬(IsPassage o w ∧ crossingOf o w = c) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, along h o w s ∉ quad h o ε c) ∧
    ∀ c c' : P.Crossing, c ≠ c' → Disjoint (quad h o ε c) (quad h o ε c')

/-- The position on an edge varies continuously. -/
theorem continuous_along (w : DrawingVertex path o.out) : Continuous (along h o w) := by
  unfold along segPoint
  fun_prop

/-- A small parallelogram lies in a given neighbourhood of its crossing. -/
theorem eventually_quad_subset (c : P.Crossing) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hc : centre h o c ∈ U) : ∀ᶠ ε in 𝓝 (0 : ℝ), quad h o ε c ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU _ hc
  set B := ‖vec h o (passage h o (c, 0))‖ + ‖vec h o (passage h o (c, 1))‖
  have hB : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * B < δ :=
    ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul B)).eventually_lt_const hδ
  refine hB.mono fun ε hε => ?_
  rintro _ ⟨x, y, hxy, rfl⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hε
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  have := abs_nonneg x
  have := abs_nonneg y
  gcongr <;> linarith

/-- There is a cut that is close enough. -/
theorem exists_isClose : ∃ ε, IsClose h o ε := by
  have h₁ : ∀ (c : P.Crossing) (w : DrawingVertex path o.out), ∀ᶠ ε in 𝓝 (0 : ℝ),
      ¬(IsPassage o w ∧ crossingOf o w = c) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, along h o w s ∉ quad h o ε c := by
    intro c w
    by_cases hw : IsPassage o w ∧ crossingOf o w = c
    · exact .of_forall fun ε hn => absurd hw hn
    have hcl : IsClosed (along h o w '' Set.Icc 0 1) :=
      (isCompact_Icc.image (continuous_along h o w)).isClosed
    have hnot : centre h o c ∉ along h o w '' Set.Icc 0 1 := by
      rintro ⟨s, hs, he⟩
      rcases along_eq h o hs ⟨by norm_num, by norm_num⟩ he with
        ⟨rfl, -⟩ | ⟨-, h' | h'⟩ | ⟨-, p, -, -, -, hcr⟩
      · exact hw ⟨isPassage_passage h o _, crossingOf_passage h o _⟩
      · norm_num at h'
      · norm_num at h'
      · exact hw ⟨p, hcr.symm.trans (crossingOf_passage h o _)⟩
    exact (eventually_quad_subset h o c hcl.isOpen_compl hnot).mono
      fun ε hε _ s hs hmem => hε hmem ⟨s, hs, rfl⟩
  have h₂ : ∀ c c' : P.Crossing, ∀ᶠ ε in 𝓝 (0 : ℝ),
      c ≠ c' → Disjoint (quad h o ε c) (quad h o ε c') := by
    intro c c'
    by_cases hcc : c = c'
    · exact .of_forall fun ε hn => absurd hcc hn
    have hne : centre h o c ≠ centre h o c' := by
      intro he
      rcases along_eq h o ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ he with
        ⟨hw, -⟩ | ⟨h' | h', -⟩ | ⟨-, -, -, -, -, hcr⟩
      · exact hcc (by simpa [crossingOf_passage] using congrArg (crossingOf o) hw)
      · norm_num at h'
      · norm_num at h'
      · exact hcc (by simpa [crossingOf_passage] using hcr.symm)
    obtain ⟨U, V, hU, hV, hcU, hcV, hUV⟩ := t2_separation hne
    exact ((eventually_quad_subset h o c hU hcU).and
      (eventually_quad_subset h o c' hV hcV)).mono fun ε hε _ => hUV.mono hε.1 hε.2
  have hall := ((eventually_all.2 fun c => eventually_all.2 (h₁ c)).and
    ((eventually_all.2 fun c => eventually_all.2 (h₂ c)).and
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨ε, hε, hpos⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hε.2.2, fun c w => hε.1 c w, fun c c' => hε.2.1 c c'⟩

/-! ### The segments -/

/-- The segments: the pieces and three for each loop. -/
abbrev Segment : Type :=
  Piece (path := path) o ⊕ Fin P.loops × Fin 3

/-- The corners of the triangles of the loops, to the right of `R`. -/
def corner (R : ℝ) (x : Fin P.loops × Fin 3) : ℝ × ℝ :=
  ![(R + 3 * (x.1 : ℕ), 0), (R + 3 * (x.1 : ℕ) + 1, 0), (R + 3 * (x.1 : ℕ), 1)] x.2

/-- Where a segment starts. -/
noncomputable def segmentStart (ε R : ℝ) : Segment (path := path) o → ℝ × ℝ :=
  Sum.elim (pieceStart h o ε) (corner R)

/-- Where a segment ends. -/
noncomputable def segmentEnd (ε R : ℝ) : Segment (path := path) o → ℝ × ℝ :=
  Sum.elim (pieceEnd h o ε) fun x => corner R (x.1, x.2 + 1)

/-- The segment after a segment. -/
noncomputable def segmentSucc : Segment (path := path) o → Segment (path := path) o :=
  Sum.map (pieceSucc h o) fun x => (x.1, x.2 + 1)

open Classical in
/-- The dart `0` or `1` of the over strand at a crossing. -/
def overDart (c : P.Crossing) : P.Dart :=
  (c, if P.isOver (c, 0) = true then 0 else 1)

/-- The dart after that of the over strand. -/
def underDart (c : P.Crossing) : P.Dart :=
  (c, (overDart c).2 + 1)

/-- The middle pieces of opposite darts are the same. -/
theorem middle_opp (d : P.Dart) :
    (middle h o (P.opp d) : Piece (path := path) o) = middle h o d :=
  Subtype.ext (Prod.ext (passageVertex_opp h o.out_edge o.out_opp d) rfl)

/-- The middle piece of a dart at a crossing is that of its over or of its under strand. -/
theorem middle_cases (c : P.Crossing) (i : ZMod 4) :
    middle h o (c, i) = middle h o (overDart c) ∨
      middle h o (c, i) = middle h o (underDart c) := by
  have key : ∀ b i : ZMod 4, i = b ∨ i = b + 1 ∨ i = b + 2 ∨ i = b + 1 + 2 := by decide
  rcases key (overDart c).2 i with hi | hi | hi | hi <;> subst hi
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl (middle_opp h o (overDart c))
  · exact .inr (middle_opp h o (underDart c))

/-- The middle pieces of two darts agree only on one strand. -/
theorem middle_inj {d d' : P.Dart} (e : middle h o d = middle h o d') :
    d'.1 = d.1 ∧ (d'.2 = d.2 ∨ d'.2 = d.2 + 2) :=
  passageVertex_inj h o.out_edge o.out_opp (congrArg (fun x => x.1.1) e)

/-- The two middle pieces of a crossing differ. -/
theorem middle_over_ne_under (c : P.Crossing) :
    middle h o (overDart c) ≠ middle h o (underDart c) := fun e =>
  passage_ne h o c (overDart c).2 (congrArg (fun x => x.1.1) e)

/-- A middle piece is the middle piece of the over or of the under strand of its crossing. -/
theorem eq_middle_of_middle {x : Piece (path := path) o} (hx : x.1.2 = 1) :
    x = middle h o (overDart (crossingOf o x.1.1)) ∨
      x = middle h o (underDart (crossingOf o x.1.1)) := by
  have hp : IsPassage o x.1.1 := x.2.resolve_left (by rw [hx]; decide)
  have e : x = middle h o (crossingOf o x.1.1, 0) ∨ x = middle h o (crossingOf o x.1.1, 1) := by
    rcases passage_cases h o hp with e | e
    · exact .inl (Subtype.ext (Prod.ext e hx))
    · exact .inr (Subtype.ext (Prod.ext e hx))
  rcases e with e | e
  · exact (middle_cases h o _ 0).imp e.trans e.trans
  · exact (middle_cases h o _ 1).imp e.trans e.trans

/-- The two ends of a middle piece lie at `ε` before and after the crossing. -/
theorem middle_ends (ε : ℝ) (d : P.Dart) :
    pieceStart h o ε (middle h o d) = along h o (passage h o d) (1 / 2 - ε) ∧
      pieceEnd h o ε (middle h o d) = along h o (passage h o d) (1 / 2 + ε) := by
  unfold pieceStart pieceEnd upper lower
  simp [middle, isPassage_passage h o d]

/-- The corners of the parallelogram of a crossing. -/
noncomputable def cornerSet (ε : ℝ) (c : P.Crossing) : Set (ℝ × ℝ) :=
  {pieceStart h o ε (middle h o (overDart c)), pieceEnd h o ε (middle h o (overDart c)),
    pieceStart h o ε (middle h o (underDart c)), pieceEnd h o ε (middle h o (underDart c))}

/-- The corners span a part of the parallelogram. -/
theorem hull_subset_quad {ε : ℝ} (hε : 0 < ε) (c : P.Crossing) :
    convexHull ℝ (cornerSet h o ε c) ⊆ quad h o ε c := by
  refine convexHull_min ?_ (convex_quad h o ε c)
  have hs : ∀ d : P.Dart, d.1 = c → pieceStart h o ε (middle h o d) ∈ quad h o ε c ∧
      pieceEnd h o ε (middle h o d) ∈ quad h o ε c := by
    intro d hd
    rw [(middle_ends h o ε d).1, (middle_ends h o ε d).2]
    constructor <;>
      refine along_mem_quad h o (isPassage_passage h o d) ((crossingOf_passage h o d).trans hd) ?_
    · rw [show (1 : ℝ) / 2 - ε - 1 / 2 = -ε by ring, abs_neg, abs_of_pos hε]
    · rw [show (1 : ℝ) / 2 + ε - 1 / 2 = ε by ring, abs_of_pos hε]
  rintro z (rfl | rfl | rfl | rfl)
  exacts [(hs _ rfl).1, (hs _ rfl).2, (hs _ rfl).1, (hs _ rfl).2]

/-- A number to the left of which all vertices lie. -/
def IsRightBound (R : ℝ) : Prop :=
  ∀ w : DrawingVertex path o.out, (vertexPoint w).1 < R

/-- There is such a number. -/
theorem exists_isRightBound : ∃ R, IsRightBound (path := path) o R := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun w : DrawingVertex path o.out =>
    (vertexPoint w).1).bddAbove
  exact ⟨M + 1, fun w => (hM (Set.mem_range_self w)).trans_lt (lt_add_one M)⟩

/-- The edges lie to the left of the bound. -/
theorem along_lt {R : ℝ} (hR : IsRightBound (path := path) o R) (w : DrawingVertex path o.out)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (along h o w s).1 < R := by
  have h1 := hR w
  have h2 := hR (next h o w)
  show (vertexPoint w).1 + s * ((vertexPoint (next h o w)).1 - (vertexPoint w).1) < R
  rcases hs.2.lt_or_eq with hlt | rfl
  · nlinarith [hs.1]
  · linarith

variable {ε R : ℝ}

/-- The corners of a parallelogram lie to the left of the bound. -/
theorem hull_lt (hε : 0 < ε) (hε' : ε < 1 / 2) (hR : IsRightBound (path := path) o R)
    (c : P.Crossing) {z : ℝ × ℝ} (hz : z ∈ convexHull ℝ (cornerSet h o ε c)) : z.1 < R := by
  refine convexHull_min (t := {z : ℝ × ℝ | z.1 < R}) ?_
    (convex_halfSpace_lt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) R) hz
  have hb : ∀ d, (pieceStart h o ε (middle h o d)).1 < R ∧
      (pieceEnd h o ε (middle h o d)).1 < R := by
    intro d
    have b := lower_lt_upper hε hε' (middle h o d)
    exact ⟨along_lt h o hR _ ⟨b.1, b.2.1.le.trans b.2.2⟩,
      along_lt h o hR _ ⟨b.1.trans b.2.1.le, b.2.2⟩⟩
  rintro z (rfl | rfl | rfl | rfl)
  exacts [(hb _).1, (hb _).2, (hb _).1, (hb _).2]

/-- The triangle of a loop lies in its strip. -/
theorem loop_mem_strip (x : Fin P.loops × Fin 3) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (corner R x) (corner R (x.1, x.2 + 1))) :
    R + 3 * (x.1 : ℕ) ≤ z.1 ∧ z.1 ≤ R + 3 * (x.1 : ℕ) + 1 := by
  have hc : ∀ r, corner R (x.1, r) ∈ {z : ℝ × ℝ |
      R + 3 * (x.1 : ℕ) ≤ z.1 ∧ z.1 ≤ R + 3 * (x.1 : ℕ) + 1} := by
    intro r
    fin_cases r <;> simp [corner]
  rw [segment_eq_image] at hz
  obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := hc x.2
  obtain ⟨h3, h4⟩ := hc (x.1, x.2 + 1).2
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  constructor <;> nlinarith

/-- Two sides of triangles meet at most in a common end. -/
theorem loop_meet {x y : Fin P.loops × Fin 3} (hxy : x ≠ y) :
    segment ℝ (corner R x) (corner R (x.1, x.2 + 1)) ∩
        segment ℝ (corner R y) (corner R (y.1, y.2 + 1)) ⊆
      ({corner R x, corner R (x.1, x.2 + 1)} : Set (ℝ × ℝ)) ∩
        {corner R y, corner R (y.1, y.2 + 1)} := by
  rintro z ⟨hzx, hzy⟩
  have hij : x.1 = y.1 := by
    obtain ⟨h1, h2⟩ := loop_mem_strip x hzx
    obtain ⟨h3, h4⟩ := loop_mem_strip y hzy
    rcases lt_trichotomy (x.1 : ℕ) (y.1 : ℕ) with hl | hl | hl
    · have : ((x.1 : ℕ) : ℝ) + 1 ≤ (y.1 : ℕ) := by exact_mod_cast hl
      linarith
    · exact Fin.ext hl
    · have : ((y.1 : ℕ) : ℝ) + 1 ≤ (x.1 : ℕ) := by exact_mod_cast hl
      linarith
  obtain ⟨i, r⟩ := x
  obtain ⟨j, r'⟩ := y
  obtain rfl : i = j := hij
  rw [segment_eq_image] at hzx hzy
  obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hzx
  obtain ⟨b, ⟨hb, hb'⟩, he⟩ := hzy
  suffices hend : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) by
    refine ⟨?_, ?_⟩
    · rcases hend.1 with e | e <;> simp [e]
    · rw [← he]
      rcases hend.2 with e | e <;> simp [e]
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  fin_cases r <;> fin_cases r' <;> simp [corner] at hxy h1 h2 ⊢ <;> constructor <;>
    first
      | exact .inl (by linarith)
      | exact .inr (by linarith)

/-- Two segments that do not form a crossing meet at most in a common end. -/
theorem segment_meet (hε : 0 < ε) (hε' : ε < 1 / 2) (hR : IsRightBound (path := path) o R)
    {e e' : Segment (path := path) o} (hne : e ≠ e')
    (hc : ∀ c, ¬(.inl (middle h o (overDart c)) = e ∧ .inl (middle h o (underDart c)) = e') ∧
      ¬(.inl (middle h o (overDart c)) = e' ∧ .inl (middle h o (underDart c)) = e)) :
    segment ℝ (segmentStart h o ε R e) (segmentEnd h o ε R e) ∩
        segment ℝ (segmentStart h o ε R e') (segmentEnd h o ε R e') ⊆
      ({segmentStart h o ε R e, segmentEnd h o ε R e} : Set (ℝ × ℝ)) ∩
        {segmentStart h o ε R e', segmentEnd h o ε R e'} := by
  have hpieceLoop : ∀ (x : Piece (path := path) o) (y : Fin P.loops × Fin 3) (z : ℝ × ℝ),
      z ∈ segment ℝ (pieceStart h o ε x) (pieceEnd h o ε x) →
      z ∈ segment ℝ (corner R y) (corner R (y.1, y.2 + 1)) → False := by
    intro x y z hz hz'
    have bx := lower_lt_upper hε hε' x
    obtain ⟨s, hs, rfl⟩ := mem_segment_along h o x.1.1 bx.2.1.le hz
    have h1 := along_lt h o hR x.1.1 ⟨bx.1.trans hs.1, hs.2.trans bx.2.2⟩
    have h2 := (loop_mem_strip y hz').1
    have : (0 : ℝ) ≤ (y.1 : ℕ) := Nat.cast_nonneg _
    linarith
  rcases e with x | x <;> rcases e' with y | y
  · refine piece_meet h o hε hε' (fun e => hne (congrArg _ e)) ?_
    rintro ⟨hx, hy, hcr⟩
    rcases eq_middle_of_middle h o hx with ex | ex <;>
      rcases eq_middle_of_middle h o hy with ey | ey <;> rw [hcr] at ey
    · exact hne (congrArg _ (ex.trans ey.symm))
    · exact (hc _).1 ⟨congrArg _ ex.symm, congrArg _ ey.symm⟩
    · exact (hc _).2 ⟨congrArg _ ey.symm, congrArg _ ex.symm⟩
    · exact hne (congrArg _ (ex.trans ey.symm))
  · rintro z ⟨hz, hz'⟩
    exact (hpieceLoop x y z hz hz').elim
  · rintro z ⟨hz, hz'⟩
    exact (hpieceLoop y x z hz' hz).elim
  · exact loop_meet fun e => hne (congrArg _ e)

/-- A parallelogram meets another segment at most in a common end. -/
theorem quad_segment (hclose : IsClose h o ε) (hR : IsRightBound (path := path) o R)
    (c : P.Crossing) (e : Segment (path := path) o)
    (hover : e ≠ .inl (middle h o (overDart c))) (hunder : e ≠ .inl (middle h o (underDart c))) :
    convexHull ℝ (cornerSet h o ε c) ∩
        segment ℝ (segmentStart h o ε R e) (segmentEnd h o ε R e) ⊆
      cornerSet h o ε c ∩ {segmentStart h o ε R e, segmentEnd h o ε R e} := by
  obtain ⟨hε, hε', hedge, -⟩ := hclose
  rintro z ⟨hz, hze⟩
  rcases e with x | x
  · have bx := lower_lt_upper hε hε' x
    obtain ⟨s, hs, rfl⟩ := mem_segment_along h o x.1.1 bx.2.1.le hze
    have hq := hull_subset_quad h o hε c hz
    by_cases hw : IsPassage o x.1.1 ∧ crossingOf o x.1.1 = c
    · obtain ⟨hw, rfl⟩ := hw
      have habs := abs_le.1 (abs_le_of_along_mem_quad h o hw rfl hq)
      obtain ⟨⟨w, i⟩, hi⟩ := x
      have hmid : ∀ p : ℝ, (p = 1 / 2 - ε ∨ p = 1 / 2 + ε) →
          along h o w p ∈ cornerSet h o ε (crossingOf o w) := by
        intro p hp
        have hdart : ∃ d : P.Dart,
            (d = overDart (crossingOf o w) ∨ d = underDart (crossingOf o w)) ∧
              w = passage h o d := by
          have hm := eq_middle_of_middle h o (x := ⟨(w, 1), .inr hw⟩) rfl
          rcases hm with e | e
          · exact ⟨_, .inl rfl, congrArg (fun y => y.1.1) e⟩
          · exact ⟨_, .inr rfl, congrArg (fun y => y.1.1) e⟩
        obtain ⟨d, hd, rfl⟩ := hdart
        unfold cornerSet
        rcases hp with rfl | rfl
        · rcases hd with e | e <;> rw [← e] <;> simp [(middle_ends h o ε d).1]
        · rcases hd with e | e <;> rw [← e] <;> simp [(middle_ends h o ε d).2]
      simp only [lower, upper, if_pos hw] at hs
      show along h o w s ∈ _ ∩
        ({pieceStart h o ε ⟨(w, i), hi⟩, pieceEnd h o ε ⟨(w, i), hi⟩} : Set (ℝ × ℝ))
      unfold pieceStart pieceEnd lower upper
      simp only [if_pos hw]
      fin_cases i
      · simp at hs ⊢
        obtain rfl : s = 1 / 2 - ε := by linarith
        exact ⟨hmid _ (.inl rfl), .inr (by norm_num)⟩
      · rcases eq_middle_of_middle h o (x := ⟨(w, 1), .inr hw⟩) rfl with e | e
        · exact absurd (congrArg _ e) hover
        · exact absurd (congrArg _ e) hunder
      · simp at hs ⊢
        obtain rfl : s = 1 / 2 + ε := by linarith
        exact ⟨hmid _ (.inr rfl), .inl (by norm_num)⟩
    · exact absurd hq (hedge c x.1.1 hw s ⟨bx.1.trans hs.1, hs.2.trans bx.2.2⟩)
  · have h1 := hull_lt h o hε hε' hR c hz
    have h2 := (loop_mem_strip x hze).1
    have : (0 : ℝ) ≤ (x.1 : ℕ) := Nat.cast_nonneg _
    linarith

/-- Different segments start at different points. -/
theorem segmentStart_injective (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hR : IsRightBound (path := path) o R) : Function.Injective (segmentStart h o ε R) := by
  have hne : ∀ (x : Piece (path := path) o) (y : Fin P.loops × Fin 3),
      pieceStart h o ε x ≠ corner R y := by
    intro x y e
    have bx := lower_lt_upper hε hε' x
    have h1 : (pieceStart h o ε x).1 < R :=
      along_lt h o hR x.1.1 ⟨bx.1, bx.2.1.le.trans bx.2.2⟩
    have h2 := (loop_mem_strip y (left_mem_segment ℝ (corner R y) (corner R (y.1, y.2 + 1)))).1
    have : (0 : ℝ) ≤ (y.1 : ℕ) := Nat.cast_nonneg _
    rw [e] at h1
    linarith
  rintro (x | x) (y | y) e
  · exact congrArg _ (pieceStart_injective h o hε hε' e)
  · exact absurd e (hne x y)
  · exact absurd e.symm (hne y x)
  · obtain ⟨i, r⟩ := x
    obtain ⟨j, r'⟩ := y
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (show corner R (i, r) = corner R (j, r') from e)
    have hcast : ∀ (a b : ℕ), 3 * (a : ℝ) + 1 ≠ 3 * (b : ℝ) := by
      intro a b h3
      have h4 : 3 * a + 1 = 3 * b := by exact_mod_cast h3
      omega
    fin_cases r <;> fin_cases r' <;> simp [corner] at h1 h2 ⊢ <;>
      first
        | exact Fin.ext h1
        | exact absurd (by linarith) (hcast i.1 j.1)
        | exact absurd (by linarith) (hcast j.1 i.1)

/-- A segment ends where the next one starts. -/
theorem segmentStart_succ (ε R : ℝ) (e : Segment (path := path) o) :
    segmentStart h o ε R (segmentSucc h o e) = segmentEnd h o ε R e := by
  rcases e with x | x
  · exact pieceStart_succ h o ε x
  · rfl

/-- The successor of segments is bijective. -/
theorem segmentSucc_bijective : Function.Bijective (segmentSucc h o) :=
  (pieceSucc_bijective h o).sumMap
    ⟨fun x y e => Prod.ext (congrArg Prod.fst e :)
      (add_right_cancel (congrArg Prod.snd e :)),
      fun x => ⟨(x.1, x.2 - 1), by simp⟩⟩

/-- Over and under segments determine the crossing. -/
theorem middle_crossing_injective : Function.Injective (Sum.elim
    (fun c => (.inl (middle h o (overDart c)) : Segment (path := path) o))
    fun c => .inl (middle h o (underDart c))) := by
  have hc : ∀ {d d' : P.Dart}, (.inl (middle h o d) : Segment (path := path) o) =
      .inl (middle h o d') → d'.1 = d.1 := fun e => (middle_inj h o (Sum.inl.inj e)).1
  rintro (a | a) (b | b) e
  · exact congrArg _ (hc e).symm
  · obtain rfl : b = a := hc e
    exact absurd (Sum.inl.inj e) (middle_over_ne_under h o b)
  · obtain rfl : b = a := hc e
    exact absurd (Sum.inl.inj e).symm (middle_over_ne_under h o b)
  · exact congrArg _ (hc e).symm

/-- The vector of a middle piece. -/
theorem middle_vector (ε : ℝ) (d : P.Dart) :
    pieceEnd h o ε (middle h o d) - pieceStart h o ε (middle h o d) =
      (2 * ε) • vec h o (passage h o d) := by
  rw [(middle_ends h o ε d).1, (middle_ends h o ε d).2, along_eq_add h o _ (1 / 2 + ε),
    along_eq_add h o _ (1 / 2 - ε)]
  module

/-- The two middle pieces of a crossing cross inside both. -/
theorem middle_crosses (hε : 0 < ε) (c : P.Crossing) :
    det2 (pieceEnd h o ε (middle h o (overDart c)) - pieceStart h o ε (middle h o (overDart c)))
        (pieceEnd h o ε (middle h o (underDart c)) -
          pieceStart h o ε (middle h o (underDart c))) ≠ 0 ∧
      (openSegment ℝ (pieceStart h o ε (middle h o (overDart c)))
          (pieceEnd h o ε (middle h o (overDart c))) ∩
        openSegment ℝ (pieceStart h o ε (middle h o (underDart c)))
          (pieceEnd h o ε (middle h o (underDart c)))).Nonempty := by
  refine ⟨?_, centre h o c, ?_, ?_⟩
  · rw [middle_vector, middle_vector]
    have hdet : det2 (vec h o (passage h o (overDart c)))
        (vec h o (passage h o (underDart c))) ≠ 0 := by
      have h0 := det2_vec_ne_zero h o c
      have e2 : passage h o (c, 2) = passage h o (c, 0) :=
        passageVertex_opp h o.out_edge o.out_opp (c, 0)
      unfold underDart overDart
      split_ifs
      · simpa only [zero_add] using h0
      · rw [show ((1 : ZMod 4) + 1) = 2 by decide, e2]
        intro h'
        apply h0
        simp only [det2] at h' ⊢
        linarith
    intro h'
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' hdet
    refine hdet ((mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (show (2 * ε) ≠ 0 by positivity)
      (show (2 * ε) ≠ 0 by positivity)))
    linarith
  all_goals
    rw [(middle_ends h o ε _).1, (middle_ends h o ε _).2, openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have hc := along_half h o (isPassage_passage h o (overDart c))
    rw [crossingOf_passage] at hc
    rw [show centre h o c = centre h o (overDart c).1 from rfl, ← hc,
      along_eq_add h o _ (1 / 2 - ε), along_eq_add h o _ (1 / 2 + ε)]
    module
  · have hc := along_half h o (isPassage_passage h o (underDart c))
    rw [crossingOf_passage] at hc
    rw [show centre h o c = centre h o (underDart c).1 from rfl, ← hc,
      along_eq_add h o _ (1 / 2 - ε), along_eq_add h o _ (1 / 2 + ε)]
    module

open Classical in
/-- **The drawn diagram of a drawing**, cut at `ε`, with the loops to the right of `R`. -/
noncomputable def drawnDiagram (hclose : IsClose h o ε)
    (hR : IsRightBound (path := path) o R) : DrawnDiagram where
  numEdges := Fintype.card (Segment (path := path) o)
  tail e := segmentStart h o ε R ((Fintype.equivFin _).symm e)
  head e := segmentEnd h o ε R ((Fintype.equivFin _).symm e)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := by
    generalize (Fintype.equivFin (Segment (path := path) o)).symm e = x
    rcases x with x | ⟨i, r⟩
    · have bx := lower_lt_upper hclose.1 hclose.2.1 x
      intro he
      exact bx.2.1.ne (segPoint_injective (fun hpt => by
        by_cases hp : IsPassage o x.1.1
        · have := vec_passage h o (P.edge (vertexCode x.1.1).1)
          rw [show passage h o (P.edge (vertexCode x.1.1).1) = x.1.1 from
            (eq_passageVertex_of_not_lt h o.out_edge o.out_opp _ hp).symm] at this
          refine h.headI_ne_opp (inDart o.out (P.edge (vertexCode x.1.1).1)) ?_
          have hv : vec h o x.1.1 = 0 := sub_eq_zero.2 hpt.symm
          exact (sub_eq_zero.1 (this.symm.trans hv)).symm
        · have hlt := not_not.1 hp
          refine h.getElem_ne_succ _ _ hlt ?_
          exact (vertexPoint_eq x.1.1 rfl (vertexCode_lt x.1.1)).symm.trans
            (hpt.trans (vertexPoint_vertexNext_of_lt h o.out_edge o.out_opp _ hlt))) he)
    · show corner R (i, r) ≠ corner R (i, r + 1)
      fin_cases r <;> simp [corner]
  existsUnique_next e := by
    refine ⟨Fintype.equivFin _ (segmentSucc h o ((Fintype.equivFin _).symm e)), ?_, ?_⟩
    · simp [segmentStart_succ]
    · intro e' he'
      rw [← segmentStart_succ] at he'
      rw [← segmentStart_injective h o hclose.1 hclose.2.1 hR he', Equiv.apply_symm_apply]
  existsUnique_prev e := by
    obtain ⟨x, hx⟩ := (segmentSucc_bijective h o).2 ((Fintype.equivFin _).symm e)
    refine ⟨Fintype.equivFin _ x, ?_, ?_⟩
    · simp [← segmentStart_succ, hx]
    · intro e' he'
      rw [← segmentStart_succ] at he'
      have := (segmentSucc_bijective h o).1
        ((segmentStart_injective h o hclose.1 hclose.2.1 hR he').trans hx.symm)
      rw [← this, Equiv.apply_symm_apply]
  colour_next _ _ _ := rfl
  numCrossings := P.numCrossings
  overEdge c := Fintype.equivFin _ (.inl (middle h o (overDart c)))
  underEdge c := Fintype.equivFin _ (.inl (middle h o (underDart c)))
  crossing_injective := by
    have := (Fintype.equivFin (Segment (path := path) o)).injective.comp
      (middle_crossing_injective h o)
    rwa [Sum.comp_elim] at this
  crosses c := by
    simp only [Equiv.symm_apply_apply]
    exact middle_crosses h o hclose.1 c
  meet e e' hne hc := segment_meet h o hclose.1 hclose.2.1 hR
    (fun he => hne ((Fintype.equivFin _).symm.injective he)) fun c => by
      simpa only [Equiv.eq_symm_apply] using hc c
  quad_edge c e h1 h2 := by
    simp only [Equiv.symm_apply_apply]
    exact quad_segment h o hclose hR c _ (fun he => h1 (by rw [← he, Equiv.apply_symm_apply]))
      fun he => h2 (by rw [← he, Equiv.apply_symm_apply])
  quad_quad c c' hcc := by
    simp only [Equiv.symm_apply_apply]
    rintro z ⟨hz, hz'⟩
    exact ((hclose.2.2.2 c c' hcc).le_bot
      ⟨hull_subset_quad h o hclose.1 c hz, hull_subset_quad h o hclose.1 c' hz'⟩).elim

end GlFoam.Realisation
