/-
A parallel second move in a standard position in a round disc.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.Logic.QuickDecide

/-!
# A parallel bigon in a standard position

In a round disc two strands run upwards.  Before the move they do not cross; after it they cross
in a lower and in an upper rectangle, the strand from the lower left passing over at both if it is
asked to and under otherwise, with two upright segments between the rectangles.  Each strand is
closed outside the disc by one more point.  The straight strands go along the pieces of the two
ladders, so that the bigon is a convex octagon between them.

* `FoamCat.StandardBigon.disc`: the disc.
* `FoamCat.StandardBigon.bigon`, `FoamCat.StandardBigon.strands`: the two diagrams.
* `FoamCat.StandardBigon.agreeOutside`: they agree outside the disc.
* `FoamCat.StandardBigon.isMoveShape_strands`, `FoamCat.StandardBigon.isMoveShape_bigon`: they
  are two arcs, without crossings and with two.
-/

open GlFoam GlFoam.Witness

namespace FoamCat

namespace StandardBigon

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- The disc of the move. -/
def disc : Set (ℝ × ℝ) := roundDisc (12, 16) 20

/-- The two crossed strands, each closed by a point outside. -/
def bigonPoints : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (24, 12), (24, 20), (0, 32), (-24, 16),
    (24, 0), (0, 12), (0, 20), (24, 32), (48, 16)]

/-- The segment after a segment of the crossed strands. -/
def bigonNext : Fin 10 → Fin 10 := ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5]

/-- The two straight strands, each closed by the same point outside. -/
def strandPoints : Fin 18 → ℤ × ℤ :=
  ![(0, 0), (6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (0, 32), (-24, 16),
    (24, 0), (18, 3), (18, 9), (24, 12), (24, 20), (18, 23), (18, 29), (24, 32), (48, 16)]

/-- The segment after a segment of the straight strands. -/
def strandNext : Fin 18 → Fin 18 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9]

/-- The corners of the lower and of the upper crossing. -/
def bigonCorners : Fin 2 → List (ℤ × ℤ) :=
  ![[(0, 0), (24, 12), (24, 0), (0, 12)], [(24, 20), (0, 32), (0, 20), (24, 32)]]

/-- The segment from the lower left at a crossing. -/
def firstEdge : Fin 2 → Fin 10 := ![0, 2]

/-- The segment from the lower right at a crossing. -/
def secondEdge : Fin 2 → Fin 10 := ![5, 7]

/-- Two segments of the bigon are those of a crossing or pass the criterion for segments. -/
theorem bigon_apart : ∀ e e' : Fin 10, e ≠ e' →
    (∃ c, e = firstEdge c ∧ e' = secondEdge c ∨ e' = firstEdge c ∧ e = secondEdge c) ∨
      Apart (bigonPoints e) (bigonPoints (bigonNext e)) (bigonPoints e')
          (bigonPoints (bigonNext e')) ∨
      Apart (bigonPoints e') (bigonPoints (bigonNext e')) (bigonPoints e)
          (bigonPoints (bigonNext e)) := by
  decide +kernel

/-- The segments away from a crossing pass the criterion for its rectangle. -/
theorem bigon_outside : ∀ (c : Fin 2) (e : Fin 10), e ≠ firstEdge c → e ≠ secondEdge c →
    ∃ t ∈ [((-1 : ℤ), (0 : ℤ), (0 : ℤ)), (1, 0, 24), (0, 1, 12), (0, -1, -20)],
      OutsideBox (bigonCorners c) (bigonPoints e) (bigonPoints (bigonNext e))
        t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- The straight segments are parted by an upright or level line or pass the criterion for
segments. -/
theorem strand_apart : ∀ e e' : Fin 18, e ≠ e' →
    (∃ t ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1)] : List (ℤ × ℤ)),
      ∀ P ∈ [strandPoints e, strandPoints (strandNext e)],
        ∀ R ∈ [strandPoints e', strandPoints (strandNext e')],
          t.1 * P.1 + t.2 * P.2 < t.1 * R.1 + t.2 * R.2) ∨
    Apart (strandPoints e) (strandPoints (strandNext e)) (strandPoints e')
        (strandPoints (strandNext e')) ∨
      Apart (strandPoints e') (strandPoints (strandNext e')) (strandPoints e)
        (strandPoints (strandNext e)) := by
  decide +kernel

/-- The two straight strands, closed outside the disc. -/
noncomputable abbrev strands : DrawnDiagram where
  numEdges := 18
  tail e := intPoint (strandPoints e)
  head e := intPoint (strandPoints (strandNext e))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e
    decide +kernel
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e
    decide +kernel
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective := by decide
  crosses c := c.elim0
  meet e e' h _ := by
    rcases strand_apart e e' h with ⟨t, -, ht⟩ | h' | h'
    · rintro x ⟨hx, hx'⟩
      have real : ∀ {P R : ℤ × ℤ}, t.1 * P.1 + t.2 * P.2 < t.1 * R.1 + t.2 * R.2 →
          (t.1 : ℝ) * (intPoint P).1 + t.2 * (intPoint P).2 <
            t.1 * (intPoint R).1 + t.2 * (intPoint R).2 := fun h => by
        simp only [intPoint]
        exact_mod_cast h
      refine (GlFoam.LadderGeometry.segment_disjoint_of_separated (t.1 : ℝ) t.2
        (real (ht _ ?_ _ ?_)) (real (ht _ ?_ _ ?_)) (real (ht _ ?_ _ ?_)) (real (ht _ ?_ _ ?_))
        hx hx').elim <;> simp
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- The four ends at a crossing of the bigon, whichever strand is on top. -/
theorem corners_eq (pos : Bool) (c : Fin 2) :
    ({intPoint (bigonPoints (bif pos then firstEdge c else secondEdge c)),
      intPoint (bigonPoints (bigonNext (bif pos then firstEdge c else secondEdge c))),
      intPoint (bigonPoints (bif pos then secondEdge c else firstEdge c)),
      intPoint (bigonPoints (bigonNext (bif pos then secondEdge c else firstEdge c)))} :
        Set (ℝ × ℝ)) = intPoint '' {z | z ∈ bigonCorners c} := by
  ext x
  fin_cases c <;> cases pos <;>
    simp [bigonPoints, bigonNext, firstEdge, secondEdge, bigonCorners, eq_comm] <;> tauto

/-- The two strands crossed twice, closed outside the disc: the strand from the lower left passes
over at both crossings exactly if `pos` is true. -/
noncomputable abbrev bigon (pos : Bool) : DrawnDiagram where
  numEdges := 10
  tail e := intPoint (bigonPoints e)
  head e := intPoint (bigonPoints (bigonNext e))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e
    decide +kernel
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e
    decide +kernel
  colour_next _ _ _ := rfl
  numCrossings := 2
  overEdge c := bif pos then firstEdge c else secondEdge c
  underEdge c := bif pos then secondEdge c else firstEdge c
  crossing_injective := by cases pos <;> decide
  crosses c := by
    refine ⟨?_, ![((12 : ℝ), (6 : ℝ)), (12, 26)] c, ?_, ?_⟩
    · cases pos <;> fin_cases c <;>
        simp [det2, intPoint, bigonPoints, bigonNext, firstEdge, secondEdge] <;> norm_num
    all_goals
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      cases pos <;> fin_cases c <;>
        simp [intPoint, bigonPoints, bigonNext, firstEdge, secondEdge] <;> norm_num
  meet e e' h hc := by
    rcases bigon_apart e e' h with ⟨c, h'⟩ | h' | h'
    · obtain ⟨h₁, h₂⟩ := hc c
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases pos <;> simp at h₁ h₂
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c e h₁ h₂ := by
    obtain ⟨t, -, ht⟩ := bigon_outside c e
      (by cases pos <;> simp_all) (by cases pos <;> simp_all)
    rw [corners_eq]
    exact hull_inter_segment_of_outside ht
  quad_quad c c' h := by
    rw [corners_eq, corners_eq]
    have band : ∀ d : Fin 2, ∀ z ∈ convexHull ℝ (intPoint '' {z | z ∈ bigonCorners d}),
        if d = 0 then z.2 ≤ 12 else 20 ≤ z.2 := fun d z hz => by
      fin_cases d
      · refine convexHull_min (t := {z : ℝ × ℝ | z.2 ≤ 12}) ?_
          (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear 12) hz
        rintro _ ⟨w, hw, rfl⟩
        simp [bigonCorners] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp [intPoint]
      · refine convexHull_min (t := {z : ℝ × ℝ | 20 ≤ z.2}) ?_
          (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 20) hz
        rintro _ ⟨w, hw, rfl⟩
        simp [bigonCorners] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp [intPoint] <;> norm_num
    rintro z ⟨hz, hz'⟩
    have b := band c z hz
    have b' := band c' z hz'
    fin_cases c <;> fin_cases c' <;> simp at b b' h <;> linarith

/-- The lower crossing is positive exactly if the strand from the lower left is on top, the upper
one exactly if not. -/
theorem isPositive_bigon (pos : Bool) (c : Fin (bigon pos).numCrossings) :
    (bigon pos).IsPositive c ↔ (c = (0 : Fin 2) ↔ pos = true) := by
  unfold DrawnDiagram.IsPositive
  revert c
  show ∀ c : Fin 2, _
  intro c
  cases pos <;> fin_cases c <;>
    simp [det2, intPoint, bigonPoints, bigonNext, firstEdge, secondEdge] <;> norm_num

/-- The points of the bigon in the disc. -/
theorem bigonPoints_mem (i : Fin 10) : intPoint (bigonPoints i) ∈ disc ↔ i ≠ 4 ∧ i ≠ 9 := by
  fin_cases i <;> simp [disc, roundDisc, intPoint, bigonPoints] <;> norm_num

/-- The points of the straight strands in the disc. -/
theorem strandPoints_mem (i : Fin 18) : intPoint (strandPoints i) ∈ disc ↔ i ≠ 8 ∧ i ≠ 17 := by
  fin_cases i <;> simp [disc, roundDisc, intPoint, strandPoints] <;> norm_num

/-- The segments of the bigon in the disc. -/
theorem inDisc_bigon (pos : Bool) (e : Fin 10) :
    InDisc (bigon pos) disc e ↔ e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) := by
  show intPoint _ ∈ disc ∧ intPoint _ ∈ disc ↔ _
  rw [bigonPoints_mem, bigonPoints_mem]
  revert e
  decide

/-- The segments of the straight strands in the disc. -/
theorem inDisc_strands (e : Fin 18) :
    InDisc strands disc e ↔ e ∉ ([7, 8, 16, 17] : List (Fin 18)) := by
  show intPoint _ ∈ disc ∧ intPoint _ ∈ disc ↔ _
  rw [strandPoints_mem, strandPoints_mem]
  revert e
  decide

/-- The four segments outside stay out of the interior. -/
theorem segment_outside {a b : ℤ × ℤ}
    (h : (a, b) ∈ ([((0, 32), (-24, 16)), ((-24, 16), (0, 0)), ((24, 32), (48, 16)),
      ((48, 16), (24, 0))] : List ((ℤ × ℤ) × (ℤ × ℤ)))) :
    segment ℝ (intPoint a) (intPoint b) ∩ interior disc = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hi⟩ => ?_
  have far : ∀ y, (y.1 - 12) ^ 2 + (y.2 - 16) ^ 2 ≥ (20 : ℝ) ^ 2 → y ∉ interior disc := by
    intro y hy hin
    have hne : y ≠ (12, 16) := fun e => by subst e; norm_num at hy
    -- a point a little further from the centre would still be in the disc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hin
    set S := |y.1 - 12| + |y.2 - 16| + 1
    have hS : 0 < S := by positivity
    set t : ℝ := ε / (2 * S) with ht
    have ht0 : 0 < t := by positivity
    have hmem : (y.1 + t * (y.1 - 12), y.2 + t * (y.2 - 16)) ∈ Metric.ball y ε := by
      have hle : t * (2 * S) = ε := div_mul_cancel₀ _ (by positivity)
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_mul, abs_of_pos ht0]
      constructor <;> nlinarith [abs_nonneg (y.1 - 12), abs_nonneg (y.2 - 16)]
    have := interior_subset (hball hmem)
    simp only [disc, roundDisc, Set.mem_ofPred_eq] at this
    nlinarith [mul_pos ht0 ht0]
  refine far x ?_ hi
  rw [segment_eq_image'] at hx
  obtain ⟨u, ⟨hu₀, hu₁⟩, rfl⟩ := hx
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [intPoint] <;> nlinarith

/-- The bigon fits the disc, its crossings inside. -/
theorem fitsDisc_bigon (pos : Bool) : FitsDisc (bigon pos) disc 0 := by
  refine ⟨Nat.zero_le _, fun (e : Fin 10) => ?_, fun _ h => absurd h (Nat.not_lt_zero _),
    fun (c : Fin 2) _ => ?_⟩
  · by_cases h : InDisc (bigon pos) disc e
    · exact .inl h
    · refine .inr (segment_outside ?_)
      rw [inDisc_bigon] at h
      revert h e
      decide
  · constructor <;> refine (inDisc_bigon pos _).2 ?_ <;> cases pos <;> revert c <;> decide

/-- The straight strands fit the disc. -/
theorem fitsDisc_strands : FitsDisc strands disc 0 := by
  refine ⟨Nat.zero_le _, fun (e : Fin 18) => ?_, fun _ h => absurd h (Nat.not_lt_zero _),
    fun c => c.elim0⟩
  by_cases h : InDisc strands disc e
  · exact .inl h
  · refine .inr (segment_outside ?_)
    rw [inDisc_strands] at h
    revert h e
    decide

/-- The two diagrams agree outside the disc. -/
theorem agreeOutside (pos : Bool) : AgreeOutside strands (bigon pos) disc 0 := by
  refine ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _, ⟨(12, 16), lt_mem_interior (by
    norm_num)⟩, fun _ => rfl, fun _ => rfl, fitsDisc_strands, fitsDisc_bigon pos, ?_,
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have there : ∀ e : Fin 18, e ∈ ([7, 8, 16, 17] : List (Fin 18)) → ∃ f : Fin 10,
      f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧ strandPoints e = bigonPoints f ∧
        strandPoints (strandNext e) = bigonPoints (bigonNext f) := by
    decide
  have back : ∀ f : Fin 10, f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) → ∃ e : Fin 18,
      e ∈ ([7, 8, 16, 17] : List (Fin 18)) ∧ strandPoints e = bigonPoints f ∧
        strandPoints (strandNext e) = bigonPoints (bigonNext f) := by
    decide
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [inDisc_strands, not_not] at he
    obtain ⟨f, hf, h₁, h₂⟩ := there e he
    exact ⟨f, by rwa [inDisc_bigon],
      Prod.ext (congrArg intPoint h₁) (congrArg intPoint h₂)⟩
  · rintro ⟨f, hf, rfl⟩
    rw [inDisc_bigon] at hf
    obtain ⟨e, he, h₁, h₂⟩ := back f hf
    exact ⟨e, by rw [inDisc_strands, not_not]; exact he,
      Prod.ext (congrArg intPoint h₁).symm (congrArg intPoint h₂).symm⟩

/-- The bigon is two arcs that cross each other twice. -/
theorem isMoveShape_bigon (pos : Bool) : IsMoveShape (bigon pos) disc 0 2 2 := by
  have nxt : ∀ e : Fin 10, e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      bigonNext e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
        DiscNeighbours (bigon pos) disc e (bigonNext e) := fun e h h' =>
    ⟨(inDisc_bigon pos e).2 h, (inDisc_bigon pos _).2 h', .inl rfl⟩
  have hent : {e | InDisc (bigon pos) disc e ∧ ∀ e', (bigon pos).head e' = (bigon pos).tail e →
      ¬InDisc (bigon pos) disc e'} = {(0 : Fin 10), 5} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, inDisc_bigon,
      intPoint_injective.eq_iff]
    change Fin 10 at e
    have key : ∀ e : Fin 10, (e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
        ∀ e' : Fin 10, bigonPoints (bigonNext e') = bigonPoints e →
          e' ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10))) ↔ e = 0 ∨ e = 5 := by
      decide +kernel
    exact key e
  have side : ∀ {e f : Fin 10}, SameArc (bigon pos) disc e f → ((e : ℕ) < 5 ↔ (f : ℕ) < 5) := by
    intro e f h
    induction h with
    | refl => rfl
    | @tail x y _ hxy ih =>
      refine ih.trans ?_
      obtain ⟨-, -, hh⟩ := hxy
      simp only [intPoint_injective.eq_iff] at hh
      change Fin 10 at x y
      have key : ∀ x y : Fin 10, (bigonPoints y = bigonPoints (bigonNext x) ∨
          bigonPoints x = bigonPoints (bigonNext y)) → ((x : ℕ) < 5 ↔ (y : ℕ) < 5) := by
        decide +kernel
      exact key x y hh
  refine ⟨rfl, ?_, ?_, fun _ (c : Fin 2) _ h => ?_, fun h => absurd h (by norm_num)⟩
  · rw [hent]
    exact Set.ncard_pair (by simp)
  · intro e he
    rw [inDisc_bigon] at he
    have a₁ := Relation.ReflTransGen.single (nxt 0 (by decide) (by decide))
    have a₂ := a₁.tail (nxt 1 (by decide) (by decide))
    have b₁ := Relation.ReflTransGen.single (nxt 5 (by decide) (by decide))
    have b₂ := b₁.tail (nxt 6 (by decide) (by decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rw [hent]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, .inl rfl, .refl⟩, ⟨_, .inl rfl, a₁⟩, ⟨_, .inl rfl, a₂⟩, ⟨_, .inr rfl, .refl⟩,
      ⟨_, .inr rfl, b₁⟩, ⟨_, .inr rfl, b₂⟩]
  · have := side h
    cases pos <;> fin_cases c <;> simp [firstEdge, secondEdge] at this

/-- The straight strands are two arcs without a crossing. -/
theorem isMoveShape_strands : IsMoveShape strands disc 0 2 0 := by
  have nxt : ∀ e : Fin 18, e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
      strandNext e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
        DiscNeighbours strands disc e (strandNext e) := fun e h h' =>
    ⟨(inDisc_strands e).2 h, (inDisc_strands _).2 h', .inl rfl⟩
  have hent : {e | InDisc strands disc e ∧ ∀ e', strands.head e' = strands.tail e →
      ¬InDisc strands disc e'} = {(0 : Fin 18), 9} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, inDisc_strands,
      intPoint_injective.eq_iff]
    revert e
    decide +kernel
  refine ⟨rfl, ?_, ?_, fun _ c => c.elim0, fun h => absurd h (by norm_num)⟩
  · rw [hent]
    exact Set.ncard_pair (by simp)
  · intro e he
    rw [inDisc_strands] at he
    have a₁ := Relation.ReflTransGen.single (nxt 0 (by decide) (by decide))
    have a₂ := a₁.tail (nxt 1 (by decide) (by decide))
    have a₃ := a₂.tail (nxt 2 (by decide) (by decide))
    have a₄ := a₃.tail (nxt 3 (by decide) (by decide))
    have a₅ := a₄.tail (nxt 4 (by decide) (by decide))
    have a₆ := a₅.tail (nxt 5 (by decide) (by decide))
    have b₁ := Relation.ReflTransGen.single (nxt 9 (by decide) (by decide))
    have b₂ := b₁.tail (nxt 10 (by decide) (by decide))
    have b₃ := b₂.tail (nxt 11 (by decide) (by decide))
    have b₄ := b₃.tail (nxt 12 (by decide) (by decide))
    have b₅ := b₄.tail (nxt 13 (by decide) (by decide))
    have b₆ := b₅.tail (nxt 14 (by decide) (by decide))
    rw [hent]
    fin_cases e <;> first
      | exact ⟨_, .inl rfl, .refl⟩
      | exact ⟨_, .inl rfl, a₁⟩
      | exact ⟨_, .inl rfl, a₂⟩
      | exact ⟨_, .inl rfl, a₃⟩
      | exact ⟨_, .inl rfl, a₄⟩
      | exact ⟨_, .inl rfl, a₅⟩
      | exact ⟨_, .inl rfl, a₆⟩
      | exact ⟨_, .inr rfl, .refl⟩
      | exact ⟨_, .inr rfl, b₁⟩
      | exact ⟨_, .inr rfl, b₂⟩
      | exact ⟨_, .inr rfl, b₃⟩
      | exact ⟨_, .inr rfl, b₄⟩
      | exact ⟨_, .inr rfl, b₅⟩
      | exact ⟨_, .inr rfl, b₆⟩
      | simp at he

end StandardBigon

end FoamCat
