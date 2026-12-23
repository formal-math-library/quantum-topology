/-
An antiparallel second move in a standard position in a round disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveStandard

/-!
# An antiparallel bigon in a standard position

In the disc of the standard parallel bigon two strands run opposite ways, one up on the left and
one down on the right, or the mirror image of this.  After the move they cross in the same two
rectangles, one strand over at both, the lower crossing negative.  The smoothed bigon is a circle
that runs anticlockwise in the first picture and clockwise in its mirror image, and either of the
two crossings may have the smaller number.

* `FloerLinks.StandardAntiBigon.strands`, `FloerLinks.StandardAntiBigon.bigon`: the two
  diagrams.
* `FloerLinks.StandardAntiBigon.isPositive_bigon`: the upper crossing alone is positive.
* `FloerLinks.StandardAntiBigon.agreeOutside`: they agree outside the disc.
* `FloerLinks.StandardAntiBigon.isMoveShape_strands`,
  `FloerLinks.StandardAntiBigon.isMoveShape_bigon`: they are two arcs, without crossings and with
  two.
* `FloerLinks.StandardAntiBigon.not_runsParallel`: the two arcs run opposite ways.
-/

open GlFoam GlFoam.Witness

namespace FloerLinks

open FoamCat

namespace StandardAntiBigon

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat.StandardBigon (disc bigonNext strandNext bigonCorners segment_outside)

/-- The point itself, or its mirror image in the middle line of the disc. -/
def oriented (l : Bool) (p : ℤ × ℤ) : ℤ × ℤ := bif l then p else (24 - p.1, p.2)

/-- The two crossed strands, each closed by a point outside. -/
def bigonPoints (l : Bool) (i : Fin 10) : ℤ × ℤ :=
  oriented l ((![(0, 0), (24, 12), (24, 20), (0, 32), (-24, 16),
    (24, 32), (0, 20), (0, 12), (24, 0), (48, 16)] : Fin 10 → ℤ × ℤ) i)

/-- The two straight strands, each closed by the same point outside. -/
def strandPoints (l : Bool) (i : Fin 18) : ℤ × ℤ :=
  oriented l ((![(0, 0), (6, 3), (6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (0, 32), (-24, 16),
    (24, 32), (18, 29), (18, 23), (24, 20), (24, 12), (18, 9), (18, 3), (24, 0), (48, 16)] :
      Fin 18 → ℤ × ℤ) i)

/-- The rectangle of a crossing, by its number: `0` is the lower one. -/
def level (swap : Bool) : Fin 2 → Fin 2 := bif swap then ![1, 0] else id

/-- The segments of the first strand in the two rectangles. -/
def firstEdge : Fin 2 → Fin 10 := ![0, 2]

/-- The segments of the second strand in the two rectangles. -/
def secondEdge : Fin 2 → Fin 10 := ![7, 5]

/-- The upper segment of a crossing, by its number. -/
def overIndex (l swap : Bool) (c : Fin 2) : Fin 10 :=
  bif l then firstEdge (level swap c) else secondEdge (level swap c)

/-- The lower segment of a crossing, by its number. -/
def underIndex (l swap : Bool) (c : Fin 2) : Fin 10 :=
  bif l then secondEdge (level swap c) else firstEdge (level swap c)

/-- Two segments of the bigon are those of a crossing or pass the criterion for segments. -/
theorem bigon_apart : ∀ (l : Bool) (e e' : Fin 10), e ≠ e' →
    (∃ c, e = firstEdge c ∧ e' = secondEdge c ∨ e' = firstEdge c ∧ e = secondEdge c) ∨
      Apart (bigonPoints l e) (bigonPoints l (bigonNext e)) (bigonPoints l e')
          (bigonPoints l (bigonNext e')) ∨
      Apart (bigonPoints l e') (bigonPoints l (bigonNext e')) (bigonPoints l e)
          (bigonPoints l (bigonNext e)) := by
  decide +kernel

/-- The segments away from a crossing pass the criterion for its rectangle. -/
theorem bigon_outside : ∀ (l : Bool) (c : Fin 2) (e : Fin 10),
    e ≠ firstEdge c → e ≠ secondEdge c →
    ∃ t ∈ [((-1 : ℤ), (0 : ℤ), (0 : ℤ)), (1, 0, 24), (0, 1, 12), (0, -1, -20)],
      OutsideBox (bigonCorners c) (bigonPoints l e) (bigonPoints l (bigonNext e))
        t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- The straight segments are parted by an upright or level line or pass the criterion for
segments. -/
theorem strand_apart : ∀ (l : Bool) (e e' : Fin 18), e ≠ e' →
    (∃ t ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1)] : List (ℤ × ℤ)),
      ∀ P ∈ [strandPoints l e, strandPoints l (strandNext e)],
        ∀ R ∈ [strandPoints l e', strandPoints l (strandNext e')],
          t.1 * P.1 + t.2 * P.2 < t.1 * R.1 + t.2 * R.2) ∨
    Apart (strandPoints l e) (strandPoints l (strandNext e)) (strandPoints l e')
        (strandPoints l (strandNext e')) ∨
      Apart (strandPoints l e') (strandPoints l (strandNext e')) (strandPoints l e)
        (strandPoints l (strandNext e)) := by
  decide +kernel

/-- The two straight strands, closed outside the disc. -/
noncomputable abbrev strands (l : Bool) : DrawnDiagram where
  numEdges := 18
  tail e := intPoint (strandPoints l e)
  head e := intPoint (strandPoints l (strandNext e))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by cases l <;> fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e l
    decide +kernel
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e l
    decide +kernel
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective := by decide
  crosses c := c.elim0
  meet e e' h _ := by
    rcases strand_apart l e e' h with ⟨t, -, ht⟩ | h' | h'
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

/-- The ends at a crossing are the corners of its rectangle. -/
theorem corners_eq (l swap : Bool) (c : Fin 2) :
    ({intPoint (bigonPoints l (overIndex l swap c)),
      intPoint (bigonPoints l (bigonNext (overIndex l swap c))),
      intPoint (bigonPoints l (underIndex l swap c)),
      intPoint (bigonPoints l (bigonNext (underIndex l swap c)))} : Set (ℝ × ℝ)) =
      intPoint '' {z | z ∈ bigonCorners (level swap c)} := by
  have key : ∀ (l : Bool) (d : Fin 2),
      [bigonPoints l (firstEdge d), bigonPoints l (bigonNext (firstEdge d)),
        bigonPoints l (secondEdge d), bigonPoints l (bigonNext (secondEdge d))].Perm
        (bigonCorners d) := by
    decide +kernel
  ext x
  have hx : x ∈ intPoint '' {z | z ∈ bigonCorners (level swap c)} ↔
      x ∈ ([bigonPoints l (firstEdge (level swap c)),
        bigonPoints l (bigonNext (firstEdge (level swap c))),
        bigonPoints l (secondEdge (level swap c)),
        bigonPoints l (bigonNext (secondEdge (level swap c)))].map intPoint) := by
    rw [((key l (level swap c)).map intPoint).mem_iff, List.mem_map]
    rfl
  rw [hx]
  cases l <;> simp only [overIndex, underIndex, cond_true, cond_false, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- The two strands crossed twice, closed outside the disc: the lower crossing is negative and is
numbered first unless `swap` is true. -/
noncomputable abbrev bigon (l swap : Bool) : DrawnDiagram where
  numEdges := 10
  tail e := intPoint (bigonPoints l e)
  head e := intPoint (bigonPoints l (bigonNext e))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by cases l <;> fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e l
    decide +kernel
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e l
    decide +kernel
  colour_next _ _ _ := rfl
  numCrossings := 2
  overEdge := overIndex l swap
  underEdge := underIndex l swap
  crossing_injective := by cases l <;> cases swap <;> decide
  crosses c := by
    refine ⟨?_, ![((12 : ℝ), (6 : ℝ)), (12, 26)] (level swap c), ?_, ?_⟩
    · cases l <;> cases swap <;> fin_cases c <;>
        simp [det2, intPoint, bigonPoints, oriented, bigonNext, overIndex, underIndex, level,
          firstEdge, secondEdge] <;> norm_num
    all_goals
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      cases l <;> cases swap <;> fin_cases c <;>
        simp [intPoint, bigonPoints, oriented, bigonNext, overIndex, underIndex, level, firstEdge,
          secondEdge] <;> norm_num
  meet e e' h hc := by
    rcases bigon_apart l e e' h with ⟨d, h'⟩ | h' | h'
    · obtain ⟨c, rfl⟩ : ∃ c, level swap c = d := ⟨level swap d, by
        cases swap <;> fin_cases d <;> rfl⟩
      obtain ⟨h₁, h₂⟩ := hc c
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases l <;>
        simp [overIndex, underIndex] at h₁ h₂
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c e h₁ h₂ := by
    obtain ⟨t, -, ht⟩ := bigon_outside l (level swap c) e
      (by cases l <;> simp_all [overIndex, underIndex])
      (by cases l <;> simp_all [overIndex, underIndex])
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
    have b := band _ z hz
    have b' := band _ z hz'
    cases swap <;> fin_cases c <;> fin_cases c' <;> simp [level] at b b' h <;> linarith

/-- The upper crossing alone is positive. -/
theorem isPositive_bigon (l swap : Bool) (c : Fin (bigon l swap).numCrossings) :
    (bigon l swap).IsPositive c ↔ level swap c = 1 := by
  unfold DrawnDiagram.IsPositive
  revert c
  show ∀ c : Fin 2, _
  intro c
  cases l <;> cases swap <;> fin_cases c <;>
    simp [det2, intPoint, bigonPoints, oriented, bigonNext, overIndex, underIndex, level,
      firstEdge, secondEdge] <;> norm_num

/-- The points of the bigon in the disc. -/
theorem bigonPoints_mem (l : Bool) (i : Fin 10) :
    intPoint (bigonPoints l i) ∈ disc ↔ i ≠ 4 ∧ i ≠ 9 := by
  cases l <;> fin_cases i <;> simp [disc, roundDisc, intPoint, bigonPoints, oriented] <;> norm_num

/-- The points of the straight strands in the disc. -/
theorem strandPoints_mem (l : Bool) (i : Fin 18) :
    intPoint (strandPoints l i) ∈ disc ↔ i ≠ 8 ∧ i ≠ 17 := by
  cases l <;> fin_cases i <;> simp [disc, roundDisc, intPoint, strandPoints, oriented] <;> norm_num

/-- The segments of the bigon in the disc. -/
theorem inDisc_bigon (l swap : Bool) (e : Fin 10) :
    InDisc (bigon l swap) disc e ↔ e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) := by
  show intPoint _ ∈ disc ∧ intPoint _ ∈ disc ↔ _
  rw [bigonPoints_mem, bigonPoints_mem]
  revert e
  decide

/-- The segments of the straight strands in the disc. -/
theorem inDisc_strands (l : Bool) (e : Fin 18) :
    InDisc (strands l) disc e ↔ e ∉ ([7, 8, 16, 17] : List (Fin 18)) := by
  show intPoint _ ∈ disc ∧ intPoint _ ∈ disc ↔ _
  rw [strandPoints_mem, strandPoints_mem]
  revert e
  decide

/-- A segment outside, run either way, stays out of the interior. -/
theorem segment_outside' {a b : ℤ × ℤ}
    (h : (a, b) ∈ ([((0, 32), (-24, 16)), ((-24, 16), (0, 0)), ((24, 32), (48, 16)),
        ((48, 16), (24, 0))] : List ((ℤ × ℤ) × (ℤ × ℤ))) ∨
      (b, a) ∈ ([((0, 32), (-24, 16)), ((-24, 16), (0, 0)), ((24, 32), (48, 16)),
        ((48, 16), (24, 0))] : List ((ℤ × ℤ) × (ℤ × ℤ)))) :
    segment ℝ (intPoint a) (intPoint b) ∩ interior disc = ∅ := by
  rcases h with h | h
  · exact segment_outside h
  · rw [segment_symm]
    exact segment_outside h

/-- The bigon fits the disc, its crossings inside. -/
theorem fitsDisc_bigon (l swap : Bool) : FitsDisc (bigon l swap) disc 0 := by
  refine ⟨Nat.zero_le _, fun (e : Fin 10) => ?_, fun _ h => absurd h (Nat.not_lt_zero _),
    fun (c : Fin 2) _ => ?_⟩
  · by_cases h : InDisc (bigon l swap) disc e
    · exact .inl h
    · refine .inr (segment_outside' ?_)
      rw [inDisc_bigon] at h
      revert h e l
      decide
  · constructor <;> refine (inDisc_bigon l swap _).2 ?_ <;> cases l <;> cases swap <;> revert c <;>
      decide

/-- The straight strands fit the disc. -/
theorem fitsDisc_strands (l : Bool) : FitsDisc (strands l) disc 0 := by
  refine ⟨Nat.zero_le _, fun (e : Fin 18) => ?_, fun _ h => absurd h (Nat.not_lt_zero _),
    fun c => c.elim0⟩
  by_cases h : InDisc (strands l) disc e
  · exact .inl h
  · refine .inr (segment_outside' ?_)
    rw [inDisc_strands] at h
    revert h e l
    decide

/-- The two diagrams agree outside the disc. -/
theorem agreeOutside (l swap : Bool) : AgreeOutside (strands l) (bigon l swap) disc 0 := by
  refine ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _, ⟨(12, 16), lt_mem_interior (by
    norm_num)⟩, fun _ => rfl, fun _ => rfl, fitsDisc_strands l, fitsDisc_bigon l swap, ?_,
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have there : ∀ (l : Bool) (e : Fin 18), e ∈ ([7, 8, 16, 17] : List (Fin 18)) → ∃ f : Fin 10,
      f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧ strandPoints l e = bigonPoints l f ∧
        strandPoints l (strandNext e) = bigonPoints l (bigonNext f) := by
    decide
  have back : ∀ (l : Bool) (f : Fin 10), f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      ∃ e : Fin 18, e ∈ ([7, 8, 16, 17] : List (Fin 18)) ∧ strandPoints l e = bigonPoints l f ∧
        strandPoints l (strandNext e) = bigonPoints l (bigonNext f) := by
    decide
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [inDisc_strands, not_not] at he
    obtain ⟨f, hf, h₁, h₂⟩ := there l e he
    exact ⟨f, by rwa [inDisc_bigon],
      Prod.ext (congrArg intPoint h₁) (congrArg intPoint h₂)⟩
  · rintro ⟨f, hf, rfl⟩
    rw [inDisc_bigon] at hf
    obtain ⟨e, he, h₁, h₂⟩ := back l f hf
    exact ⟨e, by rw [inDisc_strands, not_not]; exact he,
      Prod.ext (congrArg intPoint h₁).symm (congrArg intPoint h₂).symm⟩

/-- The bigon is two arcs that cross each other twice. -/
theorem isMoveShape_bigon (l swap : Bool) : IsMoveShape (bigon l swap) disc 0 2 2 := by
  have nxt : ∀ e : Fin 10, e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      bigonNext e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
        DiscNeighbours (bigon l swap) disc e (bigonNext e) := fun e h h' =>
    ⟨(inDisc_bigon l swap e).2 h, (inDisc_bigon l swap _).2 h', .inl rfl⟩
  have hent : {e | InDisc (bigon l swap) disc e ∧ ∀ e', (bigon l swap).head e' =
      (bigon l swap).tail e → ¬InDisc (bigon l swap) disc e'} = {(0 : Fin 10), 5} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, inDisc_bigon,
      intPoint_injective.eq_iff]
    change Fin 10 at e
    have key : ∀ (l : Bool) (e : Fin 10), (e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
        ∀ e' : Fin 10, bigonPoints l (bigonNext e') = bigonPoints l e →
          e' ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10))) ↔ e = 0 ∨ e = 5 := by
      decide +kernel
    exact key l e
  have side : ∀ {e f : Fin 10}, SameArc (bigon l swap) disc e f →
      ((e : ℕ) < 5 ↔ (f : ℕ) < 5) := by
    intro e f h
    induction h with
    | refl => rfl
    | @tail x y _ hxy ih =>
      refine ih.trans ?_
      obtain ⟨-, -, hh⟩ := hxy
      simp only [intPoint_injective.eq_iff] at hh
      change Fin 10 at x y
      have key : ∀ (l : Bool) (x y : Fin 10), (bigonPoints l y = bigonPoints l (bigonNext x) ∨
          bigonPoints l x = bigonPoints l (bigonNext y)) → ((x : ℕ) < 5 ↔ (y : ℕ) < 5) := by
        decide +kernel
      exact key l x y hh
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
    cases l <;> cases swap <;> fin_cases c <;>
      simp [overIndex, underIndex, level, firstEdge, secondEdge] at this

/-- The straight strands are two arcs without a crossing. -/
theorem isMoveShape_strands (l : Bool) : IsMoveShape (strands l) disc 0 2 0 := by
  have nxt : ∀ e : Fin 18, e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
      strandNext e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
        DiscNeighbours (strands l) disc e (strandNext e) := fun e h h' =>
    ⟨(inDisc_strands l e).2 h, (inDisc_strands l _).2 h', .inl rfl⟩
  have hent : {e | InDisc (strands l) disc e ∧ ∀ e', (strands l).head e' = (strands l).tail e →
      ¬InDisc (strands l) disc e'} = {(0 : Fin 18), 9} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, inDisc_strands,
      intPoint_injective.eq_iff]
    clear nxt
    revert e l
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

/-- The two strands run opposite ways. -/
theorem not_runsParallel (l swap : Bool) : ¬RunsParallel (bigon l swap) disc := by
  rintro ⟨c, c', ho, hu⟩
  have key : ∀ (l : Bool) (x y : Fin 10), x ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      y ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) → bigonPoints l y = bigonPoints l (bigonNext x) →
        x < y := by
    decide +kernel
  have step : ∀ {x y : Fin 10}, InDisc (bigon l swap) disc x ∧ InDisc (bigon l swap) disc y ∧
      (bigon l swap).tail y = (bigon l swap).head x → x < y := fun ⟨hx, hy, h⟩ =>
    key l _ _ ((inDisc_bigon l swap _).1 hx) ((inDisc_bigon l swap _).1 hy) (intPoint_injective h)
  have lt : ∀ {x y : Fin 10}, Relation.TransGen (fun x y => InDisc (bigon l swap) disc x ∧
      InDisc (bigon l swap) disc y ∧ (bigon l swap).tail y = (bigon l swap).head x) x y →
        x < y := by
    intro x y h
    induction h with
    | single h => exact step h
    | tail _ h ih => exact ih.trans (step h)
  have turn : ∀ (l swap : Bool) (c c' : Fin 2), overIndex l swap c < overIndex l swap c' →
      ¬underIndex l swap c < underIndex l swap c' := by
    decide +kernel
  exact turn l swap c c' (lt ho) (lt hu)

end StandardAntiBigon

end FloerLinks
