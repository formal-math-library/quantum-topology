/-
The map of a saddle.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSquare

/-!
# The map of a saddle

A rectangle cut by two parallel, oppositely run segments becomes two squares when these segments
are exchanged for the other two sides of the square between them.  The step round this square is
a saddle: its foam gives a flat map of degree `N - 1`, and this map is not zero.

* `FoamCat.Crossingless.exists_edgeEquiv`: the segments of a resolution without crossings.
* `FoamCat.Saddle.rectangle`, `FoamCat.Saddle.squares`: the two diagrams.
* `FoamCat.exists_flatMap_saddle`: the saddle.
-/

open GlFoam GlFoam.Witness GlFoam.Triangulation

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

namespace Crossingless

/-- Without crossings the segments of a resolution of an uncoloured diagram are those of the
diagram, of thickness one. -/
theorem exists_edgeEquiv (D : DrawnDiagram) (h0 : D.numCrossings = 0) (h1 : ∀ e, D.colour e = 1)
    (r : D.State) : ∃ σ : Fin (D.resolution r).numEdges ≃ Fin D.numEdges, ∀ i,
      (D.resolution r).tail i = D.tail (σ i) ∧ (D.resolution r).head i = D.head (σ i) ∧
        (D.resolution r).thickness i = 1 := by
  classical
  have : IsEmpty (Fin D.numCrossings) := by rw [h0]; infer_instance
  have hth : ∀ x, D.pieceThickness r x = 1 := by
    rintro (e | ⟨c, -⟩)
    · simp [DrawnDiagram.pieceThickness, DrawnDiagram.IsPlain, h1]
    · exact isEmptyElim c
  have hp : ∀ i, ∃ e, D.pieceAt r i = .inl e := fun i => by
    rcases D.pieceAt r i with e | ⟨c, -⟩
    · exact ⟨e, rfl⟩
    · exact isEmptyElim c
  choose f hf using hp
  have hinj : Function.Injective f := fun i j e => D.pieceAt_injective r (by rw [hf, hf, e])
  have hsur : Function.Surjective f := fun e => by
    by_contra hn
    have h := D.sum_pieceAt r fun x => if x = .inl e then 1 else 0
    rw [Finset.sum_eq_zero fun i _ =>
      if_neg fun h => hn ⟨i, Sum.inl_injective ((hf i).symm.trans h)⟩] at h
    simp [hth] at h
  refine ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, fun i => ⟨?_, ?_, hth _⟩⟩
  · exact congrArg D.pieceTail (hf i)
  · exact congrArg D.pieceHead (hf i)

/-- The colouring of a closed curve of thickness one by one pigment. -/
theorem isColouring_const (D : DrawnDiagram) (h0 : D.numCrossings = 0)
    (h1 : ∀ e, D.colour e = 1) (r : D.State) (a : Fin N) :
    (D.resolution r).IsColouring fun _ => ({a} : Finset (Fin N)) := by
  obtain ⟨σ, hσ⟩ := exists_edgeEquiv D h0 h1 r
  refine ⟨fun i => by rw [Finset.card_singleton, (hσ i).2.2], fun i i' hne h => absurd ?_ hne,
    fun i i' hne h => absurd ?_ hne, fun p b => ⟨fun ⟨i, hp, hb⟩ => ?_, fun ⟨i, hp, hb⟩ => ?_⟩⟩
  · rw [(hσ i).2.1, (hσ i').2.1] at h
    obtain ⟨e, he, -⟩ := D.existsUnique_next (σ i)
    exact σ.injective ((D.existsUnique_prev e).unique he.symm (h.symm.trans he.symm))
  · rw [(hσ i).1, (hσ i').1] at h
    obtain ⟨e, he, -⟩ := D.existsUnique_prev (σ i)
    exact σ.injective ((D.existsUnique_next e).unique he.symm (h.symm.trans he.symm))
  · obtain ⟨e, he, -⟩ := D.existsUnique_next (σ i)
    exact ⟨σ.symm e, by rw [(hσ _).1, σ.apply_symm_apply, he, ← (hσ i).2.1, hp], hb⟩
  · obtain ⟨e, he, -⟩ := D.existsUnique_prev (σ i)
    exact ⟨σ.symm e, by rw [(hσ _).2.1, σ.apply_symm_apply, he, ← (hσ i).1, hp], hb⟩

end Crossingless

namespace Saddle

/-- The points of both diagrams. -/
def points : Fin 8 → ℤ × ℤ :=
  ![(-3, -2), (-1, -1), (1, -1), (3, -2), (3, 2), (1, 1), (-1, 1), (-3, 2)]

/-- The point that follows in the squares. -/
def squareNext : Fin 8 → Fin 8 := ![1, 6, 3, 4, 5, 2, 7, 0]

/-- The ends of the segments of the rectangle and of the squares. -/
def segs : Fin 8 ⊕ Fin 8 → (ℤ × ℤ) × (ℤ × ℤ) :=
  Sum.elim (fun e => (points e, points (e + 1))) fun e => (points e, points (squareNext e))

/-- The corners of the square between, taken clockwise. -/
def innerPoints : Fin 4 → ℤ × ℤ := ![(1, -1), (-1, -1), (-1, 1), (1, 1)]

/-- Segments of one of the diagrams or of both are the same up to direction or pass the criterion
for segments. -/
theorem segs_apart : ∀ x y, (segs x = segs y ∨ segs x = (segs y).swap) ∨
    Apart (segs x).1 (segs x).2 (segs y).1 (segs y).2 ∨
      Apart (segs y).1 (segs y).2 (segs x).1 (segs x).2 := by
  decide +kernel

/-- Segments of one diagram are different. -/
theorem segs_injective : ∀ e e' : Fin 8, e ≠ e' →
    (segs (.inl e) ≠ segs (.inl e') ∧ segs (.inl e) ≠ (segs (.inl e')).swap) ∧
      segs (.inr e) ≠ segs (.inr e') ∧ segs (.inr e) ≠ (segs (.inr e')).swap := by
  decide +kernel

/-- A segment is a side of the square between or passes the criterion for that square. -/
theorem segs_outside : ∀ x, (∃ j, segs x = (innerPoints j, innerPoints (j + 1)) ∨
      segs x = (innerPoints (j + 1), innerPoints j)) ∨
    ∃ t ∈ [((1 : ℤ), (0 : ℤ), (1 : ℤ)), (-1, 0, 1), (0, 1, 1), (0, -1, 1)],
      OutsideBox [(1, -1), (-1, -1), (-1, 1), (1, 1)] (segs x).1 (segs x).2 t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- The segments leave at most three ways from a point. -/
theorem segs_valence : ∀ i, ((Finset.univ.filter fun j => ∃ x,
    segs x = (points i, points j) ∨ segs x = (points j, points i)).card ≤ 3) := by
  decide +kernel

/-- Every end is one of the points. -/
theorem exists_point : ∀ x, (∃ i, (segs x).1 = points i) ∧ ∃ i, (segs x).2 = points i := by
  decide +kernel

/-- A segment of either diagram at a corner of the square, other than its sides, leaves
outward. -/
theorem segs_leaving : ∀ j x,
    ((segs x).1 = innerPoints j → (segs x).2 = innerPoints (j + 1) ∨
      (segs x).2 = innerPoints (j - 1) ∨
        (segs x).2 = (3 * (innerPoints j).1, 2 * (innerPoints j).2)) ∧
    ((segs x).2 = innerPoints j → (segs x).1 = innerPoints (j + 1) ∨
      (segs x).1 = innerPoints (j - 1) ∨
        (segs x).1 = (3 * (innerPoints j).1, 2 * (innerPoints j).2)) := by
  decide +kernel

/-- Segments of one of the diagrams or of both coincide or meet in common ends. -/
theorem meet_of_segs {x y : Fin 8 ⊕ Fin 8} :
    ({intPoint (segs x).1, intPoint (segs x).2} : Set (ℝ × ℝ)) =
        {intPoint (segs y).1, intPoint (segs y).2} ∨
    segment ℝ (intPoint (segs x).1) (intPoint (segs x).2) ∩
        segment ℝ (intPoint (segs y).1) (intPoint (segs y).2) ⊆
      ({intPoint (segs x).1, intPoint (segs x).2} : Set (ℝ × ℝ)) ∩
        {intPoint (segs y).1, intPoint (segs y).2} := by
  rcases segs_apart x y with (h | h) | h | h
  · exact .inl (by rw [h])
  · exact .inl (by rw [h]; exact Set.pair_comm _ _)
  · exact .inr (segment_meet_of_apart h)
  · refine .inr ?_
    rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
    exact segment_meet_of_apart h

/-- The rectangle, run counterclockwise. -/
noncomputable abbrev rectangle : DrawnDiagram where
  numEdges := 8
  tail e := intPoint (segs (.inl e)).1
  head e := intPoint (segs (.inl e)).2
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective := by decide
  crosses c := c.elim0
  meet e e' h _ := by
    rcases segs_apart (.inl e) (.inl e') with (h' | h') | h' | h'
    · exact absurd h' (segs_injective e e' h).1.1
    · exact absurd h' (segs_injective e e' h).1.2
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- The two squares, run counterclockwise. -/
noncomputable abbrev squares : DrawnDiagram where
  numEdges := 8
  tail e := intPoint (segs (.inr e)).1
  head e := intPoint (segs (.inr e)).2
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective := by decide
  crosses c := c.elim0
  meet e e' h _ := by
    rcases segs_apart (.inr e) (.inr e') with (h' | h') | h' | h'
    · exact absurd h' (segs_injective e e' h).2.1
    · exact absurd h' (segs_injective e e' h).2.2
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- The corners of the square between, in the plane. -/
noncomputable def inner : Fin 4 → ℝ × ℝ := fun j => intPoint (innerPoints j)

/-- All segments lie in the disc. -/
theorem segs_mem (x : Fin 8 ⊕ Fin 8) :
    intPoint (segs x).1 ∈ roundDisc 0 4 ∧ intPoint (segs x).2 ∈ roundDisc 0 4 := by
  have key : ∀ i, intPoint (points i) ∈ roundDisc 0 4 := fun i => by
    fin_cases i <;> simp [roundDisc, intPoint, points] <;> norm_num
  obtain ⟨⟨i, hi⟩, j, hj⟩ := exists_point x
  exact ⟨hi ▸ key i, hj ▸ key j⟩

/-- The square between is convex. -/
theorem isConvexFan_inner : IsConvexFan inner 0 (-1) := by
  refine ⟨fun j => ?_, fun j k => ?_, intPoint_injective.comp (by decide)⟩
  · fin_cases j <;> simp [inner, innerPoints, intPoint, det2]
  · fin_cases j <;> fin_cases k <;> simp [inner, innerPoints, intPoint, det2] <;> norm_num

/-- The segments of the resolutions are among those of the two diagrams. -/
theorem exists_segs (r : rectangle.State) (s : squares.State)
    (x : Fin (rectangle.resolution r).numEdges ⊕ Fin (squares.resolution s).numEdges) :
    ∃ y, unionTail (rectangle.resolution r) (squares.resolution s) x = intPoint (segs y).1 ∧
      unionHead (rectangle.resolution r) (squares.resolution s) x = intPoint (segs y).2 := by
  obtain ⟨σ, hσ⟩ := Crossingless.exists_edgeEquiv rectangle rfl (fun _ => rfl) r
  obtain ⟨τ, hτ⟩ := Crossingless.exists_edgeEquiv squares rfl (fun _ => rfl) s
  rcases x with i | i
  · exact ⟨.inl (σ i), (hσ i).1, (hσ i).2.1⟩
  · exact ⟨.inr (τ i), (hτ i).1, (hτ i).2.1⟩

/-- The webs differ by one turn round the square. -/
theorem netFlow_eq (r : rectangle.State) (s : squares.State) (p q : ℝ × ℝ) :
    (squares.resolution s).netFlow p q =
      (rectangle.resolution r).netFlow p q + polygonTurns inner p q := by
  classical
  let J : ℤ × ℤ → ℤ × ℤ → ℤ := fun a b =>
    (if intPoint a = p ∧ intPoint b = q then 1 else 0) -
      if intPoint a = q ∧ intPoint b = p then 1 else 0
  obtain ⟨σ, hσ⟩ := Crossingless.exists_edgeEquiv rectangle rfl (fun _ => rfl) r
  obtain ⟨τ, hτ⟩ := Crossingless.exists_edgeEquiv squares rfl (fun _ => rfl) s
  have h₀ : (rectangle.resolution r).netFlow p q =
      ∑ e : Fin 8, J (segs (.inl e)).1 (segs (.inl e)).2 := by
    simp only [PlaneWeb.netFlow, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [(hσ i).1, (hσ i).2.1, (hσ i).2.2, Nat.cast_one, J]
  have h₁ : (squares.resolution s).netFlow p q =
      ∑ e : Fin 8, J (segs (.inr e)).1 (segs (.inr e)).2 := by
    simp only [PlaneWeb.netFlow, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [← τ.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [(hτ i).1, (hτ i).2.1, (hτ i).2.2, Nat.cast_one, J]
  have hP : polygonTurns inner p q = ∑ j, J (innerPoints j) (innerPoints (j + 1)) := by
    simp only [polygonTurns, inner, J]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  have anti : ∀ a b, J b a = -J a b := fun a b => by
    simp only [J, and_comm, neg_sub]
  rw [h₀, h₁, hP]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, segs, Sum.elim_inl, Sum.elim_inr, points,
    squareNext, innerPoints, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [anti ((-1, -1) : ℤ × ℤ) (1, -1), anti ((1, 1) : ℤ × ℤ) (-1, 1)]
  ring

/-- At most three segments leave a point. -/
theorem valence (r : rectangle.State) (s : squares.State) (p : ℝ × ℝ) :
    Set.ncard {q | ∃ x,
      (unionTail (rectangle.resolution r) (squares.resolution s) x = p ∧
        unionHead (rectangle.resolution r) (squares.resolution s) x = q) ∨
      (unionTail (rectangle.resolution r) (squares.resolution s) x = q ∧
        unionHead (rectangle.resolution r) (squares.resolution s) x = p)} ≤ 3 := by
  classical
  by_cases hp : ∃ i, intPoint (points i) = p
  · obtain ⟨i, rfl⟩ := hp
    refine le_trans (Set.ncard_le_ncard
      (t := (((Finset.univ.filter fun j => ∃ x, segs x = (points i, points j) ∨
        segs x = (points j, points i)).image fun j => intPoint (points j) : Finset (ℝ × ℝ)) :
          Set (ℝ × ℝ))) ?_ (Finset.finite_toSet _)) ?_
    · rintro q ⟨x, hx⟩
      obtain ⟨y, ht, hh⟩ := exists_segs r s x
      obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_point y
      rw [Finset.coe_image, Set.mem_image]
      rcases hx with ⟨e, rfl⟩ | ⟨rfl, e⟩
      · refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, y, .inl (Prod.ext ?_ hb)⟩, ?_⟩
        · exact intPoint_injective (ht.symm.trans e)
        · rw [hh, hb]
      · refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, y, .inr (Prod.ext ha ?_)⟩, ?_⟩
        · exact intPoint_injective (hh.symm.trans e)
        · rw [ht, ha]
    · rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (segs_valence i)
  · refine le_trans (le_of_eq ?_) (Nat.zero_le 3)
    convert Set.ncard_empty (ℝ × ℝ)
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨x, hx⟩ => hp ?_
    obtain ⟨y, ht, hh⟩ := exists_segs r s x
    obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_point y
    rcases hx with ⟨e, -⟩ | ⟨-, e⟩
    exacts [⟨a, by rw [← ha, ← ht, e]⟩, ⟨b, by rw [← hb, ← hh, e]⟩]

open Classical in
/-- **The step round the square between.** -/
theorem isPolygonStep (r : rectangle.State) (s : squares.State) :
    IsPolygonStep (rectangle.resolution r) (squares.resolution s) 1 inner 0 := by
  refine ⟨one_pos, ⟨-1, isConvexFan_inner⟩, fun p q => ?_, fun x y => ?_, fun x => ?_,
    valence r s⟩
  · rw [netFlow_eq r s p q]
    simp [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole]
  · obtain ⟨a, h₁, h₂⟩ := exists_segs r s x
    obtain ⟨b, h₃, h₄⟩ := exists_segs r s y
    rw [h₁, h₂, h₃, h₄]
    exact meet_of_segs
  · obtain ⟨a, h₁, h₂⟩ := exists_segs r s x
    rw [h₁, h₂]
    rcases segs_outside a with ⟨j, h | h⟩ | ⟨t, -, ht⟩
    · exact .inl ⟨j, by rw [h]; rfl⟩
    · exact .inl ⟨j, by rw [h]; exact Set.pair_comm _ _⟩
    · refine .inr ?_
      have := hull_inter_segment_of_outside ht
      convert this using 3 <;> ext v <;> simp [inner, innerPoints, Fin.exists_fin_succ]

open Classical in
/-- The same as a step round a cycle, whose inner side is to the right. -/
theorem isCycleStep (r : rectangle.State) (s : squares.State) :
    IsCycleStep (rectangle.resolution r) (squares.resolution s) 1 inner false := by
  have h := isPolygonStep r s
  refine ⟨one_pos, by norm_num, isConvexFan_inner.injective, h.step, h.meet,
    fun j q hq hq' hjoin => ?_, h.valence⟩
  obtain ⟨x, hx⟩ := exists_union_of_joins hjoin
  obtain ⟨y, ht, hh⟩ := exists_segs r s x
  rw [ht, hh, Set.pair_eq_pair_iff] at hx
  have key : q = intPoint (3 * (innerPoints j).1, 2 * (innerPoints j).2) := by
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩
    · rcases (segs_leaving j y).1 (intPoint_injective a) with e | e | e
      exacts [absurd (b.symm.trans (congrArg intPoint e)) hq,
        absurd (b.symm.trans (congrArg intPoint e)) hq', b.symm.trans (congrArg intPoint e)]
    · rcases (segs_leaving j y).2 (intPoint_injective b) with e | e | e
      exacts [absurd (a.symm.trans (congrArg intPoint e)) hq,
        absurd (a.symm.trans (congrArg intPoint e)) hq', a.symm.trans (congrArg intPoint e)]
  subst key
  fin_cases j <;> simp [inner, innerPoints, intPoint, TurnsLeft, det2] <;> norm_num

/-- Along the square the rectangle runs backward at two sides and rests at the others. -/
theorem netFlow_inner (r : rectangle.State) (j : Fin 4) :
    (rectangle.resolution r).netFlow (inner j) (inner (j + 1)) = ![-1, 0, -1, 0] j := by
  classical
  obtain ⟨σ, hσ⟩ := Crossingless.exists_edgeEquiv rectangle rfl (fun _ => rfl) r
  simp only [PlaneWeb.netFlow, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [← σ.symm.sum_comp]
  simp only [(hσ _).1, (hσ _).2.1, (hσ _).2.2, σ.apply_symm_apply, Nat.cast_one, inner,
    intPoint_injective.eq_iff]
  revert j
  decide

/-- No circle closes up along the square. -/
theorem hasExits (r : rectangle.State) (s : squares.State) :
    HasExits (rectangle.resolution r) (squares.resolution s) inner :=
  (isCycleStep r s).hasExits_of_bottom ⟨0, by rw [netFlow_inner]; simp⟩
    ⟨1, by rw [netFlow_inner]; simp⟩

open Classical in
/-- The pigment `a` on both webs differs by `a` round the square. -/
theorem isPigmentStep_const (r : rectangle.State) (s : squares.State) (a : Fin N) :
    IsPigmentStep (fun _ : Fin (rectangle.resolution r).numEdges => ({a} : Finset (Fin N)))
      (fun _ : Fin (squares.resolution s).numEdges => {a}) {a} inner := by
  obtain ⟨σ, hσ⟩ := Crossingless.exists_edgeEquiv rectangle rfl (fun _ => rfl) r
  obtain ⟨τ, hτ⟩ := Crossingless.exists_edgeEquiv squares rfl (fun _ => rfl) s
  intro i p q
  have h := netFlow_eq r s p q
  simp only [PlaneWeb.netFlow, (fun x => (hσ x).2.2), (fun x => (hτ x).2.2), Nat.cast_one] at h
  simp only [PlaneWeb.pigmentFlow, Finset.mem_singleton]
  by_cases hi : i = a
  · simpa [hi] using h
  · simp [hi]

/-- The map of the step is not zero. -/
theorem foamMap_ne_zero (hN : 0 < N) (r : rectangle.State) (s : squares.State) :
    StateSpace.foamMap N ℤ (FoamBetween.polygonStep (isPolygonStep r s) 1) ≠ 0 := by
  classical
  intro h0
  have h := isCycleStep r s
  have hΓ := (rectangle.hasIntegralSplitting_resolution N r).isDualWeb
  have hΓ' := (squares.hasIntegralSplitting_resolution N s).isDualWeb
  rw [foamMap_polygonStep _ h _ (hasExits r s) hΓ hΓ'] at h0
  let a : Fin N := ⟨0, hN⟩
  have hγ := Crossingless.isColouring_const rectangle rfl (fun _ => rfl) r a
  have hγ' := Crossingless.isColouring_const squares rfl (fun _ => rfl) s a
  have hz : colourBlock (SlabFoam.colourMatrix N (h.slab 1)) = 0 :=
    (SlabFoam.hasColourBlock_map _ hΓ hΓ').eq_matrix (h0 ▸ HasColourBlock.zero)
      (rectangle.hasIntegralSplitting_resolution N r) hΓ'
  obtain ⟨c, hb, ht, -⟩ := h.exists_colouring 1 hγ hγ' (Finset.card_singleton a)
    (isPigmentStep_const r s a)
  have e : SlabFoam.colourMatrix N (h.slab 1) (fun _ => {a}) (fun _ => {a}) = 0 :=
    congrFun (congrFun hz ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩)
      ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩
  rw [SlabFoam.colourMatrix] at e
  have hu : ∀ d : Colouring N h.foam, (h.slab 1).bottomPigments d = (fun _ => {a}) ∧
      (h.slab 1).topPigments d = (fun _ => {a}) → d = c := fun d hd =>
    h.colouring_ext 1 (hd.1.trans hb.symm) (hd.2.trans ht.symm)
  rw [Finset.sum_filter, Fintype.sum_eq_single (α := Colouring N (h.slab 1).toFoam) c
    fun d hne => if_neg fun hd => hne (hu d hd), if_pos ⟨hb, ht⟩] at e
  refine mul_ne_zero ?_ (SlabFoam.transferWeight_ne_zero (h.slab 1) c (hb ▸ hΓ.isFillable _ hγ)
    (ht ▸ hΓ'.isFillable _ hγ')) e
  rw [h.numerator_slab 1 c]
  simp

/-- The map of the step has degree `N - 1`. -/
theorem foamMap_mem_part (r : rectangle.State) (s : squares.State) (j : ℤ)
    (x : StateSpace N ℤ (rectangle.resolution r))
    (hx : x ∈ StateSpace.part N ℤ (rectangle.resolution r) j) :
    StateSpace.foamMap N ℤ (FoamBetween.polygonStep (isPolygonStep r s) 1) x ∈
      StateSpace.part N ℤ (squares.resolution s) (j + ((N : ℤ) - 1)) := by
  refine foamMap_polygonStep_mem_part _ (isCycleStep r s) (hasExits r s)
    ((isCycleStep r s).hasWeightDegree (D := 1) (e := 0) (MvPolynomial.isHomogeneous_one _ _) ?_)
    (rectangle.hasIntegralSplitting_resolution N r).isDualWeb
    (squares.hasIntegralSplitting_resolution N s).isDualWeb hx
  rw [Fin.sum_univ_four]
  simp only [Fin.reduceSub]
  have e : ∀ k l : Fin 4, k + 1 = l →
      (rectangle.resolution r).netFlow (inner k) (inner l) = ![-1, 0, -1, 0] k :=
    fun k l e => e ▸ netFlow_inner r k
  rw [e 3 0 rfl, e 0 (0 + 1) rfl, e 0 1 rfl, e 1 (1 + 1) rfl, e 1 2 rfl, e 2 (2 + 1) rfl,
    e 2 3 rfl, e 3 (3 + 1) rfl]
  simp [legWeight]
  ring

/-- The diagrams agree outside the disc, where there is nothing. -/
theorem agreeOutside : AgreeOutside rectangle squares (roundDisc 0 4) 0 := by
  have h₁ : ∀ e : Fin 8, InDisc rectangle (roundDisc 0 4) e := fun e => segs_mem (.inl e)
  have h₂ : ∀ e : Fin 8, InDisc squares (roundDisc 0 4) e := fun e => segs_mem (.inr e)
  exact ⟨strictConvex_roundDisc 0 4, isCompact_roundDisc 0 4,
    ⟨0, lt_mem_interior (by norm_num)⟩, fun _ => rfl, fun _ => rfl,
    ⟨le_rfl, fun e => .inl (h₁ e), fun c => c.elim0, fun c => c.elim0⟩,
    ⟨le_rfl, fun e => .inl (h₂ e), fun c => c.elim0, fun c => c.elim0⟩,
    Set.ext fun x => ⟨fun ⟨e, he, _⟩ => absurd (h₁ e) he, fun ⟨e, he, _⟩ => absurd (h₂ e) he⟩,
    fun c => c.elim0⟩

/-- The piece of the saddle. -/
theorem exists_piece (r : rectangle.State) (s : squares.State) (N : ℕ) :
    ∃ T : LocalTerm N, T.coeff = 1 ∧ T.dots = [] ∧ (∀ p ∈ T.pieces, p.2 = 1) ∧
      T.IsRealizedBy (roundDisc 0 4) (FoamBetween.polygonStep (isPolygonStep r s) 1) := by
  set h := isPolygonStep r s
  set W := FoamBetween.polygonStep h 1
  have hs := isPolygonShaped_polygonStep h 1
  obtain ⟨σ, hσ⟩ := Crossingless.exists_edgeEquiv rectangle rfl (fun _ => rfl) r
  obtain ⟨τ, hτ⟩ := Crossingless.exists_edgeEquiv squares rfl (fun _ => rfl) s
  have hin : ∀ e, (rectangle.resolution r).tail e ∈ roundDisc 0 4 ∧
      (rectangle.resolution r).head e ∈ roundDisc 0 4 := fun e => by
    rw [(hσ e).1, (hσ e).2.1]; exact segs_mem (.inl (σ e))
  have hin' : ∀ e, (squares.resolution s).tail e ∈ roundDisc 0 4 ∧
      (squares.resolution s).head e ∈ roundDisc 0 4 := fun e => by
    rw [(hτ e).1, (hτ e).2.1]; exact segs_mem (.inr (τ e))
  refine ⟨(1, localPieces (roundDisc 0 4) W, []), rfl, rfl, ?_,
    isRealizedBy_of_localPieces _ rfl rfl (hs.isWallsOutside (strictConvex_roundDisc 0 4).convex
      (fun j => by fin_cases j <;> simp [inner, innerPoints, roundDisc, intPoint] <;> norm_num)
      (show (0 : ℝ × ℝ) ∈ roundDisc 0 4 by simp [roundDisc])
      (fun e => .inl (hin e)) (fun e => .inl (hin' e))
      (Set.ext fun x => ⟨fun ⟨e, he, _⟩ => he.elim (fun a => absurd (hin e).1 a)
          fun a => absurd (hin e).2 a,
        fun ⟨e, he, _⟩ => he.elim (fun a => absurd (hin' e).1 a)
          fun a => absurd (hin' e).2 a⟩))
      (isUndecorated_polygonStep h)⟩
  rintro p ⟨t, q, -, -, hp⟩
  obtain ⟨φ, hφ⟩ := hs.exists_numbering
  obtain ⟨t, rfl⟩ := φ.surjective t
  rw [hp, (hφ t).2]
  rcases polygonTriangle_cases (rectangle.resolution r) (squares.resolution s) t with
    ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonLabel_lower]; exact (hσ e).2.2
  · rw [polygonLabel_upper]; exact (hτ e).2.2
  · rw [polygonLabel_membrane]

end Saddle

/-- **The saddle.**  Two parallel, oppositely run segments become the other two sides of their
square, and one circle two.  This is a flat map of degree `N - 1`, and it is not zero. -/
theorem exists_flatMap_saddle (hN : 0 < N) :
    ∃ (T : LocalTerm N) (F : GradedChainMap N Saddle.rectangle Saddle.squares ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 4) T F ∧ ∃ r s, F.component r s ≠ 0 := by
  obtain ⟨F, hF⟩ := Crossingless.exists_chainMap_of_maps (D := Saddle.rectangle)
    (D' := Saddle.squares) rfl rfl _ fun r s => Saddle.foamMap_mem_part (N := N) r s
  let r₀ : Saddle.rectangle.State := fun c => c.elim0
  let s₀ : Saddle.squares.State := fun c => c.elim0
  obtain ⟨T, hc, hd, hp, hT⟩ := Saddle.exists_piece r₀ s₀ N
  refine ⟨T, F, ⟨0, Saddle.agreeOutside, rfl, rfl, hc, hd, hp, fun r s => ?_⟩, r₀, s₀, ?_⟩
  · obtain rfl : r = r₀ := funext fun c => c.elim0
    obtain rfl : s = s₀ := funext fun c => c.elim0
    exact ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ⟨_, hT, hF r₀ s₀⟩⟩
  · rw [hF]
    exact Saddle.foamMap_ne_zero hN r₀ s₀

end FoamCat
