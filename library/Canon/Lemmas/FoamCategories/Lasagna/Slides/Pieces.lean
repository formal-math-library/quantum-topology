/-
The arcs and loops of the plain segments of a diagram.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders
import Canon.Lemmas.FoamCategories.Lasagna.Slides.Basic
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs

/-!
# The pieces of the plain segments

The segments of a diagram that take part in no crossing form arcs between crossings and closed
curves, pairwise disjoint.

## Main definitions

* `FoamCat.plainPiece`: the arcs and closed curves.
-/

open Set GlFoam Jordan FloerLinks FloerLinks.TraceMatching

noncomputable section

namespace FoamCat

variable {D : DrawnDiagram}

/-- The points of a segment of a diagram. -/
abbrev edgePoints (D : DrawnDiagram) (e : Fin D.numEdges) : Set (ℝ × ℝ) :=
  segment ℝ (D.tail e) (D.head e)

/-- A run of plain segments is an arc. -/
theorem isArc_run {e : Fin D.numEdges} {m : ℕ} (hp : ∀ k ≤ m, D.IsPlain (D.succEdge^[k] e))
    (hi : InjOn (fun k => D.succEdge^[k] e) (Iic (m + 1))) :
    IsArc (⋃ k ≤ m, edgePoints D (D.succEdge^[k] e)) (D.tail e) (D.head (D.succEdge^[m] e)) := by
  induction m with
  | zero =>
    simp only [nonpos_iff_eq_zero, iUnion_iUnion_eq_left, Function.iterate_zero, id]
    exact isArc_segment (D.tail_ne_head e)
  | succ m ih =>
    have hnext : D.tail (D.succEdge^[m + 1] e) = D.head (D.succEdge^[m] e) := by
      rw [Function.iterate_succ_apply']
      exact D.tail_succEdge _
    rw [biUnion_le_succ]
    refine (ih (fun k hk => hp k (hk.trans (Nat.le_succ m)))
      (hi.mono (Iic_subset_Iic.2 (Nat.le_succ _)))).union
      (hnext ▸ isArc_segment (D.tail_ne_head _)) (Subset.antisymm ?_ ?_)
    · rintro z ⟨hz, hz'⟩
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
      rcases eq_or_follow_of_isPlain (hp k (hk.trans (Nat.le_succ m))) hzk hz' with
        h | ⟨h, h'⟩ | ⟨-, h'⟩
      · have := hi (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) h
        omega
      · have h1 : D.succEdge^[k + 1] e = D.succEdge^[m + 1] e := by
          rw [Function.iterate_succ_apply']
          exact D.follows_iff.1 h'
        have := hi (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) h1
        obtain rfl : k = m := by omega
        exact h
      · have h1 : D.succEdge^[m + 2] e = D.succEdge^[k] e := by
          rw [Function.iterate_succ_apply']
          exact D.follows_iff.1 h'
        have := hi (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) h1
        omega
    · rintro z rfl
      exact ⟨mem_iUnion₂.2 ⟨m, le_rfl, right_mem_segment ℝ _ _⟩, hnext ▸ left_mem_segment ℝ _ _⟩

/-- The plain segments after a segment of a crossing, up to the next crossing, and those of a
component without crossings. -/
def pieceEdges (D : DrawnDiagram) :
    (Fin D.numCrossings × Bool) ⊕ D.PlainLoop → Set (Fin D.numEdges) :=
  Sum.elim (fun x => {e | ∃ k < D.arcLength x, D.succEdge^[k + 1] (D.strand x) = e}) fun S => S.1

/-- The points of such a piece of the diagram. -/
def plainPiece (D : DrawnDiagram) (i : (Fin D.numCrossings × Bool) ⊕ D.PlainLoop) :
    Set (ℝ × ℝ) :=
  ⋃ e ∈ pieceEdges D i, edgePoints D e

/-- The segments of the pieces are plain. -/
theorem isPlain_of_mem_pieceEdges {i : (Fin D.numCrossings × Bool) ⊕ D.PlainLoop}
    {e : Fin D.numEdges} (he : e ∈ pieceEdges D i) : D.IsPlain e := by
  rcases i with x | S
  · obtain ⟨k, hk, rfl⟩ := he
    exact D.isPlain_iterate hk
  · exact D.isPlain_of_mem_loop he

/-- Every plain segment lies in a piece. -/
theorem exists_mem_pieceEdges {e : Fin D.numEdges} (he : D.IsPlain e) :
    ∃ i, e ∈ pieceEdges D i := by
  classical
  by_cases h : ∃ k x, D.succEdge^[k] (D.strand x) = e
  · obtain ⟨x, hx⟩ := Nat.find_spec h
    have hmin := fun {m} => Nat.find_min h (m := m)
    set k := Nat.find h
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0] at hx
      exact D.not_isPlain_strand x (by rw [← hx] at he; exact he)
    rw [hk'] at hx hmin
    refine ⟨.inl x, k', not_le.1 fun hle => hmin (m := k' - D.arcLength x) (by omega)
      ⟨D.arcEnd x, ?_⟩, hx⟩
    rw [D.strand_arcEnd, ← Function.iterate_add_apply, ← hx,
      show k' - D.arcLength x + (D.arcLength x + 1) = k' + 1 by omega]
  · refine ⟨.inr ⟨{x | Relation.ReflTransGen D.Follows e x}, e, rfl, fun x hx => ?_⟩, .refl⟩
    by_contra hp
    obtain ⟨n, rfl⟩ := D.reflTransGen_follows_iff.1 hx
    obtain ⟨y, hy⟩ := D.not_isPlain_iff.1 hp
    obtain ⟨m, hm⟩ := D.exists_iterate_succEdge e
    have hper : Function.IsPeriodicPt D.succEdge (m + 1) e := hm
    refine h ⟨(m + 1) * n - n, y, ?_⟩
    rw [hy, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))]
    exact hper.mul_const n

/-- A plain segment after a segment of a piece lies in the piece. -/
theorem succEdge_mem_pieceEdges {i : (Fin D.numCrossings × Bool) ⊕ D.PlainLoop}
    {e : Fin D.numEdges} (he : e ∈ pieceEdges D i) (hs : D.IsPlain (D.succEdge e)) :
    D.succEdge e ∈ pieceEdges D i := by
  rcases i with x | S
  · obtain ⟨k, hk, rfl⟩ := he
    rw [← Function.iterate_succ_apply' D.succEdge] at hs ⊢
    refine ⟨k + 1, lt_of_le_of_ne hk fun h => ?_, rfl⟩
    rw [show (k + 1).succ = D.arcLength x + 1 by omega, ← D.strand_arcEnd] at hs
    exact D.not_isPlain_strand _ hs
  · obtain ⟨n, rfl⟩ := (D.mem_loop_iff S e).1 he
    exact (D.mem_loop_iff S _).2 ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩

/-- A segment lies in one piece only. -/
theorem eq_of_mem_pieceEdges {i j : (Fin D.numCrossings × Bool) ⊕ D.PlainLoop}
    {e : Fin D.numEdges} (hi : e ∈ pieceEdges D i) (hj : e ∈ pieceEdges D j) : i = j := by
  have harc : ∀ {x : Fin D.numCrossings × Bool} {k : ℕ} (hk : k < D.arcLength x),
      D.succEdge^[k + 1] (D.strand x) = D.arcSegment ⟨x, k + 1, by omega⟩ := fun _ => rfl
  rcases i with x | S <;> rcases j with y | T
  · obtain ⟨k, hk, rfl⟩ := hi
    obtain ⟨l, hl, h⟩ := hj
    rw [harc hk, harc hl] at h
    exact congrArg (fun p => Sum.inl p.1) (D.arcSegment_injective h).symm
  · obtain ⟨k, hk, rfl⟩ := hi
    exact absurd hj (harc hk ▸ D.arcSegment_not_mem _ T)
  · obtain ⟨k, hk, rfl⟩ := hj
    exact absurd hi (harc hk ▸ D.arcSegment_not_mem _ S)
  · exact congrArg Sum.inr (D.loop_ext hi hj)

/-- Two plain segments with a common point lie in one piece. -/
theorem eq_of_mem_seg {i j : (Fin D.numCrossings × Bool) ⊕ D.PlainLoop}
    {e e' : Fin D.numEdges} (hi : e ∈ pieceEdges D i) (hj : e' ∈ pieceEdges D j) {z : ℝ × ℝ}
    (hz : z ∈ edgePoints D e) (hz' : z ∈ edgePoints D e') : i = j := by
  rcases eq_or_follow_of_isPlain (isPlain_of_mem_pieceEdges hi) hz hz' with
    rfl | ⟨-, h⟩ | ⟨-, h⟩
  · exact eq_of_mem_pieceEdges hi hj
  · obtain rfl := D.follows_iff.1 h
    exact eq_of_mem_pieceEdges (succEdge_mem_pieceEdges hi (isPlain_of_mem_pieceEdges hj)) hj
  · obtain rfl := D.follows_iff.1 h
    exact eq_of_mem_pieceEdges hi (succEdge_mem_pieceEdges hj (isPlain_of_mem_pieceEdges hi))

/-- Different pieces are disjoint. -/
theorem disjoint_plainPiece {i j : (Fin D.numCrossings × Bool) ⊕ D.PlainLoop} (hij : i ≠ j) :
    Disjoint (plainPiece D i) (plainPiece D j) := disjoint_left.2 fun z hz hz' => by
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
  obtain ⟨e', he', hze'⟩ := mem_iUnion₂.1 hz'
  exact hij (eq_of_mem_seg he he' hze hze')

/-- The pieces make up the plain segments. -/
theorem iUnion_plainPiece : ⋃ i, plainPiece D i = plainSupport D := by
  refine Subset.antisymm (iUnion_subset fun i => iUnion₂_subset fun e he =>
    subset_biUnion_of_mem (u := edgePoints D) (isPlain_of_mem_pieceEdges he)) fun z hz => ?_
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
  obtain ⟨i, hi⟩ := exists_mem_pieceEdges he
  exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨e, hi, hze⟩⟩

/-- **The arcs.**  The plain segments between two crossings form an arc between their corners. -/
theorem isArc_plainPiece {x : Fin D.numCrossings × Bool} (hx : 0 < D.arcLength x) :
    IsArc (plainPiece D (.inl x)) (D.head (D.strand x)) (D.tail (D.strand (D.arcEnd x))) := by
  obtain ⟨m, hm⟩ : ∃ m, D.arcLength x = m + 1 := ⟨D.arcLength x - 1, by omega⟩
  have hplain : ∀ k ≤ m, D.IsPlain (D.succEdge^[k] (D.succEdge (D.strand x))) := fun k hk => by
    rw [← Function.iterate_succ_apply]
    exact D.isPlain_iterate (by omega)
  have hlast : D.succEdge^[m + 1] (D.succEdge (D.strand x)) = D.strand (D.arcEnd x) := by
    rw [← Function.iterate_succ_apply, D.strand_arcEnd, hm]
  have harc := isArc_run hplain fun k hk l hl h => by
    simp only [mem_Iic] at hk hl h
    have hne : ∀ {k l : ℕ}, k ≤ m → l ≤ m → D.succEdge^[k] (D.succEdge (D.strand x)) =
        D.succEdge^[l] (D.succEdge (D.strand x)) → k = l := fun {k l} hk hl h => by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at h
      have := D.arcSegment_injective (a₁ := ⟨x, k + 1, by omega⟩) (a₂ := ⟨x, l + 1, by omega⟩) h
      simpa using this
    rcases Nat.lt_or_eq_of_le hk with hk' | rfl <;> rcases Nat.lt_or_eq_of_le hl with hl' | rfl
    · exact hne (by omega) (by omega) h
    · rw [hlast] at h
      exact absurd (h ▸ hplain k (by omega)) (D.not_isPlain_strand _)
    · rw [hlast] at h
      exact absurd (h ▸ hplain l (by omega)) (D.not_isPlain_strand _)
    · rfl
  have hset : plainPiece D (.inl x) =
      ⋃ k ≤ m, edgePoints D (D.succEdge^[k] (D.succEdge (D.strand x))) := by
    ext z
    simp only [plainPiece, pieceEdges, Sum.elim_inl, hm, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hz⟩
      exact ⟨k, by omega, hz⟩
    · rintro ⟨k, hk, hz⟩
      exact ⟨_, ⟨k, by omega, rfl⟩, hz⟩
  rw [hset]
  convert harc using 1
  · exact (D.tail_succEdge _).symm
  · rw [← hlast, Function.iterate_succ_apply', D.tail_succEdge]

/-- **The closed curves.**  A component without crossings is a Jordan curve. -/
theorem isJordanCurve_plainPiece (S : D.PlainLoop) : IsJordanCurve (plainPiece D (.inr S)) := by
  set e := D.loopBase S with he
  have hmem : ∀ k, D.succEdge^[k] e ∈ S.1 := fun k => (D.mem_loop_iff S _).2 ⟨k, rfl⟩
  have hplain : ∀ k, D.IsPlain (D.succEdge^[k] e) := fun k => D.isPlain_of_mem_loop (hmem k)
  have hper : D.succEdge^[D.loopLength S] e = e := Function.isPeriodicPt_minimalPeriod _ _
  have hinj : InjOn (fun k => D.succEdge^[k] e) (Iio (D.loopLength S)) :=
    Function.iterate_injOn_Iio_minimalPeriod
  obtain ⟨m, hm⟩ : ∃ m, D.loopLength S = m + 2 := by
    have h0 := D.loopLength_pos S
    rcases Nat.lt_or_ge 1 (D.loopLength S) with h | h
    · exact ⟨D.loopLength S - 2, by omega⟩
    · have h1 : D.loopLength S = 1 := by omega
      rw [h1] at hper
      have h2 := D.tail_succEdge e
      rw [show D.succEdge e = e from hper] at h2
      exact absurd h2 (D.tail_ne_head e)
  rw [hm] at hper hinj
  have hlast : D.succEdge (D.succEdge^[m + 1] e) = e := by
    rw [← Function.iterate_succ_apply' D.succEdge]
    exact hper
  have hnext : D.tail (D.succEdge^[m + 1] e) = D.head (D.succEdge^[m] e) := by
    rw [Function.iterate_succ_apply']
    exact D.tail_succEdge _
  have hend : D.head (D.succEdge^[m + 1] e) = D.tail e := by
    rw [← D.tail_succEdge, hlast]
  have hset : plainPiece D (.inr S) =
      (⋃ k ≤ m, edgePoints D (D.succEdge^[k] e)) ∪ edgePoints D (D.succEdge^[m + 1] e) := by
    rw [← biUnion_le_succ (fun k => edgePoints D (D.succEdge^[k] e))]
    ext z
    simp only [plainPiece, pieceEdges, Sum.elim_inr, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨f, hf, hz⟩
      obtain ⟨n, rfl⟩ := (D.mem_loop_iff S f).1 hf
      refine ⟨n % (m + 2), by have := Nat.mod_lt n (show 0 < m + 2 by omega); omega, ?_⟩
      have h1 : Function.IsPeriodicPt D.succEdge (m + 2) e := hper
      rwa [h1.iterate_mod_apply]
    · rintro ⟨k, -, hz⟩
      exact ⟨_, hmem k, hz⟩
  rw [hset]
  refine (isArc_run (fun k _ => hplain k) (hinj.mono fun k hk => ?_)).isJordanCurve_union
    (q := D.head (D.succEdge^[m] e)) (hnext ▸ hend ▸ isArc_segment (D.tail_ne_head _))
    (Subset.antisymm ?_ ?_)
  · simp only [mem_Iic] at hk
    exact mem_Iio.2 (by omega)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
    rcases eq_or_follow_of_isPlain (hplain k) hzk hz' with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · have := hinj (mem_Iio.2 (by omega)) (mem_Iio.2 (by omega)) h
      omega
    · have h1 : D.succEdge^[k + 1] e = D.succEdge^[m + 1] e := by
        rw [Function.iterate_succ_apply']
        exact D.follows_iff.1 h'
      have := hinj (mem_Iio.2 (by omega)) (mem_Iio.2 (by omega)) h1
      obtain rfl : k = m := by omega
      exact .inr h
    · have h1 : D.succEdge^[0] e = D.succEdge^[k] e := hlast.symm.trans (D.follows_iff.1 h')
      have := hinj (mem_Iio.2 (by omega)) (mem_Iio.2 (by omega)) h1
      subst this
      exact .inl h
  · rintro z (rfl | rfl)
    · exact ⟨mem_iUnion₂.2 ⟨0, Nat.zero_le _, left_mem_segment ℝ _ _⟩,
        hend ▸ right_mem_segment ℝ _ _⟩
    · exact ⟨mem_iUnion₂.2 ⟨m, le_rfl, right_mem_segment ℝ _ _⟩, hnext ▸ left_mem_segment ℝ _ _⟩

/-- The quadrilateral of a crossing meets a plain segment at an end next to a segment of a
crossing. -/
theorem exists_of_mem_hull {c : Fin D.numCrossings} {e : Fin D.numEdges} (he : D.IsPlain e)
    {z : ℝ × ℝ} (hz : z ∈ convexHull ℝ (TraceMatching.corners D c)) (hze : z ∈ edgePoints D e) :
    (∃ f, ¬ D.IsPlain f ∧ D.succEdge f = e ∧ z = D.head f) ∨
      ¬ D.IsPlain (D.succEdge e) ∧ z = D.head e := by
  obtain ⟨h, h'⟩ := D.quad_edge c e (Ne.symm (he c).1) (Ne.symm (he c).2) ⟨hz, hze⟩
  obtain ⟨f, hf, hzf⟩ := exists_end_of_mem_corners h
  have hf' := not_isPlain hf
  rcases hzf with rfl | rfl <;> rcases h' with h' | h'
  · obtain ⟨q, hq, -⟩ := D.existsUnique_prev e
    exact absurd ((D.existsUnique_next q).unique hq.symm (h'.trans hq.symm) ▸ he) hf'
  · obtain rfl := D.follows_iff.1 h'
    exact .inr ⟨hf', h'⟩
  · exact .inl ⟨f, hf', D.follows_iff.1 h'.symm, rfl⟩
  · exact absurd (D.head_injective h' ▸ he) hf'

/-- The quadrilaterals of the crossings meet an arc in its ends. -/
theorem mem_ends_of_mem_hull {c : Fin D.numCrossings} {x : Fin D.numCrossings × Bool} {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ (TraceMatching.corners D c)) (hzx : z ∈ plainPiece D (.inl x)) :
    z = D.head (D.strand x) ∨ z = D.tail (D.strand (D.arcEnd x)) := by
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hzx
  have hp := isPlain_of_mem_pieceEdges he
  obtain ⟨k, hk, rfl⟩ := he
  rcases exists_of_mem_hull hp hz hze with ⟨f, hf, hfe, rfl⟩ | ⟨hs, rfl⟩
  · rw [Function.iterate_succ_apply'] at hfe
    obtain rfl := D.succEdge.injective hfe
    rcases k with _ | k
    · exact .inl rfl
    · exact absurd (D.isPlain_iterate (by omega)) hf
  · right
    rw [← Function.iterate_succ_apply' D.succEdge] at hs
    have hk' : k + 1 = D.arcLength x := by
      by_contra h
      exact hs (D.isPlain_iterate (by omega))
    rw [D.strand_arcEnd, ← hk', Function.iterate_succ_apply' _ (k + 1), D.tail_succEdge]

/-- The quadrilaterals of the crossings miss the closed curves. -/
theorem notMem_hull_of_mem {c : Fin D.numCrossings} {S : D.PlainLoop} {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ (TraceMatching.corners D c)) : z ∉ plainPiece D (.inr S) := fun hzS => by
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hzS
  rcases exists_of_mem_hull (isPlain_of_mem_pieceEdges he) hz hze with
    ⟨f, hf, rfl, -⟩ | ⟨hs, -⟩
  · obtain ⟨n, hn⟩ := (D.mem_loop_iff S _).1 he
    obtain ⟨m, hm⟩ := D.exists_iterate_succEdge f
    refine hf (D.isPlain_of_mem_loop (S := S) ((D.mem_loop_iff S f).2 ⟨m + n, ?_⟩))
    rw [Function.iterate_add_apply, hn, ← Function.iterate_succ_apply, hm]
  · obtain ⟨n, rfl⟩ := (D.mem_loop_iff S _).1 he
    exact hs (D.isPlain_of_mem_loop (S := S) ((D.mem_loop_iff S _).2
      ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩))

end FoamCat
