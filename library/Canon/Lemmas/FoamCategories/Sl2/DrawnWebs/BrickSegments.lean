/-
The segments of the web given by heights on all bricks.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.SegmentEnds
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWeb

/-!
# Brick webs as drawn webs

Heights on all bricks of `GlFoam.Brick` give a web in the whole plane: a segment of the grid is
present if the heights on its two sides differ.

* `FoamCat.Sl2.brickSegments`: the segments of the web.
* `FoamCat.Sl2.isEmbedded_brickSegments`: they meet only in common ends.
* `FoamCat.Sl2.isStrandPoint_brickSegments_iff`: the points inside strands are those that are not
  vertices.
-/

open Set GlFoam.Brick

namespace FoamCat.Sl2

variable (W : ℤ × ℤ → ℤ)

/-- The segments of the web with the heights `W` on all bricks. As in `GlFoam.Brick.web` the higher
side is on the left of a segment, and the difference is its thickness. -/
def brickSegments : ThickSegments where
  Index := {s : Segment // W (leftBrick s) ≠ W (rightBrick s)}
  tail s := point (if W (rightBrick s) < W (leftBrick s) then start s else finish s)
  head s := point (if W (rightBrick s) < W (leftBrick s) then finish s else start s)
  thickness s := (W (leftBrick s) - W (rightBrick s)).natAbs

/-- The vertices of the web: all three segments of the grid are present there. -/
def brickVertices : Set (ℝ × ℝ) :=
  point '' {c | ∀ s ∈ segmentsAt c, W (leftBrick s) ≠ W (rightBrick s)}

variable {W}

/-- The points of a segment. -/
theorem carrier_brickSegments (e : (brickSegments W).Index) :
    (brickSegments W).carrier e = segment ℝ (point (start e.1)) (point (finish e.1)) := by
  unfold ThickSegments.carrier brickSegments
  dsimp only
  split_ifs
  · rfl
  · exact segment_symm ..

/-- There are finitely many segments of the grid near every point. -/
theorem locallyFinite_segment :
    LocallyFinite fun s : Segment => segment ℝ (point (start s)) (point (finish s)) := by
  intro z
  have hinj : Function.Injective fun s : Segment => (start s, s.2) := by
    rintro ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ h
    obtain ⟨h, rfl⟩ := Prod.ext_iff.1 h
    fin_cases k <;> simp [start] at h ⊢ <;> omega
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos,
    ((((finite_Icc ⌊z.1 - 2⌋ ⌈z.1 + 1⌉).prod (finite_Icc ⌊z.2 - 2⌋ ⌈z.2 + 1⌉)).prod
      finite_univ).preimage hinj.injOn).subset fun s ⟨w, hw, hwz⟩ => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_segment_bounds hw
  have h₅ : (finish s).1 ≤ (start s).1 + 1 ∧ (finish s).2 ≤ (start s).2 + 1 := by
    obtain ⟨p, k⟩ := s
    fin_cases k <;> simp [start, finish]
  have h₆ : ((finish s).1 : ℝ) ≤ (start s).1 + 1 ∧ ((finish s).2 : ℝ) ≤ (start s).2 + 1 := by
    exact_mod_cast h₅
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hwz
  simp only [mem_preimage, mem_prod, mem_Icc, mem_univ, and_true]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Int.floor_le_iff.2 (by linarith)
  · exact Int.le_ceil_iff.2 (by linarith)
  · exact Int.floor_le_iff.2 (by linarith)
  · exact Int.le_ceil_iff.2 (by linarith)

/-- **The segments of a brick web meet only in common ends.** -/
theorem isEmbedded_brickSegments (W : ℤ × ℤ → ℤ) : (brickSegments W).IsEmbedded where
  locallyFinite := by
    rw [funext carrier_brickSegments]
    exact locallyFinite_segment.comp_injective Subtype.val_injective
  tail_ne_head e h := by
    have h := point_injective h
    split_ifs at h
    exacts [start_ne_finish e.1 h, start_ne_finish e.1 h.symm]
  meet e f hef := by
    have h (e : (brickSegments W).Index) : ({(brickSegments W).tail e, (brickSegments W).head e} :
        Set (ℝ × ℝ)) = {point (start e.1), point (finish e.1)} := by
      unfold brickSegments
      dsimp only
      split_ifs
      exacts [rfl, pair_comm ..]
    rw [carrier_brickSegments, carrier_brickSegments, h, h]
    exact segment_inter fun h => hef (Subtype.ext h)

/-- The segments at a grid point in the middle of the left side of a brick. -/
theorem segmentsAt_middle (i j : ℤ) :
    segmentsAt (i, i + 2 * j) = {((i, j), 1), ((i, j), 2), ((i - 1, j + 1), 0)} := by
  rw [segmentsAt, if_pos (by simp)]
  simp

/-- The segments at the lower left corner of a brick. -/
theorem segmentsAt_corner (i j : ℤ) :
    segmentsAt (i, i + 2 * j - 1) = {((i, j), 0), ((i, j), 1), ((i, j - 1), 2)} := by
  rw [segmentsAt, if_neg (by simp; omega), show (i + 2 * j - 1 - i + 1) / 2 = j by omega]

/-- A grid point is of one of the two kinds. -/
theorem exists_eq_middle_or_corner (i y : ℤ) : ∃ j, y = i + 2 * j ∨ y = i + 2 * j - 1 :=
  ⟨(y - i + 1) / 2, by omega⟩

/-- Around a grid point there are three bricks, and a segment between each of them and the next
one. -/
theorem exists_bricks (c : ℤ × ℤ) : ∃ (s : Fin 3 → Segment) (p : Fin 3 → ℤ × ℤ),
    (∀ t, t ∈ segmentsAt c ↔ ∃ k, s k = t) ∧ s.Injective ∧ ∀ k,
      start (s k) = c ∧ leftBrick (s k) = p (k + 1) ∧ rightBrick (s k) = p k ∨
        finish (s k) = c ∧ leftBrick (s k) = p k ∧ rightBrick (s k) = p (k + 1) := by
  obtain ⟨i, y⟩ := c
  obtain ⟨j, rfl | rfl⟩ := exists_eq_middle_or_corner i y
  · refine ⟨![((i, j), 1), ((i, j), 2), ((i - 1, j + 1), 0)], ![(i - 1, j), (i, j), (i - 1, j + 1)],
      fun t => ?_, ?_, fun k => ?_⟩
    · rw [segmentsAt_middle]
      simp [Fin.exists_fin_succ, eq_comm]
    · intro k k' h
      fin_cases k <;> fin_cases k' <;> simp_all
    · fin_cases k <;> simp [start, finish, leftBrick, rightBrick]
      omega
  · refine ⟨![((i, j), 0), ((i, j), 1), ((i, j - 1), 2)], ![(i, j - 1), (i, j), (i - 1, j)],
      fun t => ?_, ?_, fun k => ?_⟩
    · rw [segmentsAt_corner]
      simp [Fin.exists_fin_succ, eq_comm]
    · intro k k' h
      fin_cases k <;> fin_cases k' <;> simp_all
    · fin_cases k <;> simp [start, finish, leftBrick, rightBrick]
      omega

/-- Around a grid point there are three heights. The segments that start there are those before
which the height rises, and the segments that end there are those before which it falls. -/
theorem exists_heights (W : ℤ × ℤ → ℤ) (c : ℤ × ℤ) : ∃ (s : Fin 3 → Segment) (w : Fin 3 → ℤ),
    (∀ t, t ∈ segmentsAt c ↔ ∃ k, s k = t) ∧ s.Injective ∧
      (∀ k, (W (leftBrick (s k)) - W (rightBrick (s k))).natAbs = (w (k + 1) - w k).natAbs) ∧
      (fun e : (brickSegments W).Index => e.1) '' {e | (brickSegments W).tail e = point c} =
        s '' {k | w k < w (k + 1)} ∧
      (fun e : (brickSegments W).Index => e.1) '' {e | (brickSegments W).head e = point c} =
        s '' {k | w (k + 1) < w k} := by
  obtain ⟨s, p, hs, hi, hp⟩ := exists_bricks c
  have hk (e : (brickSegments W).Index) {k : Fin 3} (hk : s k = e.1) :
      ((brickSegments W).tail e = point c ↔ W (p k) < W (p (k + 1))) ∧
        ((brickSegments W).head e = point c ↔ W (p (k + 1)) < W (p k)) := by
    have h₁ := e.2
    have h₂ := start_ne_finish e.1
    unfold brickSegments
    dsimp only
    rw [point_injective.eq_iff, point_injective.eq_iff]
    rcases hk ▸ hp k with ⟨rfl, h₃, h₄⟩ | ⟨rfl, h₃, h₄⟩ <;> rw [h₃, h₄] at h₁ ⊢ <;>
      split_ifs with h₅ <;> simp [h₅, h₂, h₂.symm] <;> omega
  have hat (e : (brickSegments W).Index) (h : (brickSegments W).tail e = point c ∨
      (brickSegments W).head e = point c) : ∃ k, s k = e.1 := by
    refine (hs _).1 (mem_segmentsAt.2 ?_)
    unfold brickSegments at h
    dsimp only at h
    rw [point_injective.eq_iff, point_injective.eq_iff] at h
    split_ifs at h
    exacts [h, h.symm]
  have hj (k : Fin 3) : (W (leftBrick (s k)) - W (rightBrick (s k))).natAbs =
      (W (p (k + 1)) - W (p k)).natAbs := by
    rcases hp k with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ <;> rw [h₁, h₂]
    rw [← Int.natAbs_neg, neg_sub]
  refine ⟨s, fun k => W (p k), hs, hi, hj, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨k, h⟩ := hat e (.inl he)
    exact ⟨k, (hk e h).1.1 he, h⟩
  · rintro _ ⟨k, h, rfl⟩
    have h : W (p k) < W (p (k + 1)) := h
    exact ⟨⟨s k, fun h' => by have := hj k; omega⟩, (hk _ rfl).1.2 h, rfl⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨k, h⟩ := hat e (.inr he)
    exact ⟨k, (hk e h).2.1 he, h⟩
  · rintro _ ⟨k, h, rfl⟩
    have h : W (p (k + 1)) < W (p k) := h
    exact ⟨⟨s k, fun h' => by have := hj k; omega⟩, (hk _ rfl).2.2 h, rfl⟩

/-- If two of three heights are equal, the heights rise once and fall once, by the same amount. -/
theorem heights_cases {w : Fin 3 → ℤ} {k₀ : Fin 3} (h : w (k₀ + 1) = w k₀) (k k' : Fin 3) :
    (w k < w (k + 1) → w k' < w (k' + 1) → k = k') ∧
      (w (k + 1) < w k → w (k' + 1) < w k' → k = k') ∧
      (w (k + 1) < w k → w k' < w (k' + 1) →
        (w (k + 1) - w k).natAbs = (w (k' + 1) - w k').natAbs) := by
  fin_cases k₀ <;> fin_cases k <;> fin_cases k' <;> simp at h ⊢ <;> omega

/-- The ends of the segments are grid points. -/
theorem exists_end_eq_point (e : (brickSegments W).Index) :
    (∃ c, (brickSegments W).point e 0 = point c) ∧ ∃ c, (brickSegments W).point e 1 = point c :=
  ⟨⟨_, AffineMap.lineMap_apply_zero _ _⟩, ⟨_, AffineMap.lineMap_apply_one _ _⟩⟩

/-- **The points inside strands** are those that are not vertices. -/
theorem isStrandPoint_brickSegments_iff {z : ℝ × ℝ} (hz : z ∈ (brickSegments W).support) :
    (brickSegments W).IsStrandPoint z ↔ z ∉ brickVertices W := by
  have hS := isEmbedded_brickSegments W
  by_cases hc : ∃ c, z = point c
  swap
  · obtain ⟨e, he⟩ := mem_iUnion.1 hz
    obtain ⟨t, ht, rfl⟩ := ThickSegments.mem_carrier.1 he
    refine iff_of_true (hS.isStrandPoint ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩) ?_
    · rintro rfl
      exact hc (exists_end_eq_point e).1
    · rintro rfl
      exact hc (exists_end_eq_point e).2
    · rintro ⟨c, -, h⟩
      exact hc ⟨c, h.symm⟩
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨s, w, hs, hi, hw, h₀, h₁⟩ := exists_heights W c
  -- the segments that start and end at the point
  have hend (e : (brickSegments W).Index) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (h : (brickSegments W).point e t = point c) :
      t = 0 ∧ (brickSegments W).tail e = point c ∨ t = 1 ∧ (brickSegments W).head e = point c := by
    have h₂ : point c = (brickSegments W).tail e ∨ point c = (brickSegments W).head e := by
      have h₃ := ThickSegments.mem_carrier.2 ⟨t, ht, h⟩
      rw [carrier_brickSegments] at h₃
      unfold brickSegments
      dsimp only
      have h₄ := eq_end_of_point_mem h₃
      split_ifs
      exacts [h₄.imp (congrArg point) (congrArg point),
        h₄.symm.imp (congrArg point) (congrArg point)]
    refine h₂.imp (fun h₂ => ⟨hS.point_injective e ?_, h₂.symm⟩) fun h₂ =>
      ⟨hS.point_injective e ?_, h₂.symm⟩
    exacts [h.trans (h₂.trans (ThickSegments.point_zero e).symm),
      h.trans (h₂.trans (ThickSegments.point_one e).symm)]
  have hvert : point c ∈ brickVertices W ↔ ∀ k, w (k + 1) ≠ w k := by
    rw [brickVertices, point_injective.mem_set_image]
    simp only [mem_ofPred_eq, hs, forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun k => ?_
    have := hw k
    omega
  have hout {e : (brickSegments W).Index} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
      (h : (brickSegments W).point e t = point c) : ∃ k, w k < w (k + 1) ∧ s k = e.1 :=
    h₀.subset ⟨e, ((hend e (Ico_subset_Icc_self ht) h).resolve_right fun h => ht.2.ne h.1).2, rfl⟩
  have hin {e : (brickSegments W).Index} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
      (h : (brickSegments W).point e t = point c) : ∃ k, w (k + 1) < w k ∧ s k = e.1 :=
    h₁.subset ⟨e, ((hend e (Ioc_subset_Icc_self ht) h).resolve_left fun h => ht.1.ne' h.1).2, rfl⟩
  rw [hvert]
  constructor
  · intro h h'
    obtain ⟨k, k', hne, h₂⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k => decide (w k < w (k + 1))) (by simp)
    rw [decide_eq_decide] at h₂
    refine hne (hi ?_)
    by_cases h₃ : w k < w (k + 1)
    · have key (k : Fin 3) (h₃ : w k < w (k + 1)) : ∃ e : (brickSegments W).Index,
          (brickSegments W).point e 0 = point c ∧ e.1 = s k := by
        simp only [ThickSegments.point_zero]
        exact h₀.superset ⟨k, h₃, rfl⟩
      obtain ⟨e, he, hk⟩ := key k h₃
      obtain ⟨f, hf, hk'⟩ := key k' (h₂.1 h₃)
      rw [← hk, ← hk', h.out_eq e f 0 (by simp) 0 (by simp) he hf]
    · have key (k : Fin 3) (h₃ : ¬w k < w (k + 1)) : ∃ e : (brickSegments W).Index,
          (brickSegments W).point e 1 = point c ∧ e.1 = s k := by
        simp only [ThickSegments.point_one]
        exact h₁.superset ⟨k, (not_lt.1 h₃).lt_of_ne (h' k), rfl⟩
      obtain ⟨e, he, hk⟩ := key k h₃
      obtain ⟨f, hf, hk'⟩ := key k' (mt h₂.2 h₃)
      rw [← hk, ← hk', h.in_eq e f 1 (by simp) 1 (by simp) he hf]
  · intro h
    push Not at h
    obtain ⟨k₀, h₂⟩ := h
    refine ⟨fun e f t ht t' ht' he hf => ?_, fun e f t ht t' ht' he hf => ?_,
      fun e f t ht t' ht' he hf => ?_⟩
    · obtain ⟨k, h₃, h₄⟩ := hout ht he
      obtain ⟨k', h₃', h₄'⟩ := hout ht' hf
      exact Subtype.ext (by rw [← h₄, ← h₄', (heights_cases h₂ k k').1 h₃ h₃'])
    · obtain ⟨k, h₃, h₄⟩ := hin ht he
      obtain ⟨k', h₃', h₄'⟩ := hin ht' hf
      exact Subtype.ext (by rw [← h₄, ← h₄', (heights_cases h₂ k k').2.1 h₃ h₃'])
    · obtain ⟨k, h₃, h₄⟩ := hin ht he
      obtain ⟨k', h₃', h₄'⟩ := hout ht' hf
      change (W (leftBrick e.1) - W (rightBrick e.1)).natAbs =
        (W (leftBrick f.1) - W (rightBrick f.1)).natAbs
      rw [← h₄, ← h₄', hw, hw, (heights_cases h₂ k k').2.2 h₃ h₃']

end FoamCat.Sl2
