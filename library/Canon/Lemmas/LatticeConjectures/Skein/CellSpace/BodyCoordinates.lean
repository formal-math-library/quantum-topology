import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.BandModel

/-!
# Coordinates of a tetrahedron near the one-skeleton

In a tetrahedron of a flag, with corners at the barycentres of the vertex, the edge, the two-cell
and the three-cell, the sum of the last two coordinates measures the distance from the
one-skeleton. The part up to `innerLevel` is the inner body; the points up to `1 / 2` are moved
down to it along the segments from the edge of the first two corners to the opposite one. In the
inner body the half at the vertex is a cone from the vertex over the link.

## Main definitions

* `LatticeConjectures.Skein.bodyLevel`: the levels.
* `LatticeConjectures.Skein.loweredPoint`: the point moved down to the inner body.
* `LatticeConjectures.Skein.vertexRadius`, `LatticeConjectures.Skein.linkVector`: the cone at the
  vertex.

## Main results

* `LatticeConjectures.Skein.linkVector_spec`: the cone coordinates determine the point.
* `LatticeConjectures.Skein.exists_coneCoords`: every pair of cone coordinates occurs.
-/

noncomputable section

namespace LatticeConjectures.Skein

open Set

/-- The level of the body whose frontier is met at the sum `s` of the last two coordinates. -/
def bodyLevel (s : ℝ) : ℝ :=
  5 / 8 + 5 / 8 * max 0 (s - innerLevel)

/-- The level varies continuously. -/
theorem continuous_bodyLevel : Continuous bodyLevel :=
  continuous_const.add (continuous_const.mul
    (continuous_const.max (continuous_id.sub continuous_const)))

/-- In the inner body the level is the lowest one. -/
theorem bodyLevel_of_le {s : ℝ} (hs : s ≤ innerLevel) : bodyLevel s = 5 / 8 := by
  rw [bodyLevel, max_eq_left (by linarith), mul_zero, add_zero]

/-- The levels up to the sum `1 / 2`. -/
theorem bodyLevel_mem {s : ℝ} (hs : s ≤ 1 / 2) : bodyLevel s ∈ Icc (5 / 8 : ℝ) (11 / 16) := by
  have h : max 0 (s - innerLevel) ≤ 1 / 10 := max_le (by norm_num) (by rw [innerLevel]; linarith)
  have h' : 0 ≤ max 0 (s - innerLevel) := le_max_left _ _
  rw [bodyLevel]
  constructor <;> linarith

/-- The last level. -/
theorem bodyLevel_half : bodyLevel (1 / 2) = 11 / 16 := by
  rw [bodyLevel, innerLevel, max_eq_right (by norm_num)]
  norm_num

/-- The level increases. -/
theorem monotone_bodyLevel : Monotone bodyLevel := fun a b hab => by
  simp only [bodyLevel]
  linarith [max_le_max le_rfl (sub_le_sub_right hab innerLevel) (a := (0 : ℝ))]

/-- Beyond the inner body the level increases strictly. -/
theorem bodyLevel_lt {s r : ℝ} (hr : innerLevel ≤ r) (hsr : r < s) :
    bodyLevel r < bodyLevel s := by
  rw [bodyLevel, bodyLevel, max_eq_right (by linarith), max_eq_right (by linarith)]
  linarith

/-- Every level is that of one sum from `innerLevel` to `1 / 2`. -/
theorem exists_bodyLevel_eq {h : ℝ} (hh : h ∈ Icc (5 / 8 : ℝ) (11 / 16)) :
    ∃ r ∈ Icc innerLevel (1 / 2), bodyLevel r = h := by
  refine ⟨innerLevel + 8 / 5 * (h - 5 / 8), ⟨?_, ?_⟩, ?_⟩
  · linarith [hh.1]
  · rw [innerLevel]; linarith [hh.2]
  · rw [bodyLevel, max_eq_right (by linarith [hh.1])]; ring

/-- The sum of the coordinates of two-cell and three-cell. -/
def levelSum (t : stdSimplex ℝ (Fin 4)) : ℝ :=
  t.1 2 + t.1 3

/-- The sum is continuous. -/
theorem continuous_levelSum : Continuous levelSum :=
  (SimplexGluing.continuous_simplexCoord 2).add (SimplexGluing.continuous_simplexCoord 3)

/-- The four coordinates add up to one. -/
theorem coordinates_add (t : stdSimplex ℝ (Fin 4)) : t.1 0 + t.1 1 + levelSum t = 1 := by
  have h := t.2.2
  rw [Fin.sum_univ_four] at h
  rw [levelSum]
  linarith

/-- The sum is not negative. -/
theorem levelSum_nonneg (t : stdSimplex ℝ (Fin 4)) : 0 ≤ levelSum t :=
  add_nonneg (t.2.1 2) (t.2.1 3)

/-- The factors by which the coordinates of a point are multiplied to move it down. -/
def lowerFactor (s : ℝ) : Fin 4 → ℝ :=
  ![(1 - min s innerLevel) / (1 - s), (1 - min s innerLevel) / (1 - s),
    innerLevel / max s innerLevel, innerLevel / max s innerLevel]

/-- The factor of the last two coordinates moves the sum down. -/
theorem mul_lowerFactor_last (s : ℝ) : s * (innerLevel / max s innerLevel) = min s innerLevel := by
  rcases le_total s innerLevel with h | h
  · rw [max_eq_right h, min_eq_left h, div_self (by norm_num [innerLevel]), mul_one]
  · have : innerLevel ≠ 0 := by norm_num [innerLevel]
    rw [max_eq_left h, min_eq_right h, mul_div_cancel₀]
    intro h0
    rw [h0, innerLevel] at h
    norm_num at h

/-- The moved coordinates lie in the simplex. -/
theorem lowerFactor_mul_mem (t : stdSimplex ℝ (Fin 4)) (h : levelSum t < 1) :
    (fun i => lowerFactor (levelSum t) i * t.1 i) ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => mul_nonneg ?_ (t.2.1 i), ?_⟩
  · have h₁ : 0 ≤ (1 - min (levelSum t) innerLevel) / (1 - levelSum t) :=
      div_nonneg (by linarith [min_le_left (levelSum t) innerLevel]) (by linarith)
    have h₂ : 0 ≤ innerLevel / max (levelSum t) innerLevel :=
      div_nonneg (by norm_num [innerLevel]) ((levelSum_nonneg t).trans (le_max_left _ _))
    fin_cases i <;> simp [lowerFactor, h₁, h₂]
  · rw [Fin.sum_univ_four]
    simp only [lowerFactor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h₁ := coordinates_add t
    have h₂ := mul_lowerFactor_last (levelSum t)
    have h₃ : (1 - min (levelSum t) innerLevel) / (1 - levelSum t) * (t.1 0 + t.1 1) =
        1 - min (levelSum t) innerLevel := by
      rw [show t.1 0 + t.1 1 = 1 - levelSum t by linarith, div_mul_cancel₀ _ (by linarith)]
    rw [levelSum] at h₁ h₂ h₃ ⊢
    linarith

open Classical in
/-- The point moved down to the inner body. -/
def loweredPoint (t : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  if h : levelSum t < 1 then ⟨fun i => lowerFactor (levelSum t) i * t.1 i, lowerFactor_mul_mem t h⟩
  else t

/-- The coordinates of the moved point. -/
theorem loweredPoint_val {t : stdSimplex ℝ (Fin 4)} (h : levelSum t < 1) (i : Fin 4) :
    (loweredPoint t).1 i = lowerFactor (levelSum t) i * t.1 i := by
  rw [loweredPoint, dif_pos h]

/-- Moving down is continuous below the sum one. -/
theorem continuousOn_loweredPoint : ContinuousOn loweredPoint {t | levelSum t < 1} := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_pi.2 fun i => ?_)
  refine ContinuousOn.congr (f := fun t : stdSimplex ℝ (Fin 4) =>
    lowerFactor (levelSum t) i * t.1 i) ?_ fun t ht => loweredPoint_val ht i
  refine ContinuousOn.mul ?_ (SimplexGluing.continuous_simplexCoord i).continuousOn
  have hc := continuous_levelSum.continuousOn (s := {t : stdSimplex ℝ (Fin 4) | levelSum t < 1})
  have h₁ : ContinuousOn (fun t => (1 - min (levelSum t) innerLevel) / (1 - levelSum t))
      {t : stdSimplex ℝ (Fin 4) | levelSum t < 1} :=
    (continuousOn_const.sub (continuous_levelSum.min continuous_const).continuousOn).div
      (continuousOn_const.sub hc) fun t ht => (sub_pos.2 (show levelSum t < 1 from ht)).ne'
  have h₂ : ContinuousOn (fun t => innerLevel / max (levelSum t) innerLevel)
      {t : stdSimplex ℝ (Fin 4) | levelSum t < 1} :=
    continuousOn_const.div (continuous_levelSum.max continuous_const).continuousOn fun t _ =>
      (lt_of_lt_of_le (by norm_num [innerLevel]) (le_max_right _ _)).ne'
  fin_cases i <;> simp only [lowerFactor, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> assumption

/-- The sum at the moved point. -/
theorem levelSum_loweredPoint {t : stdSimplex ℝ (Fin 4)} (h : levelSum t < 1) :
    levelSum (loweredPoint t) = min (levelSum t) innerLevel := by
  rw [levelSum, loweredPoint_val h, loweredPoint_val h, ← mul_lowerFactor_last (levelSum t)]
  simp only [lowerFactor, Matrix.cons_val]
  rw [levelSum]
  ring

/-- In the inner body nothing moves. -/
theorem loweredPoint_of_le {t : stdSimplex ℝ (Fin 4)} (h : levelSum t ≤ innerLevel) :
    loweredPoint t = t := by
  have h1 : levelSum t < 1 := h.trans_lt (by norm_num [innerLevel])
  refine Subtype.ext (funext fun i => ?_)
  rw [loweredPoint_val h1, lowerFactor, min_eq_left h, max_eq_right h, div_self (by linarith),
    div_self (by norm_num [innerLevel])]
  fin_cases i <;> simp

/-- Both factors are positive below the sum one. -/
theorem lowerFactor_pos {s : ℝ} (h : s < 1) (i : Fin 4) : 0 < lowerFactor s i := by
  have h₁ : 0 < (1 - min s innerLevel) / (1 - s) :=
    div_pos (by linarith [min_le_left s innerLevel]) (by linarith)
  have h₂ : 0 < innerLevel / max s innerLevel :=
    div_pos (by norm_num [innerLevel])
      (lt_of_lt_of_le (by norm_num [innerLevel]) (le_max_right _ _))
  fin_cases i <;> simp [lowerFactor, h₁, h₂]

/-- Exactly the coordinates that vanish vanish at the moved point. -/
theorem loweredPoint_eq_zero_iff {t : stdSimplex ℝ (Fin 4)} (h : levelSum t < 1) (i : Fin 4) :
    (loweredPoint t).1 i = 0 ↔ t.1 i = 0 := by
  rw [loweredPoint_val h, mul_eq_zero, or_iff_right (lowerFactor_pos h i).ne']

/-- The order of the first two coordinates is kept. -/
theorem loweredPoint_le_iff {t : stdSimplex ℝ (Fin 4)} (h : levelSum t < 1) :
    (loweredPoint t).1 1 ≤ (loweredPoint t).1 0 ↔ t.1 1 ≤ t.1 0 := by
  rw [loweredPoint_val h, loweredPoint_val h,
    show lowerFactor (levelSum t) 1 = lowerFactor (levelSum t) 0 from rfl]
  exact mul_le_mul_iff_of_pos_left (lowerFactor_pos h 0)

/-- The ratio of the first two coordinates is kept. -/
theorem loweredPoint_ratio {t : stdSimplex ℝ (Fin 4)} (h : levelSum t < 1) :
    (loweredPoint t).1 0 / ((loweredPoint t).1 0 + (loweredPoint t).1 1) =
      t.1 0 / (t.1 0 + t.1 1) := by
  rw [loweredPoint_val h, loweredPoint_val h,
    show lowerFactor (levelSum t) 1 = lowerFactor (levelSum t) 0 from rfl, ← mul_add,
    mul_div_mul_left _ _ (lowerFactor_pos h 0).ne']

/-- A point is determined by the moved point and the sum. -/
theorem eq_of_loweredPoint_eq {t t' : stdSimplex ℝ (Fin 4)} (h : levelSum t < 1)
    (hs : levelSum t = levelSum t') (he : loweredPoint t = loweredPoint t') : t = t' := by
  refine Subtype.ext (funext fun i => mul_left_cancel₀ (lowerFactor_pos h i).ne' ?_)
  rw [← loweredPoint_val h, he, loweredPoint_val (hs ▸ h), hs]

/-- A point at the inner level is moved to from every sum up to one. -/
theorem exists_loweredPoint_eq {x : stdSimplex ℝ (Fin 4)} (hx : levelSum x = innerLevel) {r : ℝ}
    (hr : innerLevel ≤ r) (hr1 : r < 1) : ∃ t, levelSum t = r ∧ loweredPoint t = x := by
  have hc := coordinates_add x
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hi : innerLevel < 1 := by norm_num [innerLevel]
  set a := (1 - r) / (1 - innerLevel) with ha
  set b := r / innerLevel with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hb0 : 0 ≤ b := div_nonneg (by linarith) h0.le
  have ha1 : a * (1 - innerLevel) = 1 - r := div_mul_cancel₀ _ (by linarith)
  have hb1 : b * innerLevel = r := div_mul_cancel₀ _ h0.ne'
  let t : stdSimplex ℝ (Fin 4) := ⟨![a * x.1 0, a * x.1 1, b * x.1 2, b * x.1 3], fun i => by
      fin_cases i <;> simp [mul_nonneg, ha0, hb0, x.2.1], by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h₁ : a * (x.1 0 + x.1 1) = a * (1 - innerLevel) := by rw [show x.1 0 + x.1 1 =
      1 - innerLevel by linarith]
    have h₂ : b * (x.1 2 + x.1 3) = b * innerLevel := by rw [← hx, levelSum]
    linarith⟩
  have ht : levelSum t = r := by
    rw [levelSum]
    simp only [t, Matrix.cons_val]
    rw [← mul_add, ← hb1, ← hx, levelSum]
  refine ⟨t, ht, Subtype.ext (funext fun i => ?_)⟩
  rw [loweredPoint_val (ht ▸ hr1), ht, lowerFactor, min_eq_right hr, max_eq_left hr]
  have hne : 1 - r ≠ 0 := by linarith
  have hne' : r ≠ 0 := by linarith
  have hne'' : 1 - innerLevel ≠ 0 := by linarith
  fin_cases i <;> simp [t, ha, hb] <;> field_simp

/-- The coordinates of two-cell and three-cell on the scale of the inner level. -/
def planeCoords (x : stdSimplex ℝ (Fin 4)) : ℝ × ℝ :=
  (x.1 2 / innerLevel, x.1 3 / innerLevel)

/-- The coordinates of the plane add up to the sum on the scale of the inner level. -/
theorem planeCoords_add (x : stdSimplex ℝ (Fin 4)) :
    (planeCoords x).1 + (planeCoords x).2 = levelSum x / innerLevel :=
  (add_div _ _ _).symm

/-- The coordinates of the plane are not negative. -/
theorem planeCoords_nonneg (x : stdSimplex ℝ (Fin 4)) :
    0 ≤ (planeCoords x).1 ∧ 0 ≤ (planeCoords x).2 :=
  ⟨div_nonneg (x.2.1 2) (by norm_num [innerLevel]), div_nonneg (x.2.1 3) (by norm_num [innerLevel])⟩

/-- The radius of a point of the inner body in the cone at the vertex. -/
def vertexRadius (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  max (levelSum x / innerLevel) (1 - x.1 0 + x.1 1)

/-- The share of the edge in the point of the link below a point. -/
def linkShare (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  x.1 1 / (vertexRadius x - levelSum x)

/-- The point of the link below a point of the cone at the vertex. -/
def linkVector (x : stdSimplex ℝ (Fin 4)) : Fin 3 → ℝ :=
  ![1 - (1 - linkShare x) * (levelSum x / innerLevel) / vertexRadius x,
    (1 - linkShare x) * (planeCoords x).1 / vertexRadius x,
    (1 - linkShare x) * (planeCoords x).2 / vertexRadius x]

/-- The radius is continuous. -/
theorem continuous_vertexRadius : Continuous vertexRadius := by
  have h := SimplexGluing.continuous_simplexCoord (ι := Fin 4)
  exact (continuous_levelSum.div_const _).max ((continuous_const.sub (h 0)).add (h 1))

/-- The point is in the cone at the vertex of the inner body. -/
structure IsVertexHalf (x : stdSimplex ℝ (Fin 4)) : Prop where
  levelSum_le : levelSum x ≤ innerLevel
  edge_le : x.1 1 ≤ x.1 0

variable {x : stdSimplex ℝ (Fin 4)}

/-- The radius lies between zero and one, and leaves room for the sum. -/
theorem IsVertexHalf.radius_mem (hx : IsVertexHalf x) :
    vertexRadius x ∈ Icc (0 : ℝ) 1 ∧ levelSum x ≤ innerLevel * vertexRadius x ∧
      2 * x.1 1 ≤ vertexRadius x - levelSum x ∧ vertexRadius x - levelSum x ≥ 0 := by
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hi : innerLevel < 1 := by norm_num [innerLevel]
  have hA : levelSum x / innerLevel ≤ vertexRadius x := le_max_left _ _
  have hB : 1 - x.1 0 + x.1 1 ≤ vertexRadius x := le_max_right _ _
  have hs := levelSum_nonneg x
  have hc := coordinates_add x
  have hA' : levelSum x ≤ innerLevel * vertexRadius x := by
    rwa [div_le_iff₀' h0] at hA
  have hr : 0 ≤ vertexRadius x := le_trans (div_nonneg hs h0.le) hA
  refine ⟨⟨hr, max_le ((div_le_one h0).2 hx.levelSum_le) (by linarith [hx.edge_le])⟩, hA',
    by linarith, ?_⟩
  nlinarith

/-- The share of the edge lies between zero and one half. -/
theorem IsVertexHalf.linkShare_mem (hx : IsVertexHalf x) : linkShare x ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨-, -, h2, h3⟩ := hx.radius_mem
  refine ⟨div_nonneg (x.2.1 1) h3, ?_⟩
  rcases h3.lt_or_eq with h | h
  · rw [linkShare, div_le_iff₀ h]
    linarith
  · rw [linkShare, ← h, div_zero]
    norm_num

/-- The point of the link lies in the triangle. -/
theorem IsVertexHalf.linkVector_mem (hx : IsVertexHalf x) :
    linkVector x ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨⟨hr, -⟩, hA, -, -⟩ := hx.radius_mem
  obtain ⟨ha, ha'⟩ := hx.linkShare_mem
  obtain ⟨hp, hq⟩ := planeCoords_nonneg x
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · simp only [linkVector, Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
      refine div_le_one_of_le₀ ?_ hr
      have hle : levelSum x / innerLevel ≤ vertexRadius x := le_max_left _ _
      nlinarith [div_nonneg (levelSum_nonneg x) h0.le]
    · simp only [linkVector, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_nonneg (mul_nonneg (by linarith) hp) hr
    · simp only [linkVector, Fin.reduceFinMk, Matrix.cons_val]
      exact div_nonneg (mul_nonneg (by linarith) hq) hr
  · rw [Fin.sum_univ_three]
    simp only [linkVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← planeCoords_add x]
    ring

/-- **The cone coordinates determine the point**: off the centre the share of the edge is the
coordinate of the edge in the link, cut at one half. -/
theorem IsVertexHalf.linkVector_spec (hx : IsVertexHalf x) (hr : 0 < vertexRadius x) :
    linkShare x = min (linkVector x 0) (1 / 2) ∧
      x.1 1 = linkShare x * (vertexRadius x - levelSum x) ∧
      x.1 2 = innerLevel * vertexRadius x * linkVector x 1 / (1 - linkShare x) ∧
      x.1 3 = innerLevel * vertexRadius x * linkVector x 2 / (1 - linkShare x) := by
  obtain ⟨ha, ha'⟩ := hx.linkShare_mem
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hi : innerLevel < 1 := by norm_num [innerLevel]
  obtain ⟨-, hA, -, -⟩ := hx.radius_mem
  have hd : 0 < vertexRadius x - levelSum x := by nlinarith
  have ha1 : 1 - linkShare x ≠ 0 := by linarith
  refine ⟨?_, (div_mul_cancel₀ _ hd.ne').symm, ?_, ?_⟩
  · have hle : levelSum x / innerLevel ≤ vertexRadius x := le_max_left _ _
    rcases le_total (1 - x.1 0 + x.1 1) (levelSum x / innerLevel) with h | h
    · have e : vertexRadius x = levelSum x / innerLevel := max_eq_left h
      rw [show linkVector x 0 = linkShare x by
        simp only [linkVector, Matrix.cons_val_zero, e]
        rw [mul_div_assoc, div_self (e ▸ hr.ne'), mul_one]
        ring, min_eq_left ha']
    · have e : vertexRadius x = 1 - x.1 0 + x.1 1 := max_eq_right h
      have hc := coordinates_add x
      have e' : vertexRadius x - levelSum x = 2 * x.1 1 := by rw [e]; linarith
      have hhalf : linkShare x = 1 / 2 := by
        rw [linkShare, e', div_eq_iff (e' ▸ hd.ne')]
        ring
      rw [hhalf, min_eq_right]
      simp only [linkVector, Matrix.cons_val_zero, hhalf]
      have : levelSum x / innerLevel / vertexRadius x ≤ 1 := div_le_one_of_le₀ hle hr.le
      rw [mul_div_assoc]
      linarith
  · simp only [linkVector, planeCoords, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · simp only [linkVector, planeCoords, Matrix.cons_val]
    field_simp

/-- Two points of one cone with the same coordinates are equal. -/
theorem IsVertexHalf.eq_of_cone_eq {y : stdSimplex ℝ (Fin 4)} (hx : IsVertexHalf x)
    (hy : IsVertexHalf y) (hr : vertexRadius x = vertexRadius y)
    (hu : 0 < vertexRadius x → linkVector x = linkVector y) : x = y := by
  have key : x.1 1 = y.1 1 ∧ x.1 2 = y.1 2 ∧ x.1 3 = y.1 3 := by
    rcases hx.radius_mem.1.1.lt_or_eq with h | h
    · obtain ⟨a, b, c, d⟩ := hx.linkVector_spec h
      obtain ⟨a', b', c', d'⟩ := hy.linkVector_spec (hr ▸ h)
      have ea : linkShare x = linkShare y := by rw [a, a', hu h]
      have e2 : x.1 2 = y.1 2 := by rw [c, c', ea, hr, hu h]
      have e3 : x.1 3 = y.1 3 := by rw [d, d', ea, hr, hu h]
      refine ⟨?_, e2, e3⟩
      rw [b, b', ea, hr, levelSum, levelSum, e2, e3]
    · have hz : ∀ {z : stdSimplex ℝ (Fin 4)}, IsVertexHalf z → vertexRadius z = 0 →
          z.1 1 = 0 ∧ z.1 2 = 0 ∧ z.1 3 = 0 := by
        intro z hz h
        obtain ⟨-, hA, h2, -⟩ := hz.radius_mem
        rw [h, mul_zero, levelSum] at hA
        rw [h] at h2
        have := levelSum_nonneg z
        exact ⟨by linarith [z.2.1 1], by linarith [z.2.1 2, z.2.1 3],
          by linarith [z.2.1 2, z.2.1 3]⟩
      obtain ⟨a, b, c⟩ := hz hx h.symm
      obtain ⟨a', b', c'⟩ := hz hy (hr ▸ h.symm)
      exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm⟩
  obtain ⟨e1, e2, e3⟩ := key
  have hc := coordinates_add x
  have hc' := coordinates_add y
  rw [levelSum] at hc hc'
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> first | exact e1 | exact e2 | exact e3 | (change x.1 0 = y.1 0; linarith)

/-- A coordinate of the link vanishes with the coordinate of the tetrahedron. -/
theorem IsVertexHalf.eq_zero_of_linkVector (hx : IsVertexHalf x) (hr : 0 < vertexRadius x)
    (i : Fin 3) : linkVector x i = 0 ↔ x.1 i.succ = 0 := by
  obtain ⟨a, b, c, d⟩ := hx.linkVector_spec hr
  obtain ⟨-, hA, -, -⟩ := hx.radius_mem
  have hi : innerLevel < 1 := by norm_num [innerLevel]
  have h0 : innerLevel ≠ 0 := by norm_num [innerLevel]
  have hd : vertexRadius x - levelSum x ≠ 0 := by nlinarith
  have ha1 : 1 - linkShare x ≠ 0 := by linarith [hx.linkShare_mem.2]
  fin_cases i
  · change linkVector x 0 = 0 ↔ x.1 1 = 0
    rw [b, mul_eq_zero, or_iff_left hd, a]
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      rcases min_choice (linkVector x 0) (1 / 2) with e | e <;> rw [e] at h
      · exact h
      · norm_num at h
  · change linkVector x 1 = 0 ↔ x.1 2 = 0
    rw [c, div_eq_zero_iff, or_iff_left ha1, mul_eq_zero,
      or_iff_right (mul_ne_zero h0 hr.ne')]
  · change linkVector x 2 = 0 ↔ x.1 3 = 0
    rw [d, div_eq_zero_iff, or_iff_left ha1, mul_eq_zero,
      or_iff_right (mul_ne_zero h0 hr.ne')]

/-- On the mouth the radius is one and the link carries the coordinates of the plane halved. -/
theorem IsVertexHalf.mouth (hx : IsVertexHalf x) (h : x.1 0 = x.1 1) :
    vertexRadius x = 1 ∧ linkVector x =
      ![1 - levelSum x / innerLevel / 2, (planeCoords x).1 / 2, (planeCoords x).2 / 2] := by
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hi : innerLevel < 1 := by norm_num [innerLevel]
  have hr : vertexRadius x = 1 := by
    rw [vertexRadius, h, sub_add_cancel]
    exact max_eq_right ((div_le_one h0).2 hx.levelSum_le)
  have hc := coordinates_add x
  have ha : linkShare x = 1 / 2 := by
    rw [linkShare, hr, show 1 - levelSum x = 2 * x.1 1 by linarith, div_eq_iff]
    · ring
    · linarith [hx.levelSum_le]
  refine ⟨hr, ?_⟩
  funext i
  fin_cases i <;> simp [linkVector, hr, ha] <;> ring

/-- **Every pair of cone coordinates occurs.** -/
theorem exists_coneCoords (u : stdSimplex ℝ (Fin 3)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ x, IsVertexHalf x ∧ vertexRadius x = σ ∧ (0 < σ → linkVector x = u.1) ∧
      ((u.1 0 ≤ 1 / 2 ∧ σ = 1) → levelSum x = innerLevel) := by
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hi : innerLevel < 1 / 2 := by norm_num [innerLevel]
  have hu := u.2.2
  rw [Fin.sum_univ_three] at hu
  have hu0 := u.2.1 0
  have hu1 := u.2.1 1
  have hu2 := u.2.1 2
  set a := min (u.1 0) (1 / 2) with ha
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  have ha0 : 0 ≤ a := le_min hu0 (by norm_num)
  have hau : a ≤ u.1 0 := min_le_left _ _
  have hpos : 0 < 1 - a := by linarith
  set s := innerLevel * σ * (u.1 1 + u.1 2) / (1 - a) with hs
  have hσs : s ≤ innerLevel * σ := by
    rw [hs, mul_div_assoc]
    exact mul_le_of_le_one_right (mul_nonneg h0.le hσ.1)
      (div_le_one_of_le₀ (by linarith) hpos.le)
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (mul_nonneg h0.le hσ.1) (by linarith)) hpos.le
  have hd : 0 ≤ σ - s := by nlinarith [hσ.1]
  set w : Fin 3 → ℝ := fun i => innerLevel * σ * u.1 i / (1 - a)
  let x : stdSimplex ℝ (Fin 4) :=
    ⟨![1 - s - a * (σ - s), a * (σ - s), w 1, w 2], fun i => by
      fin_cases i <;>
        simp only [w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
      · nlinarith [hσ.2]
      · exact mul_nonneg ha0 hd
      · exact div_nonneg (mul_nonneg (mul_nonneg h0.le hσ.1) hu1) hpos.le
      · exact div_nonneg (mul_nonneg (mul_nonneg h0.le hσ.1) hu2) hpos.le, by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w, hs]
      ring⟩
  have hls : levelSum x = s := by
    simp only [levelSum, x, Matrix.cons_val, w, hs]
    ring
  have hx : IsVertexHalf x := by
    refine ⟨hls ▸ hσs.trans (mul_le_of_le_one_right h0.le hσ.2), ?_⟩
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hσ.2]
  have hrad : vertexRadius x = σ := by
    rw [vertexRadius, hls]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e : s / innerLevel = σ * ((u.1 1 + u.1 2) / (1 - a)) := by rw [hs]; field_simp
    rcases le_total (u.1 0) (1 / 2) with h | h
    · have ea : a = u.1 0 := min_eq_left h
      rw [e, show (u.1 1 + u.1 2) / (1 - a) = 1 by rw [div_eq_one_iff_eq hpos.ne']; linarith,
        mul_one]
      exact max_eq_left (by nlinarith)
    · have ea : a = 1 / 2 := min_eq_right h
      rw [ea, show 1 - (1 - s - 1 / 2 * (σ - s)) + 1 / 2 * (σ - s) = σ by ring]
      exact max_eq_right ((div_le_iff₀' h0).2 hσs)
  refine ⟨x, hx, hrad, fun hσ0 => ?_, fun ⟨h, h1⟩ => ?_⟩
  · have hd' : σ - s ≠ 0 := by nlinarith
    have hshare : linkShare x = a := by
      rw [linkShare, hrad, hls]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_div_cancel_right₀ _ hd']
    funext i
    simp only [linkVector, hshare, hrad, hls, planeCoords, x, w, Matrix.cons_val]
    fin_cases i <;> simp only [hs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> field_simp
    linarith
  · rw [hls, hs, h1, mul_one, ha, min_eq_left h,
      show u.1 1 + u.1 2 = 1 - u.1 0 by linarith, mul_div_assoc,
      div_self (by linarith : 1 - u.1 0 ≠ 0), mul_one]

end LatticeConjectures.Skein
