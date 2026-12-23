/-
Loops of the surface of genus two that miss the knot of a one bridge braid.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Gaps
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Reading

/-!
# Loops of the surface off the knot

The loops are based at the point over the angle `-lowAngle` at the meridian of the feet.  They run
along the strips and close up over the tunnel on the near end of the rim, and the second side reads
them as the words of `SolidTorusBraid/Words.lean`, turned by the inner pass.

## Main definitions

* `OffKnot`: the surface off the knot.
* `sideArc`, `rimArc`, `stripPath`, `bottomArc`: the pieces of the loops.
* `offWord`: the word of a path of the surface off the knot on the second side.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ} {hw : 0 < w} {hn : 0 < n}

/-- The common surface off the knot. -/
abbrev OffKnot (hw : 0 < w) (hn : 0 < n) (a : ℤ) : Type :=
  ↥(frontier sideTwo \ (braidKnot hw hn a).carrier)

/-- The two sides have the same boundary. -/
theorem frontier_sideTwo : frontier sideTwo = frontier sideOne := by
  rw [← isSmoothHeegaardSplitting_sides.inter_eq_frontier_snd,
    isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst]

/-- The surface off the knot lies in the second side. -/
theorem frontier_diff_subset_sideTwo :
    frontier sideTwo \ (braidKnot hw hn a).carrier ⊆ sideTwo := fun _ h =>
  isSmoothHandlebody_sideTwo.isCompact.isClosed.frontier_subset h.1

/-- The surface off the knot in the second side. -/
def offIncl (hw : 0 < w) (hn : 0 < n) (a : ℤ) : C(OffKnot hw hn a, ↥sideTwo) :=
  ⟨Set.inclusion frontier_diff_subset_sideTwo,
    continuous_inclusion frontier_diff_subset_sideTwo⟩

/-- The word on the second side of a path of the surface off the knot. -/
def offWord {p p' : OffKnot hw hn a} (γ : Path p p') : FreeGroup (Fin 2) :=
  reading (γ.map (outerMap.comp (offIncl hw hn a)).continuous)

/-- The word of a composite path is the product of the words. -/
theorem offWord_trans {p p' p'' : OffKnot hw hn a} (γ : Path p p') (γ' : Path p' p'') :
    offWord (γ.trans γ') = offWord γ * offWord γ' := by
  rw [offWord, Path.map_trans, reading_trans, offWord, offWord]

/-- The word of a reversed path is the inverse word. -/
theorem offWord_symm {p p' : OffKnot hw hn a} (γ : Path p p') :
    offWord γ.symm = (offWord γ)⁻¹ := by
  rw [offWord, ← Path.map_symm, reading_symm, offWord]

/-- Renaming the ends does not change the word. -/
theorem offWord_cast {p p' y y' : OffKnot hw hn a} (γ : Path p p') (h : y = p) (h' : y' = p') :
    offWord (γ.cast h h') = offWord γ := by
  subst h h'
  rfl

/-- A curve of the surface off the knot, from its angle and turn. -/
def offCurve (hw : 0 < w) (hn : 0 < n) (a : ℤ) (A X : ℝ → ℝ) (hA : Continuous A)
    (hX : Continuous X) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s ∈ Icc 0 L, surfacePoint (A s) (X s) ∈
      frontier sideOne \ (braidKnot hw hn a).carrier) : C(ℝ, OffKnot hw hn a) where
  toFun s := ⟨surfacePoint (A (projIcc 0 L hL s)) (X (projIcc 0 L hL s)),
    frontier_sideTwo ▸ h _ (projIcc 0 L hL s).2⟩
  continuous_toFun := (continuous_surfacePoint.comp
    ((hA.comp (continuous_subtype_val.comp continuous_projIcc)).prodMk
      (hX.comp (continuous_subtype_val.comp continuous_projIcc)))).subtype_mk _

variable {A X : ℝ → ℝ} {hA : Continuous A} {hX : Continuous X} {L : ℝ} {hL : 0 ≤ L}
  {h : ∀ s ∈ Icc 0 L, surfacePoint (A s) (X s) ∈
    frontier sideOne \ (braidKnot hw hn a).carrier}

/-- The curve off the knot at a parameter. -/
theorem offCurve_apply {s : ℝ} (hs : s ∈ Icc 0 L) :
    (offCurve hw hn a A X hA hX hL h s).1 = surfacePoint (A s) (X s) := by
  show surfacePoint _ _ = _
  rw [projIcc_of_mem hL hs]

/-- The outer reading of the curve off the knot. -/
theorem outerMap_offCurve {s : ℝ} (hs : s ∈ Icc 0 L) :
    ((outerMap (offIncl hw hn a (offCurve hw hn a A X hA hX hL h s))) : ℂ) =
      (outerRadius (A s) (X s) : ℂ) * Complex.exp ((2 * Real.pi * X s : ℝ) * Complex.I) := by
  rw [← outerValue_surfacePoint, ← offCurve_apply (hA := hA) (hX := hX) (h := h) hs]
  rfl

/-- The path between two points along a curve of the surface off the knot. -/
def offPath (A X : ℝ → ℝ) (hA : Continuous A) (hX : Continuous X) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s ∈ Icc 0 L, surfacePoint (A s) (X s) ∈
      frontier sideOne \ (braidKnot hw hn a).carrier) {P Q : OffKnot hw hn a}
    (hP : P.1 = surfacePoint (A 0) (X 0)) (hQ : Q.1 = surfacePoint (A L) (X L)) : Path P Q :=
  (pathOn (offCurve hw hn a A X hA hX hL h) 0 L).cast
    (Subtype.ext (hP.trans (offCurve_apply (left_mem_Icc.2 hL)).symm))
    (Subtype.ext (hQ.trans (offCurve_apply (right_mem_Icc.2 hL)).symm))

/-- A piece over the upper half turn reads `1`. -/
theorem offWord_upper (hx : ∀ s ∈ Icc 0 L, 0 ≤ X s ∧ X s ≤ 1 / 2) :
    offWord (pathOn (offCurve hw hn a A X hA hX hL h) 0 L) = 1 := by
  rw [offWord, map_pathOn]
  refine reading_upper _ fun u => ?_
  have hs : (1 - (u : ℝ)) * 0 + u * L ∈ Icc 0 L :=
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  rw [pathOn_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, outerMap_offCurve hs,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  obtain ⟨h0, h1⟩ := hx _ hs
  exact mul_nonneg (outerRadius_pos _ _).le
    (sin_two_pi_mul_nonneg (j := 0) (by simpa using h0) (by simpa using h1))

/-- A piece over the lower half turn reads the quotient of the sides of its ends. -/
theorem offWord_lower (hx : ∀ s ∈ Icc 0 L, -(1 / 2) ≤ X s ∧ X s ≤ 0) (h0 : X 0 = 0)
    (h1 : X L = 0) :
    offWord (pathOn (offCurve hw hn a A X hA hX hL h) 0 L) =
      sideWord (outerRadius (A 0) 0) * (sideWord (outerRadius (A L) 0))⁻¹ := by
  have key : ∀ s ∈ Icc 0 L, X s = 0 →
      (outerMap (offIncl hw hn a (offCurve hw hn a A X hA hX hL h s)) : ℂ) =
        (outerRadius (A s) 0 : ℂ) := by
    intro s hs hs0
    rw [outerMap_offCurve hs, hs0, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one]
  have e0 := key 0 (left_mem_Icc.2 hL) h0
  have e1 := key L (right_mem_Icc.2 hL) h1
  rw [offWord, map_pathOn, reading_lower _ (fun u => ?_) (by
      simp only [ContinuousMap.comp_apply, e0, Complex.ofReal_im]) (by
      simp only [ContinuousMap.comp_apply, e1, Complex.ofReal_im])]
  · simp only [ContinuousMap.comp_apply, e0, e1, Complex.ofReal_re]
  have hs : (1 - (u : ℝ)) * 0 + u * L ∈ Icc 0 L :=
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  rw [pathOn_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, outerMap_offCurve hs,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  obtain ⟨a0, a1⟩ := hx _ hs
  exact mul_nonpos_of_nonneg_of_nonpos (outerRadius_pos _ _).le
    (sin_two_pi_mul_nonpos (j := -1) (by push_cast; linarith) (by push_cast; linarith))

/-! ### Near the meridian of the feet -/

/-- Within a third of a turn of the feet a point whose cosine is between those of the bands misses
the knot, off the feet or on the other side of the seam. -/
theorem notMem_near (hw : 0 < w) (hn : 0 < n) {b x : ℝ} (hx : |x| ≤ 1 / 3)
    (hb : |Real.cos b| < Real.cos (1 / 4))
    (hs : Real.cos b ≠ seamCos ∨ 0 < holeFn b x ∧ 0 < x * Real.sin b) :
    surfacePoint b x ∉ (braidKnot hw hn a).carrier := by
  refine surfacePoint_notMem hw hn fun d h0 h1 => ?_
  obtain ⟨x0, x1⟩ := abs_le.1 hx
  have hd0 : 0 ≤ d := by
    have : ((-1 : ℤ) : ℝ) < d := by push_cast; linarith
    have : (-1 : ℤ) < d := by exact_mod_cast this
    omega
  have hdw : d ≤ (w : ℤ) := by
    have : (d : ℝ) < (((w : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  rw [braidAngle_flat (i := d) (by simpa using hx)]
  obtain ⟨hδ0, -⟩ := endPlace_mem (a := a) hw hn
  obtain ⟨s1, s2⟩ := seamAngle_bounds
  have hsin : 0 < Real.sin seamAngle :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases eq_or_ne d 0 with hd | hd
  · subst hd
    rw [crossingAngle_zero, Real.cos_neg, cos_seamAngle, Real.sin_neg]
    by_cases hc : Real.cos b = seamCos
    · obtain ⟨hp, hxs⟩ := hs.resolve_left (not_not.2 hc)
      have hx0 : 0 < x := by
        rcases (show 0 ≤ x by simpa using h0).eq_or_lt with hx0 | hx0
        · rw [← hx0, zero_mul] at hxs; exact absurd hxs (lt_irrefl 0)
        · exact hx0
      exact Or.inr ⟨hp, fun e => by rw [e] at hxs; nlinarith [mul_pos hx0 hsin]⟩
    · exact Or.inl hc
  rcases eq_or_ne d (w : ℤ) with hd' | hd'
  · subst hd'
    rw [crossingAngle_last hw hn, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, cos_seamAngle]
    by_cases hc : Real.cos b = seamCos
    · obtain ⟨hp, hxs⟩ := hs.resolve_left (not_not.2 hc)
      have hx0 : x < 0 := by push_cast at h1; linarith
      exact Or.inr ⟨hp, fun e => by rw [e] at hxs; nlinarith [mul_neg_of_neg_of_pos hx0 hsin]⟩
    · exact Or.inl hc
  left
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  have hjw : j < w := by omega
  obtain ⟨-, hj⟩ := fract_mul_braidSlope (a := a) hn (show 0 < j by omega) hjw.le
  have hne : Int.fract ((j : ℝ) * braidSlope w a n) ≠ endPlace w a n := by
    intro e
    refine mul_braidSlope_ne_int (a := a) (w := w) hn (i := (j : ℤ) - w) (by omega) (by omega)
      (⌊(j : ℝ) * braidSlope w a n⌋ - ⌊(w : ℝ) * braidSlope w a n⌋) ?_
    rw [endPlace, Int.fract, Int.fract] at e
    push_cast
    linarith
  have hcos := cos_turnAngle hδ0 hj.ne'
  obtain ⟨b0, b1⟩ := abs_lt.1 hb
  intro e
  rw [crossingAngle, Int.cast_natCast] at e
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hcos.1 hlt]
  · linarith [hcos.2 hlt]

/-- A point off the interval of the hole is on the surface. -/
theorem mem_frontier_of_pos {b x : ℝ} (h : 0 < holeFn b x) :
    surfacePoint b x ∈ frontier sideOne :=
  mem_frontier_of_mem_sides (surfacePoint_mem_sideOne h.le) (surfacePoint_mem_sideTwo (Or.inl h))

/-- The bend of the arc from the angle `sg lowAngle` to `sg / 2`. -/
def arcAngle (sg s : ℝ) : ℝ := sg * (lowAngle + bend ((s - 1 / 4) / 6) * (1 / 2 - lowAngle))

/-- Its turn. -/
def arcTurn (sg s : ℝ) : ℝ := sg * max 0 (min (1 / 4) (min s (1 - s)))

/-- The angle along a side arc is continuous. -/
theorem continuous_arcAngle (sg : ℝ) : Continuous (arcAngle sg) := by
  unfold arcAngle bend; fun_prop

/-- The turn along a side arc is continuous. -/
theorem continuous_arcTurn (sg : ℝ) : Continuous (arcTurn sg) := by
  unfold arcTurn; fun_prop

/-- The ends of a side arc. -/
theorem arc_ends (sg : ℝ) : arcAngle sg 0 = sg * lowAngle ∧ arcAngle sg 1 = sg * (1 / 2) ∧
    arcTurn sg 0 = 0 ∧ arcTurn sg 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arcAngle, bend_of_nonpos (by norm_num), zero_mul, add_zero]
  · rw [arcAngle, bend_of_le (by norm_num), one_mul, add_sub_cancel]
  · rw [arcTurn]; norm_num
  · rw [arcTurn]; norm_num

/-- A side arc stays on the surface off the knot. -/
theorem arc_mem (hw : 0 < w) (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (s : ℝ) :
    surfacePoint (arcAngle sg s) (arcTurn sg s) ∈
      frontier sideOne \ (braidKnot hw hn a).carrier := by
  obtain ⟨l1, l2⟩ := lowAngle_bounds
  have hpi := Real.pi_pos
  obtain ⟨b0, b1⟩ := bend_mem ((s - 1 / 4) / 6)
  set e := lowAngle + bend ((s - 1 / 4) / 6) * (1 / 2 - lowAngle) with he
  have he1 : 1 / 2 ≤ e := by nlinarith
  have he2 : e ≤ lowAngle := by nlinarith
  have hcos : Real.cos (arcAngle sg s) = Real.cos e := by
    rcases hsg with rfl | rfl <;> rw [arcAngle, ← he]
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hsin : arcTurn sg s * Real.sin (arcAngle sg s) =
      max 0 (min (1 / 4) (min s (1 - s))) * Real.sin e := by
    rcases hsg with rfl | rfl <;> rw [arcTurn, arcAngle, ← he]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.sin_neg, neg_mul_neg]
  set X := max 0 (min (1 / 4) (min s (1 - s))) with hX
  have hX0 : 0 ≤ X := le_max_left _ _
  have hX1 : X ≤ 1 / 4 := max_le (by norm_num) (min_le_left _ _)
  have habs : |arcTurn sg s| ≤ 1 / 4 := by
    rcases hsg with rfl | rfl <;> rw [arcTurn, ← hX]
    · rwa [one_mul, abs_of_nonneg hX0]
    · rwa [neg_one_mul, abs_neg, abs_of_nonneg hX0]
  -- Away from the quarter turn the angle is one of the two ends.
  have hends : X = 1 / 4 ∨ e = lowAngle ∨ e = 1 / 2 := by
    rcases le_or_gt s (1 / 4) with h1 | h1
    · right; left
      rw [he, bend_of_nonpos (by linarith)]; ring
    rcases le_or_gt (3 / 4) s with h2 | h2
    · right; right
      rw [he, bend_of_le (by linarith)]; ring
    · left
      rw [hX, min_eq_left (le_min h1.le (by linarith)), max_eq_right (by norm_num)]
  have hq := cos_quarter
  have hhalf : Real.cos (1 / 2) < Real.cos (1 / 4) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)
  have hle : Real.cos lowAngle ≤ Real.cos e ∧ Real.cos e ≤ Real.cos (1 / 2) :=
    ⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) he2,
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) he1⟩
  have hlo : -Real.cos (1 / 4) < Real.cos lowAngle := by
    rw [← Real.cos_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hpos : 0 < holeFn (arcAngle sg s) (arcTurn sg s) := by
    rw [holeFn_congr hcos]
    rcases hends with h | h | h
    · refine holeFn_pos_of_cos_nonpos (le_of_eq ?_)
      rcases hsg with rfl | rfl <;> rw [arcTurn, ← hX, h]
      · rw [show 2 * Real.pi * (1 * (1 / 4)) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      · rw [show 2 * Real.pi * (-1 * (1 / 4)) = -(Real.pi / 2) by ring, Real.cos_neg,
          Real.cos_pi_div_two]
    · rw [h]; exact holeFn_pos_of_radius (Or.inl (meridRadius_lt_lowEnd cos_lowAngle_lt)) _
    · rw [h]
      exact holeFn_pos_of_radius (Or.inr (one_lt_outerRadius cos_half 0).1) _
  refine ⟨mem_frontier_of_pos hpos, notMem_near hw hn (habs.trans (by norm_num)) ?_ ?_⟩
  · rw [hcos, abs_lt]; constructor <;> linarith
  · rw [hcos]
    rcases hends with h | h | h
    · refine Or.inr ⟨hpos, ?_⟩
      rw [hsin, h]
      exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · exact Or.inl (h ▸ cos_lowAngle_lt.ne)
    · exact Or.inl (h ▸ ne_of_gt (by linarith [seamCos_bounds.2, cos_half]))

/-- The angle over the far end of the right hole. -/
def rimAngle : ℝ := Real.arccos ((highEnd - innerRadius) / meridHalf - 1)

/-- The angle of the far end of the hole and its bounds. -/
theorem rimAngle_spec :
    meridRadius rimAngle = highEnd ∧ 1 / 2 < rimAngle ∧ rimAngle ≤ Real.pi ∧
      seamCos < Real.cos rimAngle := by
  have hm : 0 < meridHalf := lt_trans (by norm_num) meridHalf_bounds.1
  have hlh : lowEnd < highEnd := by linarith [lowEnd_bounds.2, highEnd_bounds.1]
  set c := (highEnd - innerRadius) / meridHalf - 1 with hc
  have h1 : seamCos < c := by
    rw [seamCos, hc, sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hm]; linarith
  have h2 : c < Real.cos (1 / 2) := by
    have h := highEnd_lt_meridRadius_half
    rw [meridRadius, Real.cos_neg] at h
    rw [hc, sub_lt_iff_lt_add, div_lt_iff₀ hm]
    linarith
  have h3 : -1 ≤ c := by linarith [seamCos_bounds.1]
  have h4 : c ≤ 1 := by linarith [Real.cos_le_one (1 / 2)]
  have hcos : Real.cos rimAngle = c := Real.cos_arccos h3 h4
  refine ⟨?_, ?_, Real.arccos_le_pi _, hcos.symm ▸ h1⟩
  · rw [meridRadius, hcos, hc]; field_simp; ring
  · by_contra hle
    have h : Real.cos (1 / 2) ≤ Real.cos rimAngle := Real.cos_le_cos_of_nonneg_of_le_pi
      (Real.arccos_nonneg _) (by linarith [Real.pi_gt_three]) (not_lt.1 hle)
    rw [hcos] at h
    linarith

/-- The way from `sg / 2` along the meridian of the feet to the far end of the hole. -/
def rimPathAngle (sg s : ℝ) : ℝ := sg * ((1 - s) * (1 / 2) + s * rimAngle)

/-- The rim arcs stay on the surface off the knot. -/
theorem rim_mem (hw : 0 < w) (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    surfacePoint (rimPathAngle sg s) 0 ∈ frontier sideOne \ (braidKnot hw hn a).carrier := by
  obtain ⟨r0, r1, r2, r3⟩ := rimAngle_spec
  have hR : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.cos rimAngle ≤ Real.cos (rimPathAngle sg t) ∧
        Real.cos (rimPathAngle sg t) ≤ Real.cos (1 / 2) ∧
        (t < 1 → Real.cos rimAngle < Real.cos (rimPathAngle sg t)) := by
    intro t ht
    have e : Real.cos (rimPathAngle sg t) = Real.cos ((1 - t) * (1 / 2) + t * rimAngle) := by
      rcases hsg with rfl | rfl <;> rw [rimPathAngle]
      · rw [one_mul]
      · rw [neg_one_mul, Real.cos_neg]
    rw [e]
    have a0 : 1 / 2 ≤ (1 - t) * (1 / 2) + t * rimAngle := by nlinarith [ht.1]
    have a1 : (1 - t) * (1 / 2) + t * rimAngle ≤ rimAngle := by nlinarith [ht.2]
    refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) r2 a1,
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) a0, fun h => ?_⟩
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) r2 (by nlinarith)
  have hm : 0 < meridHalf := lt_trans (by norm_num) meridHalf_bounds.1
  have hhl : lowEnd < highEnd := by linarith [lowEnd_bounds.2, highEnd_bounds.1]
  have hge : ∀ t ∈ Icc (0 : ℝ) 1, highEnd ≤ meridRadius (rimPathAngle sg t) := fun t ht => by
    rw [← r0, meridRadius, meridRadius]
    linarith [mul_le_mul_of_nonneg_left (hR t ht).1 hm.le]
  have hsideTwo : surfacePoint (rimPathAngle sg s) 0 ∈ sideTwo := by
    have hclosed : IsClosed {t : ℝ | surfacePoint (rimPathAngle sg t) 0 ∈ sideTwo} :=
      isClosed_closure.preimage (continuous_surfacePoint.comp
        (f := fun t => (rimPathAngle sg t, (0 : ℝ))) (by unfold rimPathAngle; fun_prop))
    have hsub : Ico (0 : ℝ) 1 ⊆ {t : ℝ | surfacePoint (rimPathAngle sg t) 0 ∈ sideTwo} :=
      fun t ht => surfacePoint_mem_sideTwo (Or.inl (holeFn_pos_of_radius (Or.inr (by
        rw [← r0, meridRadius, meridRadius]
        linarith [mul_lt_mul_of_pos_left ((hR t ⟨ht.1, ht.2.le⟩).2.2 ht.2) hm])) 0))
    have := hclosed.closure_subset_iff.2 hsub
    rw [closure_Ico zero_ne_one] at this
    exact this hs
  refine ⟨mem_frontier_of_mem_sides (surfacePoint_mem_sideOne ?_) hsideTwo,
    notMem_near hw hn (by norm_num) ?_ (Or.inl (ne_of_gt (lt_of_lt_of_le r3 (hR s hs).1)))⟩
  · rw [holeFn, mul_zero, Real.cos_zero, sub_self, mul_zero, add_zero]
    exact mul_nonneg (by linarith [hge s hs]) (by linarith [hge s hs])
  · have hhalf : Real.cos (1 / 2) < Real.cos (1 / 4) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
        (by norm_num)
    rw [abs_lt]
    constructor <;> linarith [(hR s hs).1, (hR s hs).2.1, seamCos_bounds.1, cos_quarter]

/-- With one period the meridian of the feet below the hole meets no other strand. -/
theorem bottom_mem (hw : 0 < w) (hn : 0 < n) (hnw : n = w) (hco : IsCoprime a (n : ℤ)) {b : ℝ}
    (hb0 : lowAngle ≤ b) (hb1 : b ≤ 2 * Real.pi - lowAngle) :
    surfacePoint b 0 ∈ frontier sideOne \ (braidKnot hw hn a).carrier := by
  obtain ⟨l1, l2⟩ := lowAngle_bounds
  have hcb : Real.cos b < seamCos := by
    refine lt_of_le_of_lt ?_ cos_lowAngle_lt
    rcases le_or_gt b Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h hb0
    · rw [← Real.cos_two_pi_sub b]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  refine ⟨mem_frontier_of_pos (holeFn_pos_of_radius (Or.inl (meridRadius_lt_lowEnd hcb)) 0),
    surfacePoint_notMem hw hn fun d h0 h1 => Or.inl ?_⟩
  rw [zero_add] at h0 h1
  have hd0 : 0 ≤ d := by exact_mod_cast h0
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  have hjw : j < w := by exact_mod_cast h1
  rw [braidAngle_flat (i := (j : ℤ)) (by simp)]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [Nat.cast_zero, crossingAngle_zero, Real.cos_neg, cos_seamAngle]
    exact hcb.ne
  · obtain ⟨-, hjn⟩ := residue_mem hn a j
    have hw' : residue a n w = n := by
      obtain ⟨hr0, hrn⟩ := residue_mem hn a w
      have hdvd : (n : ℤ) ∣ (residue a n w : ℤ) := by
        have h' : (n : ℤ) ∣ (w : ℤ) * a := hnw ▸ dvd_mul_right _ _
        simpa using h'.sub (dvd_sub_residue hn a w)
      have := Nat.le_of_dvd hr0 (Int.natCast_dvd_natCast.1 hdvd)
      omega
    have hlt : residue a n j < residue a n w := by
      rw [hw']
      refine hjn.lt_of_ne fun e => ?_
      have h' := dvd_sub_residue hn a j
      rw [e] at h'
      have h2 : (n : ℤ) ∣ (j : ℤ) :=
        hco.symm.dvd_of_dvd_mul_right ((dvd_sub_left dvd_rfl).1 h')
      have := Nat.le_of_dvd hj (Int.natCast_dvd_natCast.1 h2)
      omega
    intro e
    linarith [(crossingAngle_spec hn hj hjw).1 hlt, seamCos_bounds.2]

/-! ### The pieces -/

/-- The point over the angle `b` on the meridian of the feet, as a point off the knot. -/
def offPoint (hw : 0 < w) (hn : 0 < n) (a : ℤ) (b : ℝ)
    (h : surfacePoint b 0 ∈ frontier sideOne \ (braidKnot hw hn a).carrier) : OffKnot hw hn a :=
  ⟨surfacePoint b 0, frontier_sideTwo ▸ h⟩

/-- The points beside the feet at the near end are off the knot. -/
theorem lowEnd_mem (hw : 0 < w) (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    surfacePoint (sg * lowAngle) 0 ∈ frontier sideOne \ (braidKnot hw hn a).carrier := by
  obtain ⟨e0, -, e2, -⟩ := arc_ends sg
  simpa only [e0, e2] using arc_mem (a := a) hw hn hsg 0

/-- The points beside the feet at the far end are off the knot. -/
theorem highEnd_mem (hw : 0 < w) (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    surfacePoint (sg * (1 / 2)) 0 ∈ frontier sideOne \ (braidKnot hw hn a).carrier := by
  simpa [rimPathAngle] using rim_mem hw hn hsg (left_mem_Icc.2 zero_le_one)

/-- The start of the loops. -/
abbrev lowLeft (hw : 0 < w) (hn : 0 < n) (a : ℤ) : OffKnot hw hn a :=
  offPoint hw hn a (-1 * lowAngle) (lowEnd_mem hw hn (Or.inr rfl))

/-- The point on the other side of the feet. -/
abbrev lowRight (hw : 0 < w) (hn : 0 < n) (a : ℤ) : OffKnot hw hn a :=
  offPoint hw hn a (1 * lowAngle) (lowEnd_mem hw hn (Or.inl rfl))

/-- The near point of the rim behind the tunnel. -/
abbrev highLeft (hw : 0 < w) (hn : 0 < n) (a : ℤ) : OffKnot hw hn a :=
  offPoint hw hn a (-1 * (1 / 2)) (highEnd_mem hw hn (Or.inr rfl))

/-- The near point of the rim ahead of the tunnel. -/
abbrev highRight (hw : 0 < w) (hn : 0 < n) (a : ℤ) : OffKnot hw hn a :=
  offPoint hw hn a (1 * (1 / 2)) (highEnd_mem hw hn (Or.inl rfl))

/-- The end of the rim path. -/
def rimEnd (hw : 0 < w) (hn : 0 < n) (a : ℤ) : OffKnot hw hn a :=
  offPoint hw hn a (rimPathAngle 1 1) (rim_mem hw hn (Or.inl rfl) (right_mem_Icc.2 zero_le_one))

/-- The arc around a foot from below the hole to the rim. -/
def sideArc (hw : 0 < w) (hn : 0 < n) (a : ℤ) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    Path (offPoint hw hn a (sg * lowAngle) (lowEnd_mem hw hn hsg))
      (offPoint hw hn a (sg * (1 / 2)) (highEnd_mem hw hn hsg)) :=
  offPath (arcAngle sg) (arcTurn sg) (continuous_arcAngle sg) (continuous_arcTurn sg) zero_le_one
    (fun s _ => arc_mem hw hn hsg s)
    (by show surfacePoint (sg * lowAngle) 0 = _
        rw [(arc_ends sg).1, (arc_ends sg).2.2.1])
    (by show surfacePoint (sg * (1 / 2)) 0 = _
        rw [(arc_ends sg).2.1, (arc_ends sg).2.2.2])

/-- The right side arc has trivial word. -/
theorem offWord_sideArc_right (hw : 0 < w) (hn : 0 < n) (a : ℤ) :
    offWord (sideArc hw hn a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)) = 1 := by
  rw [sideArc, offPath, offWord_cast, offWord_upper]
  intro s _
  rw [arcTurn, one_mul]
  exact ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩

/-- The word of the left side arc. -/
theorem offWord_sideArc_left (hw : 0 < w) (hn : 0 < n) (a : ℤ) :
    offWord (sideArc hw hn a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) =
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 := by
  rw [sideArc, offPath, offWord_cast, offWord_lower]
  · rw [(arc_ends _).1, (arc_ends _).2.1, neg_one_mul, neg_one_mul,
      sideWord, sideWord, if_neg (not_lt.2 (outerRadius_pos _ _).le),
      if_pos (outerRadius_lt_one_of_lt meridRadius_lowAngle.le _),
      if_neg (not_lt.2 (outerRadius_pos _ _).le),
      if_neg (not_lt.2 (one_lt_outerRadius_of_le highEnd_lt_meridRadius_half.le _).le),
      one_mul, mul_inv_rev, inv_inv]
  · intro s _
    have h1 : max 0 (min (1 / 4) (min s (1 - s))) ≤ 1 / 4 :=
      max_le (by norm_num) (min_le_left _ _)
    have h0 : (0 : ℝ) ≤ max 0 (min (1 / 4) (min s (1 - s))) := le_max_left _ _
    rw [arcTurn]
    constructor <;> linarith
  · simp [arcTurn]
  · simp [arcTurn]

/-- The two rim arcs end at the same point. -/
theorem rimArc_end {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    surfacePoint (rimPathAngle 1 1) 0 = surfacePoint (rimPathAngle sg 1) 0 := by
  have hc : Real.cos (rimPathAngle sg 1) = Real.cos rimAngle := by
    rcases hsg with rfl | rfl <;> simp [rimPathAngle]
  have hc1 : Real.cos (rimPathAngle 1 1) = Real.cos rimAngle := by simp [rimPathAngle]
  have h0 : ∀ b, Real.cos b = Real.cos rimAngle → surfaceHeight b 0 = 0 := fun b hb => by
    rw [surfaceHeight, holeFn, meridRadius_congr hb, rimAngle_spec.1, sub_self, mul_zero,
      mul_zero, Real.cos_zero, sub_self, mul_zero, add_zero, Real.sqrt_zero, mul_zero]
  exact surfacePoint_eq_iff.2 ⟨by rw [h0 _ hc1, h0 _ hc], hc1.trans hc.symm, 0, by simp⟩

/-- The way from the near point of the rim to the far end of the hole. -/
def rimArc (hw : 0 < w) (hn : 0 < n) (a : ℤ) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    Path (offPoint hw hn a (sg * (1 / 2)) (highEnd_mem hw hn hsg)) (rimEnd hw hn a) :=
  offPath (rimPathAngle sg) (fun _ => 0) (by unfold rimPathAngle; fun_prop) continuous_const
    zero_le_one (fun _ hs => rim_mem hw hn hsg hs)
    (by show surfacePoint (sg * (1 / 2)) 0 = surfacePoint (rimPathAngle sg 0) 0
        rw [rimPathAngle, sub_zero, one_mul, zero_mul, add_zero])
    (rimArc_end hsg)

/-- The rim arcs have trivial word. -/
theorem offWord_rimArc (hw : 0 < w) (hn : 0 < n) (a : ℤ) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    offWord (rimArc hw hn a hsg) = 1 := by
  unfold rimArc offPath
  rw [offWord_cast, offWord_upper]
  exact fun _ _ => ⟨le_rfl, by norm_num⟩

/-- The start of the way below the hole. -/
theorem bottomArc_start : surfacePoint (-1 * lowAngle) 0 =
    surfacePoint ((1 - 0) * (2 * Real.pi - lowAngle) + 0 * lowAngle) 0 := by
  rw [show (1 - 0) * (2 * Real.pi - lowAngle) + 0 * lowAngle = 2 * Real.pi - lowAngle by ring,
    neg_one_mul]
  have hc : Real.cos (-lowAngle) = Real.cos (2 * Real.pi - lowAngle) := by
    rw [Real.cos_neg, Real.cos_two_pi_sub]
  refine surfacePoint_eq_iff.2 ⟨?_, hc, 0, by simp⟩
  rw [surfaceHeight, surfaceHeight, holeFn_congr hc, heightFactor_congr hc, Real.sin_neg,
    Real.sin_two_pi_sub]

/-- With one period, the way below the hole between the two sides of the feet. -/
def bottomArc (hw : 0 < w) (hn : 0 < n) (hnw : n = w) (hco : IsCoprime a (n : ℤ)) :
    Path (lowLeft hw hn a) (lowRight hw hn a) :=
  offPath (fun s => (1 - s) * (2 * Real.pi - lowAngle) + s * lowAngle) (fun _ => 0)
    (by fun_prop) continuous_const zero_le_one (fun s hs => bottom_mem hw hn hnw hco
      (by nlinarith [hs.1, hs.2, lowAngle_bounds.2, Real.pi_gt_three])
      (by nlinarith [hs.1, hs.2, lowAngle_bounds.2, Real.pi_gt_three]))
    bottomArc_start
    (by show surfacePoint (1 * lowAngle) 0 =
          surfacePoint ((1 - 1) * (2 * Real.pi - lowAngle) + 1 * lowAngle) 0
        rw [sub_self, zero_mul, zero_add])

/-- The way below the hole has trivial word. -/
theorem offWord_bottomArc (hw : 0 < w) (hn : 0 < n) (hnw : n = w)
    (hco : IsCoprime a (n : ℤ)) : offWord (bottomArc hw hn hnw hco) = 1 := by
  unfold bottomArc offPath
  rw [offWord_cast, offWord_upper]
  exact fun _ _ => ⟨le_rfl, by norm_num⟩

/-- The pass read at an angle off the interval of the hole. -/
def angleWord (c : ℝ) : FreeGroup (Fin 2) :=
  if meridRadius c < lowEnd then FreeGroup.of 0 else FreeGroup.of 1

section Strip

variable {u v c₀ c₁ : ℝ} {m : ℕ}

/-- The start angle of a strip. -/
theorem offCurve_strip_zero (hs : IsStrip w a n u v m c₀ c₁) :
    stripAngle w a n u v m c₀ c₁ 0 = c₀ := by
  rw [hs.stripAngle_first le_rfl (by norm_num), bend_of_nonpos (by norm_num), zero_mul, add_zero]

/-- The curve along a strip, as a path of the surface off the knot. -/
def stripPath (hs : IsStrip w a n u v m c₀ c₁) {P Q : OffKnot hs.pos_width hs.pos_period a}
    (hP : P.1 = surfacePoint c₀ 0) (hQ : Q.1 = surfacePoint (-c₁) 0) : Path P Q :=
  offPath (stripAngle w a n u v m c₀ c₁) id (continuous_stripAngle _ _ _ _ _) continuous_id
    (Nat.cast_nonneg m) (fun _ hT => hs.mem hT.1 hT.2)
    (by rw [hP, id, offCurve_strip_zero hs])
    (hQ.trans (surfacePoint_eq_iff.2 (by
      obtain ⟨N, hN⟩ := hs.stripAngle_last (show (m : ℝ) - 1 / 3 ≤ m by linarith) le_rfl
      rw [bend_of_le (by linarith), sub_self, zero_mul, add_zero, mul_comm (2 * Real.pi)] at hN
      have hc : Real.cos (stripAngle w a n u v m c₀ c₁ m) = Real.cos (-c₁) := by
        rw [hN, Real.cos_add_int_mul_two_pi]
      refine ⟨?_, hc.symm, -(m : ℤ), by push_cast; simp⟩
      rw [show (id (m : ℝ)) = 0 + ((m : ℤ) : ℝ) by push_cast; simp, surfaceHeight_add_intCast,
        surfaceHeight, surfaceHeight, heightFactor_congr hc, holeFn_congr hc, hN,
        Real.sin_add_int_mul_two_pi])))

/-- **A strip reads the passes of the segment, and then that of its end.** -/
theorem offWord_stripPath (hs : IsStrip w a n u v m c₀ c₁)
    {P Q : OffKnot hs.pos_width hs.pos_period a}
    (hP : P.1 = surfacePoint c₀ 0) (hQ : Q.1 = surfacePoint (-c₁) 0) :
    offWord (stripPath hs hP hQ) = letters w a n (m - 1) * angleWord c₁ := by
  rw [stripPath, offPath, offWord_cast, offWord, map_pathOn,
    reading_turns _ (fun T => outerRadius (stripAngle w a n u v m c₀ c₁ T) T) m fun T hT =>
      ⟨outerRadius_pos _ _, outerMap_offCurve hT⟩]
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := hs.pos; omega⟩
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    Nat.add_sub_cancel, letters]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
    rw [List.mem_range] at hk
    obtain ⟨p1, p2⟩ := hs.pass (show 0 < k + 1 by omega) (show k + 1 < l + 1 by omega)
    rw [passWord, letter]
    split_ifs with h1 h2 h2
    · exact absurd h1 (not_lt.2 (one_lt_outerRadius_of_le (p1 h2).le _).le)
    · rfl
    · rfl
    · exact absurd (outerRadius_lt_one_of_lt (p2 h2).le _) h1
  · obtain ⟨N, hN⟩ := hs.stripAngle_last
      (show ((l + 1 : ℕ) : ℝ) - 1 / 3 ≤ ((l + 1 : ℕ) : ℝ) by linarith) le_rfl
    rw [bend_of_le (by linarith), sub_self, zero_mul, add_zero, mul_comm (2 * Real.pi)] at hN
    have hR : meridRadius (stripAngle w a n u v (l + 1) c₀ c₁ ((l + 1 : ℕ) : ℝ)) = meridRadius c₁ :=
      meridRadius_congr (by rw [hN, Real.cos_add_int_mul_two_pi, Real.cos_neg])
    rw [passWord, angleWord]
    rcases hs.last.radius with h | h
    · rw [if_pos h, if_pos (outerRadius_lt_one_of_lt (by rw [hR]; exact h.le) _)]
    · rw [if_neg (not_lt.2 (one_lt_outerRadius_of_le (by rw [hR]; exact h.le) _).le),
        if_neg (show ¬ meridRadius c₁ < lowEnd by
          linarith [lowEnd_bounds.2, highEnd_bounds.1])]

end Strip

end FloerLinks.Greene.SolidTorusBraid

end
