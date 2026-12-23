/-
The words on the side of the tube of paths in the chart of the surface.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Chart
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Reading
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOneModel

/-!
# Words on the first side

The straight homotopy to the model forgets the turns along the core, so a path in the chart reads
the quotient of two words of its end points.  These words are `1` over the upper half turn,
`y⁻¹ x` at a pass of the tunnel over the lower half turn, and a whole turn multiplies them by `y`;
so the two angles of a pass differ by a generator.

## Main results

* `FloerLinks.Greene.Sporadic.angleWord`: the word of a point.
* `reading_innerView`: the word of a path.
* `angleWord_upper`, `angleWord_lower`, `angleWord_add_turn`: the values.
-/

open Set Complex Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-! ### The straight homotopy to the model -/

/-- The blend of a point of the surface with the model, in the coordinates of the plane. -/
def innerBlend (s : ℝ) (p : ℝ × ℝ) : ℂ :=
  planeValue ((1 - s) * (surfacePoint p.1 p.2).1 0 + s * (Real.sin p.1 * |Real.cos p.1 - seamCos|))
    ((1 - s) * (surfacePoint p.1 p.2).1 1 + s * (seamLevel + 2 * (Real.cos p.1 - seamCos)))

/-- At the near foot the coordinate along the axis is small. -/
theorem axial_near {a : ℝ} (ha : Real.cos a = seamCos) :
    -2 / 5 < axial a ∧ axial a < 0 := by
  rw [axial_congr (a' := -seamAngle) (by rw [ha, Real.cos_neg, cos_seamAngle])]
  exact axial_neg_seamAngle_bounds

/-- A coordinate along the axis over the norm lies between the coordinate and `0`. -/
theorem abs_coord_one_le (a x : ℝ) : |(surfacePoint a x).1 1| ≤ |axial a| := by
  obtain ⟨-, e1, -, -⟩ := surfacePoint_coords a x
  rw [e1, abs_mul, abs_inv, abs_of_pos (surfaceNorm_pos a x)]
  refine mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ?_)
  exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (surfaceHeight a x), sq_nonneg (axial a)])

/-- The blend stays off the two points. -/
theorem innerBlend_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : 0 ≤ holeFn p.1 p.2) :
    innerBlend s p ∈ twicePuncturedPlane := by
  obtain ⟨α, ξ⟩ := p
  simp only at hp
  obtain ⟨c1, c2⟩ := seamCos_bounds
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  obtain ⟨e0, e1, -, -⟩ := surfacePoint_coords α ξ
  refine planeValue_mem fun hu => ?_
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at hu ⊢
    exact sideOne_bounds (surfacePoint_mem_sideOne hp) hu
  simp only at hu ⊢
  have hq : 0 ≤ (surfaceNorm α ξ)⁻¹ * (√(heightFactor α ξ) * √(holeFn α ξ)) := by
    have := surfaceNorm_pos α ξ
    positivity
  rw [e0, surfaceHeight, show (1 - s) * ((surfaceNorm α ξ)⁻¹ * (Real.sin α * √(heightFactor α ξ) *
      √(holeFn α ξ))) + s * (Real.sin α * |Real.cos α - seamCos|) = Real.sin α * ((1 - s) *
      ((surfaceNorm α ξ)⁻¹ * (√(heightFactor α ξ) * √(holeFn α ξ))) +
      s * |Real.cos α - seamCos|) by ring] at hu
  rcases mul_eq_zero.1 hu with h0 | h0
  · have hcos := Real.sin_eq_zero_iff_cos_eq.1 h0
    obtain ⟨hd, hax⟩ : Real.sin α = 0 ∧ axial α = Real.cos α := by
      refine ⟨h0, ?_⟩
      have hd := (denom_meridRadius_pos α).ne'
      rw [axial, div_eq_iff hd]
      rcases hcos with h | h
      · have e : meridRadius α = 1 := by unfold meridRadius meridHalf; rw [h]; ring
        rw [e, h, denom, offset]
        ring
      · have e : meridRadius α = innerRadius := by unfold meridRadius; rw [h]; ring
        have := slope_rel
        rw [e, h, denom, offset]
        linarith
    have hN : surfaceNorm α ξ = √2 := by
      rw [surfaceNorm, hax, surfaceHeight, hd]
      rcases hcos with e | e <;> rw [e] <;> norm_num
    obtain ⟨-, hl, hu'⟩ := side_spec
    rw [e1, hN, hax, show (√2)⁻¹ * Real.cos α = side * Real.cos α by
      rw [side, ← Real.sqrt_div_self]]
    rcases hcos with e | e <;> rw [e] <;> intro h'
    · have : 7 / 10 ≤ (1 - s) * (side * 1) + s * (seamLevel + 2 * (1 - seamCos)) := by
        nlinarith [hs.2]
      nlinarith
    · have : (1 - s) * (side * -1) + s * (seamLevel + 2 * (-1 - seamCos)) ≤ -7 / 10 := by
        nlinarith [hs.2]
      nlinarith
  · have h1 : 0 ≤ (1 - s) * ((surfaceNorm α ξ)⁻¹ * (√(heightFactor α ξ) * √(holeFn α ξ))) :=
      mul_nonneg (by linarith [hs.2]) hq
    have h2 : 0 ≤ s * |Real.cos α - seamCos| := mul_nonneg hs.1 (abs_nonneg _)
    have hc : Real.cos α = seamCos := by
      have : s * |Real.cos α - seamCos| = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith [abs_eq_zero.1 h]
    obtain ⟨a1, a2⟩ := axial_near hc
    have hv := abs_le.1 ((abs_coord_one_le α ξ).trans
      (show |axial α| ≤ 2 / 5 by rw [abs_of_neg a2]; linarith))
    rw [hc, sub_self, mul_zero, add_zero]
    intro h'
    have hlo : -2 / 5 ≤ (1 - s) * (surfacePoint α ξ).1 1 + s * seamLevel := by
      nlinarith [hs.2]
    have hhi : (1 - s) * (surfacePoint α ξ).1 1 + s * seamLevel ≤ 2 / 5 := by
      nlinarith [hs.2]
    nlinarith

/-- The blend is continuous. -/
theorem continuous_innerBlend : Continuous fun q : ℝ × ℝ × ℝ => innerBlend q.1 q.2 := by
  have hP : Continuous fun q : ℝ × ℝ × ℝ => surfacePoint q.2.1 q.2.2 :=
    continuous_surfacePoint.comp continuous_snd
  have key : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g → Continuous fun q : ℝ × ℝ × ℝ =>
      planeValue ((1 - q.1) * f q + q.1 * (Real.sin q.2.1 * |Real.cos q.2.1 - seamCos|))
        ((1 - q.1) * g q + q.1 * (seamLevel + 2 * (Real.cos q.2.1 - seamCos))) := fun f g hf hg =>
    continuous_planeValue.comp
      ((show Continuous fun q : ℝ × ℝ × ℝ =>
          (1 - q.1) * f q + q.1 * (Real.sin q.2.1 * |Real.cos q.2.1 - seamCos|) by fun_prop).prodMk
        (show Continuous fun q : ℝ × ℝ × ℝ =>
          (1 - q.1) * g q + q.1 * (seamLevel + 2 * (Real.cos q.2.1 - seamCos)) by fun_prop))
  exact key _ _ ((PiLp.continuous_apply 2 _ (0 : Fin 4)).comp (continuous_subtype_val.comp hP))
    ((PiLp.continuous_apply 2 _ (1 : Fin 4)).comp (continuous_subtype_val.comp hP))

/-- The picture of a chart point on the first side. -/
def innerView : C(↥chartDomain, ↥twicePuncturedPlane) := sideOneMap.comp chartOne

/-- The blend as a map of the square of a time and a chart point. -/
def innerBlendMap : C(I × ↥chartDomain, ↥twicePuncturedPlane) :=
  ⟨fun q => ⟨innerBlend q.1 q.2, innerBlend_mem q.1.2 q.2.2.nonneg⟩,
    (continuous_innerBlend.comp (f := fun q : I × ↥chartDomain => ((q.1 : ℝ), (q.2 : ℝ × ℝ)))
      (by fun_prop)).subtype_mk _⟩

/-- The blend starts at the picture of the first side. -/
theorem innerBlendMap_zero (p : ↥chartDomain) : innerBlendMap (0, p) = innerView p := by
  refine Subtype.ext ?_
  show innerBlend 0 p = planeValue _ _
  simp only [innerBlend, sub_zero, one_mul, zero_mul, add_zero]
  rfl

/-- The blend ends at the model. -/
theorem innerBlendMap_one (p : ↥chartDomain) : innerBlendMap (1, p) = modelMap p.1.1 := by
  refine Subtype.ext ?_
  show innerBlend 1 p = modelValue _
  simp only [innerBlend, sub_self, one_mul, zero_mul, zero_add, modelValue]

/-- The way of a point to the model. -/
def innerTrack (p : ↥chartDomain) : Path (innerView p) (modelMap p.1.1) where
  toFun s := innerBlendMap (s, p)
  source' := innerBlendMap_zero p
  target' := innerBlendMap_one p

/-- The word of the model between two angles. -/
def modelWord (a b : ℝ) : FreeGroup (Fin 2) :=
  reading ((Path.segment a b).map modelMap.continuous)

/-- The word of a chart point: the model from the angle `0`, then back to the point. -/
def angleWord (p : ↥chartDomain) : FreeGroup (Fin 2) :=
  modelWord 0 p.1.1 * (reading (innerTrack p))⁻¹

/-- Equal maps read paths alike. -/
theorem reading_map_congr {α : Type*} [TopologicalSpace α] [SimplyConnectedSpace α]
    (f : C(α, ↥twicePuncturedPlane)) {a b : α} (γ δ : Path a b) :
    reading (γ.map f.continuous) = reading (δ.map f.continuous) :=
  reading_congr ((SimplyConnectedSpace.paths_homotopic γ δ).map f)

/-- The words of the model multiply. -/
theorem modelWord_mul (a b c : ℝ) : modelWord a b * modelWord b c = modelWord a c := by
  rw [modelWord, modelWord, ← reading_trans, ← Path.map_trans]
  exact reading_map_congr modelMap _ _

/-- **The word of a path in the chart.** -/
theorem reading_innerView {p q : ↥chartDomain} (γ : Path p q) :
    reading (γ.map innerView.continuous) = (angleWord p)⁻¹ * angleWord q := by
  let A : Path p.1.1 q.1.1 := γ.map (continuous_fst.comp continuous_subtype_val)
  let G : C(I × I, ↥twicePuncturedPlane) :=
    innerBlendMap.comp ⟨fun u => (u.1, γ u.2), by fun_prop⟩
  let bot : Path ((0 : I), (0 : I)) (0, 1) :=
    { toFun := fun t => (0, t), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let right : Path ((0 : I), (1 : I)) (1, 1) :=
    { toFun := fun t => (t, 1), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let left : Path ((0 : I), (0 : I)) (1, 0) :=
    { toFun := fun t => (t, 0), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let top : Path ((1 : I), (0 : I)) (1, 1) :=
    { toFun := fun t => (1, t), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  have hp : G (0, 0) = innerView p := by simp [G, innerBlendMap_zero]
  have hq : G (0, 1) = innerView q := by simp [G, innerBlendMap_zero]
  have hp1 : G (1, 0) = modelMap p.1.1 := by simp [G, innerBlendMap_one]
  have hq1 : G (1, 1) = modelMap q.1.1 := by simp [G, innerBlendMap_one]
  have : ContractibleSpace (I × I) := by
    have hI : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).starConvex (left_mem_Icc.2 zero_le_one) |>.contractibleSpace
        (nonempty_Icc.2 zero_le_one)
    infer_instance
  have key : reading (bot.map G.continuous) * reading (right.map G.continuous) =
      reading (left.map G.continuous) * reading (top.map G.continuous) := by
    rw [← reading_trans, ← reading_trans, ← Path.map_trans, ← Path.map_trans]
    exact reading_map_congr G _ _
  have e1 : reading (bot.map G.continuous) = reading (γ.map innerView.continuous) := by
    rw [← reading_cast (γ.map innerView.continuous) hp hq]
    congr 1
    ext t
    exact congrArg Subtype.val (innerBlendMap_zero (γ t))
  have e2 : reading (right.map G.continuous) = reading (innerTrack q) := by
    rw [← reading_cast (innerTrack q) hq hq1]
    congr 1
    ext t
    simp [G, right, innerTrack]
  have e3 : reading (left.map G.continuous) = reading (innerTrack p) := by
    rw [← reading_cast (innerTrack p) hp hp1]
    congr 1
    ext t
    simp [G, left, innerTrack]
  have e4 : reading (top.map G.continuous) = modelWord p.1.1 q.1.1 := by
    rw [modelWord, reading_map_congr modelMap (Path.segment p.1.1 q.1.1) A,
      ← reading_cast (A.map modelMap.continuous) hp1 hq1]
    congr 1
    ext t
    exact congrArg Subtype.val (innerBlendMap_one (γ t))
  rw [e1, e2, e3, e4] at key
  rw [angleWord, angleWord, eq_mul_inv_of_mul_eq key, ← modelWord_mul 0 p.1.1 q.1.1]
  group

/-! ### The values -/

/-- The imaginary part of the model. -/
theorem modelMap_im (a : ℝ) :
    (modelMap a : ℂ).im = Real.sin a * |Real.cos a - seamCos| := rfl

/-- The real part of the model. -/
theorem modelMap_re (a : ℝ) :
    (modelMap a : ℂ).re = bendReal (1 / 2 + (seamLevel + 2 * (Real.cos a - seamCos))) := rfl

/-- Along a half turn above the axis the model reads nothing. -/
theorem modelWord_upper {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi) :
    modelWord a b = 1 := by
  refine reading_upper _ fun t => ?_
  rw [Path.map_coe, Function.comp_apply, modelMap_im]
  have ht := convex_Icc 0 Real.pi |>.segment_subset ha hb
    (Path.range_segment a b ▸ mem_range_self t)
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2) (abs_nonneg _)

/-- A whole turn of the model reads the loop around both points. -/
theorem modelWord_turn : modelWord 0 (2 * Real.pi) = FreeGroup.of 1 := by
  have hπ := Real.pi_pos
  obtain ⟨c1, c2⟩ := seamCos_bounds
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  rw [← modelWord_mul 0 Real.pi, modelWord_upper ⟨le_rfl, hπ.le⟩ ⟨hπ.le, le_rfl⟩, one_mul,
    modelWord, reading_lower _ (fun t => ?_) (by rw [modelMap_im, Real.sin_pi, zero_mul])
      (by rw [modelMap_im, Real.sin_two_pi, zero_mul]), modelMap_re, modelMap_re, Real.cos_pi,
    Real.cos_two_pi, sideWord,
    if_pos (bendReal_spec.2.2.2.1 _ (by linarith)), sideWord]
  · have := bendReal_spec.2.2.2.2 (1 / 2 + (seamLevel + 2 * (1 - seamCos))) (by linarith)
    rw [if_neg (by linarith), if_neg (by linarith)]
    group
  · rw [Path.map_coe, Function.comp_apply, modelMap_im]
    have ht := convex_Icc Real.pi (2 * Real.pi) |>.segment_subset
      (⟨le_rfl, by linarith⟩ : Real.pi ∈ Icc Real.pi (2 * Real.pi)) ⟨by linarith, le_rfl⟩
      (Path.range_segment Real.pi (2 * Real.pi) ▸ mem_range_self t)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (abs_nonneg _)
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])

/-- The model repeats after whole turns. -/
theorem modelWord_shift (a b : ℝ) (m : ℤ) :
    modelWord (a + 2 * Real.pi * m) (b + 2 * Real.pi * m) = modelWord a b := by
  have h : ∀ c : ℝ, modelMap (c + 2 * Real.pi * m) = modelMap c := fun c =>
    Subtype.ext (modelValue_add c m)
  rw [modelWord, modelWord, ← reading_cast ((Path.segment a b).map modelMap.continuous) (h a) (h b)]
  congr 1
  ext t
  simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, Path.segment_apply,
    AffineMap.lineMap_apply_ring]
  rw [← h ((1 - (t : ℝ)) * a + t * b)]
  refine congrArg (fun c => (modelMap c : ℂ)) ?_
  ring

/-- `m` turns of the model. -/
theorem modelWord_turns (m : ℤ) : modelWord 0 (2 * Real.pi * m) = FreeGroup.of 1 ^ m := by
  have hs : ∀ m : ℤ, modelWord 0 (2 * Real.pi * (m + 1 : ℤ)) =
      modelWord 0 (2 * Real.pi * m) * FreeGroup.of 1 := fun m => by
    rw [← modelWord_mul 0 (2 * Real.pi * m), ← modelWord_turn,
      ← modelWord_shift 0 (2 * Real.pi) m, zero_add]
    congr 2
    push_cast
    ring
  induction m using Int.induction_on with
  | zero =>
    rw [Int.cast_zero, mul_zero, zpow_zero]
    exact modelWord_upper ⟨le_rfl, Real.pi_pos.le⟩ ⟨le_rfl, Real.pi_pos.le⟩
  | succ i hi => rw [hs, hi, zpow_add_one]
  | pred i hi =>
    have h := hs (-(i : ℤ) - 1)
    rw [sub_add_cancel, hi] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

/-- A turn of the angle multiplies the word by the loop around both points; a turn along the core
does not change it. -/
theorem angleWord_add_turn (p q : ↥chartDomain) (m d : ℤ)
    (hq : q.1 = (p.1.1 + 2 * Real.pi * m, p.1.2 + d)) :
    angleWord q = FreeGroup.of 1 ^ m * angleWord p := by
  have hb : ∀ s : I, innerBlendMap (s, q) = innerBlendMap (s, p) := fun s => by
    refine Subtype.ext ?_
    show innerBlend s q = innerBlend s p
    have hc : Real.cos (p.1.1 + 2 * Real.pi * m) = Real.cos p.1.1 := by
      rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
    have hsn : Real.sin (p.1.1 + 2 * Real.pi * m) = Real.sin p.1.1 := by
      rw [mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi]
    have hp : surfacePoint (p.1.1 + 2 * Real.pi * m) (p.1.2 + d) = surfacePoint p.1.1 p.1.2 := by
      refine surfacePoint_eq_iff.2 ⟨?_, hc, d, rfl⟩
      rw [surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, hsn, heightFactor_congr hc,
        holeFn_congr hc]
    simp only [innerBlend, hq, hc, hsn, hp]
  have hm : modelMap q.1.1 = modelMap p.1.1 := by
    rw [hq]; exact Subtype.ext (modelValue_add _ m)
  have ht : reading (innerTrack q) = reading (innerTrack p) := by
    rw [← reading_cast (innerTrack p) (y := innerView q)
      (by simpa [innerBlendMap_zero] using hb 0) hm]
    congr 1
    ext s
    exact congrArg Subtype.val (hb s)
  rw [angleWord, angleWord, ht, ← modelWord_turns, ← mul_assoc, hq,
    ← modelWord_shift 0 p.1.1 m, zero_add, modelWord_mul]

/-- **Over the upper half turn the word is `1`.** -/
theorem angleWord_upper {p : ↥chartDomain} (hp : p.1.1 ∈ Icc (0 : ℝ) Real.pi) :
    angleWord p = 1 := by
  rw [angleWord, modelWord_upper ⟨le_rfl, Real.pi_pos.le⟩ hp, one_mul, inv_eq_one]
  refine reading_upper _ fun s => ?_
  obtain ⟨e0, -, -, -⟩ := surfacePoint_coords p.1.1 p.1.2
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2
  have := surfaceNorm_pos p.1.1 p.1.2
  show 0 ≤ (1 - (s : ℝ)) * _ + _
  rw [e0, surfaceHeight]
  have : 0 ≤ 1 - (s : ℝ) := by linarith [s.2.2]
  have := s.2.1
  positivity

/-- The map of the real axis keeps the interval between the two points. -/
theorem bendReal_mem {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < bendReal r ∧ bendReal r < 1 := by
  obtain ⟨h, h'⟩ := seamRe_bounds
  rw [bendReal]
  split_ifs with hr
  · exact ⟨div_pos h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · have e : (r - seamRe) / (2 * (1 - seamRe)) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have := div_pos (show 0 < r - seamRe by linarith) (show 0 < 2 * (1 - seamRe) by linarith)
    exact ⟨by linarith, by linarith⟩

/-- At both ends of the hole the coordinate along the axis is below a half. -/
theorem abs_axial_lt_half {a : ℝ} (h : meridRadius a = lowEnd ∨ meridRadius a = highEnd) :
    |axial a| < 1 / 2 := by
  rcases h with h | h
  · obtain ⟨a1, a2⟩ := axial_near ((meridRadius_eq_lowEnd_iff a).1 h)
    rw [abs_of_neg a2]; linarith
  · obtain ⟨e1, e2⟩ := highEnd_bounds
    obtain ⟨c1, c2⟩ := holeCentre_bounds
    obtain ⟨s1, s2⟩ := slope_bounds
    have hd := denom_meridRadius_pos a
    rw [axial, h] at *
    have hsl : 0 ≤ (-1 / 5 - slope) * (1 - highEnd ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    have hden : 1 - holeCentre ^ 2 + 1 / 5 * (1 - highEnd ^ 2) ≤ denom (highEnd ^ 2) := by
      unfold denom offset
      linarith
    rw [abs_lt, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> nlinarith

/-- **At a pass of the tunnel over the lower half turn the word is `y⁻¹ x`.** -/
theorem angleWord_lower {p : ↥chartDomain} (hp : p.1.1 ∈ Icc (-Real.pi) 0)
    (h0 : holeFn p.1.1 p.1.2 = 0) (hr : meridRadius p.1.1 = lowEnd ∨ meridRadius p.1.1 = highEnd) :
    angleWord p = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 := by
  obtain ⟨c1, c2⟩ := seamCos_bounds
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  obtain ⟨e0, -, -, -⟩ := surfacePoint_coords p.1.1 p.1.2
  have hu0 : (surfacePoint p.1.1 p.1.2).1 0 = 0 := by
    rw [e0, surfaceHeight, h0]; simp
  rw [angleWord, modelWord, ← reading_symm, ← reading_trans,
    reading_lower _ (fun t => ?_) (by rw [modelMap_im, Real.sin_zero, zero_mul]) (by exact hu0),
    modelMap_re, Real.cos_zero, sideWord, sideWord]
  · have h1 := bendReal_spec.2.2.2.2 (1 / 2 + (seamLevel + 2 * (1 - seamCos))) (by linarith)
    obtain ⟨h2, h3⟩ := abs_lt.1 ((abs_coord_one_le p.1.1 p.1.2).trans_lt (abs_axial_lt_half hr))
    obtain ⟨h4, h5⟩ := bendReal_mem (show 0 < 1 / 2 + (surfacePoint p.1.1 p.1.2).1 1 by linarith)
      (show 1 / 2 + (surfacePoint p.1.1 p.1.2).1 1 < 1 by linarith)
    show (if _ then _ else if _ then _ else _) *
      (if bendReal (1 / 2 + (surfacePoint p.1.1 p.1.2).1 1) < 0 then _ else
        if bendReal (1 / 2 + (surfacePoint p.1.1 p.1.2).1 1) < 1 then _ else _)⁻¹ = _
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos h5, inv_one,
      mul_one]
  · have hsin : ∀ a ∈ Icc (-Real.pi) (0 : ℝ), Real.sin a ≤ 0 := fun a ha =>
      Real.sin_nonpos_of_nonpos_of_neg_pi_le ha.2 ha.1
    have hmem : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
    have := Real.pi_pos
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.map_coe, Function.comp_apply, modelMap_im]
      exact mul_nonpos_of_nonpos_of_nonneg (hsin _ ((convex_Icc (-Real.pi) 0).segment_subset
        ⟨by linarith, le_rfl⟩ hp (Path.range_segment 0 p.1.1 ▸ mem_range_self _))) (abs_nonneg _)
    · rw [Path.symm_apply, Function.comp_apply]
      show (1 - _) * (surfacePoint p.1.1 p.1.2).1 0 + _ * (_ * _) ≤ 0
      rw [hu0, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Subtype.prop (σ _)).1
        (mul_nonpos_of_nonpos_of_nonneg (hsin _ hp) (abs_nonneg _))

end FloerLinks.Greene.Sporadic

end
