/-
Steps of loops in the chart which miss a braid and a family of strands.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.SideTwo
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Strands
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Gaps

/-!
# Steps off the curves

A node is a position between the feet at a whole turn.  Loops that miss the braid and the further
strands are put together from steps between nodes: along a strip, round a foot just above or below
a whole turn, and along a whole turn to the far point of the tunnel.

## Main results

* `FloerLinks.Greene.Sporadic.Model`: a braid and further strands on one scale.
* `Model.Joins`: a chart path off the curves with its word on the second side.
* `Model.joins_strip`, `Model.joins_above`, `Model.joins_below`, `Model.joins_farUpper`,
  `Model.joins_farLower`: the steps.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped unitInterval Manifold

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- The cosine of the meridian angle over the far end of the right hole. -/
def farCos : ℝ := (highEnd - innerRadius) / meridHalf - 1

/-- The meridian angle of the far end. -/
def farAngle : ℝ := Real.arccos farCos

/-- Bounds of the cosine at the far end of the hole. -/
theorem farCos_bounds : seamCos < farCos ∧ farCos < 7 / 8 := by
  obtain ⟨h1, h2⟩ := meridHalf_bounds
  obtain ⟨h3, h4⟩ := innerRadius_bounds
  obtain ⟨-, h6⟩ := lowEnd_bounds
  obtain ⟨h7, h8⟩ := highEnd_bounds
  have h : (lowEnd - innerRadius) / meridHalf < (highEnd - innerRadius) / meridHalf :=
    (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith)
  refine ⟨by unfold seamCos farCos; linarith, ?_⟩
  rw [farCos, sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
  linarith

/-- The cosine of the far angle. -/
theorem cos_farAngle : Real.cos farAngle = farCos :=
  Real.cos_arccos (by linarith [farCos_bounds.1, seamCos_bounds.1]) (by linarith [farCos_bounds.2])

/-- Bounds of the far angle. -/
theorem farAngle_bounds : 1 / 4 < farAngle ∧ farAngle < seamAngle := by
  obtain ⟨h1, h2⟩ := farCos_bounds
  refine ⟨?_, ?_⟩
  · by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := farAngle) (y := 1 / 4)
      (Real.arccos_nonneg _) (by linarith [Real.pi_gt_three]) (not_lt.1 h)
    rw [cos_farAngle] at this
    linarith [cos_quarter]
  · exact Real.arccos_lt_arccos (by linarith [seamCos_bounds.1]) h1 (by linarith)

/-- The far end of the hole in terms of the cosine. -/
theorem meridRadius_eq_highEnd_iff (a : ℝ) :
    meridRadius a = highEnd ↔ Real.cos a = farCos := by
  have hm : meridHalf ≠ 0 := ne_of_gt (lt_trans (by norm_num) meridHalf_bounds.1)
  rw [farCos, meridRadius, eq_sub_iff_add_eq, eq_div_iff hm]
  constructor <;> intro h <;> linarith

/-- A larger cosine is beyond the hole. -/
theorem highEnd_lt_meridRadius {a : ℝ} (h : farCos < Real.cos a) : highEnd < meridRadius a := by
  have hm : 0 < meridHalf := lt_trans (by norm_num) meridHalf_bounds.1
  rw [farCos, sub_lt_iff_lt_add, div_lt_iff₀ hm] at h
  rw [meridRadius]
  linarith

/-- A braid and further strands on one scale. -/
structure Model extends Scale where
  /-- The turns of the braid along the core. -/
  turns : ℕ
  /-- The numerator of its slope. -/
  lift : ℤ
  /-- The denominator of its slope. -/
  period : ℕ
  /-- Its advance in one turn, in positions. -/
  step : ℤ
  /-- The further strands. -/
  line : List Strand
  /-- It turns along the core. -/
  turns_pos : 0 < turns
  /-- The period is positive. -/
  period_pos : 0 < period
  /-- Its slope on the scale. -/
  slope_eq : braidSlope turns lift period = (step : ℝ) / size
  /-- Its end on the scale. -/
  end_eq : endPlace turns lift period = (foot : ℝ) / size

namespace Model

variable (M : Model)

/-- All strands. -/
def strands : List Strand := Scale.braidStrands M.turns M.step ++ M.line

/-- The braid. -/
def braid : Knot.Link (𝓡 3) Knot.SphereTunnel.S3 1 :=
  braidKnot M.turns_pos M.period_pos M.lift

/-- A point of the surface is on one of the further strands. -/
def OnLine (y : Knot.SphereTunnel.S3) : Prop :=
  ∃ s ∈ M.line, ∃ x b, M.toScale.Over s x b ∧ y = surfacePoint b x

/-- A chart point is off the braid and the strands. -/
def IsOff (p : ℝ × ℝ) : Prop :=
  chartMap p ∉ M.braid.carrier ∧ ¬ M.OnLine (chartMap p)

/-- Off the hole, avoiding the strands is enough. -/
theorem isOff_of_avoids {a x : ℝ} (hpos : 0 < holeFn a x)
    (h : M.toScale.Avoids M.strands a x) : M.IsOff (a, x) := by
  refine ⟨M.toScale.notMem_braidKnot M.turns_pos M.period_pos M.slope_eq M.end_eq
    (List.subset_append_left _ _) hpos h, ?_⟩
  rintro ⟨s, hs, y, b, hb, he⟩
  obtain ⟨hh, hc, d, hd⟩ := surfacePoint_eq_iff.1 he
  subst hd
  rw [holeFn_add_intCast] at hpos
  rw [surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, ← heightFactor_congr hc,
    ← holeFn_congr hc] at hh
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc
    (mul_right_cancel₀ (Real.sqrt_pos.2 (heightFactor_pos a y)).ne'
      (mul_right_cancel₀ (Real.sqrt_pos.2 hpos).ne' hh)))
  exact h s (List.mem_append_right _ hs) b
    (by simpa only [Scale.Over, blendAt_add_int] using hb) m (by linarith)

/-- The positions from `p` to `q` are within one band between the feet. -/
def InBand (p q : ℤ) : Prop :=
  let r := p - p / (M.size : ℤ) * M.size
  let r' := q - p / (M.size : ℤ) * M.size
  p ≤ q ∧ (0 < r ∧ r' < M.foot ∨ M.foot < r ∧ r' < M.size)

/-- The positions are within the band of the rim. -/
def InRim (p : ℤ) : Prop :=
  let r := p - p / (M.size : ℤ) * M.size
  0 < r ∧ r < M.foot

instance (p q : ℤ) : Decidable (M.InBand p q) := by unfold InBand; infer_instance

instance (p : ℤ) : Decidable (M.InRim p) := by unfold InRim; infer_instance

/-- The angle of a position of a band in its turn. -/
theorem angle_band (p k : ℤ) :
    (0 < p - k * M.size → p - k * M.size < M.foot →
      |M.toScale.angle p - 2 * Real.pi * k| ≤ 1 / 4) ∧
    (M.foot < p - k * M.size → p - k * M.size < M.size →
      |M.toScale.angle p - (Real.pi + 2 * Real.pi * k)| ≤ 1 / 4) := by
  obtain ⟨g0, g1⟩ := M.toScale.gap_mem
  have hN := M.toScale.size_pos
  set r := p - k * (M.size : ℤ) with hr
  have e : M.toScale.angle p = M.toScale.angle r + 2 * Real.pi * k := by
    rw [← M.toScale.angle_add, hr]; congr 1; ring
  have hr' : ∀ h0 : 0 < r, ∀ h1 : r < M.size,
      M.toScale.angle r = bandAngle M.toScale.gap ((r : ℝ) / M.size) := fun h0 h1 => by
    have hf : (r : ℝ) / M.size ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by exact_mod_cast h0.le) hN.le, (div_lt_one hN).2 (by exact_mod_cast h1)⟩
    rw [Scale.angle, turnAngle, Int.fract_eq_self.2 hf, Int.floor_eq_zero_iff.2 hf]
    simp
  constructor <;> intro h0 h1
  · have hlt : (r : ℝ) / M.size < M.toScale.gap :=
      (div_lt_div_iff_of_pos_right hN).2 (by exact_mod_cast h1)
    obtain ⟨eb, hb⟩ := bandAngle_lower (div_pos (by exact_mod_cast h0) hN) hlt
    rw [e, hr' h0 (h1.trans M.foot_lt), eb, add_sub_cancel_right]
    exact hb
  · have hlt : M.toScale.gap < (r : ℝ) / M.size :=
      (div_lt_div_iff_of_pos_right hN).2 (by exact_mod_cast h0)
    obtain ⟨eb, hb⟩ := bandAngle_upper g0 hlt
      ((div_lt_one hN).2 (by exact_mod_cast h1))
    rw [e, hr' (M.foot_pos.trans h0) h1, eb]
    calc |_| = |((((r : ℝ) / M.size - M.toScale.gap) / (1 - M.toScale.gap) - 1 / 2) / 2)| := by
          congr 1; ring
      _ ≤ 1 / 4 := hb

/-- Between two positions of a band the angle is near the rim or near the centred hole. -/
theorem cos_of_inBand {p q : ℤ} (h : M.InBand p q) {a : ℝ}
    (ha : a ∈ Icc (M.toScale.angle p) (M.toScale.angle q)) :
    (M.InRim p → 7 / 8 ≤ Real.cos a) ∧ (¬ M.InRim p → Real.cos a ≤ -7 / 8) := by
  set k := p / (M.size : ℤ) with hk
  obtain ⟨hpq, hb⟩ := h
  rw [← hk] at hb
  have key : ∀ c : ℝ, |M.toScale.angle p - c| ≤ 1 / 4 → |M.toScale.angle q - c| ≤ 1 / 4 →
      |a - c| ≤ 1 / 4 := fun c h1 h2 => by
    rw [abs_le] at *
    constructor <;> linarith [ha.1, ha.2]
  constructor <;> intro hrim
  · obtain ⟨h0, h1⟩ : 0 < p - k * M.size ∧ q - k * M.size < M.foot := by
      rcases hb with hb | hb
      · exact hb
      · exact absurd hrim.2 (by rw [← hk]; omega)
    have hc := (cos_band (key _ ((M.angle_band p k).1 h0 (by omega))
      ((M.angle_band q k).1 (by omega) h1))).1
    rwa [mul_comm (2 * Real.pi), Real.cos_sub_int_mul_two_pi] at hc
  · obtain ⟨h0, h1⟩ : M.foot < p - k * M.size ∧ q - k * M.size < M.size := by
      rcases hb with hb | hb
      · exact absurd ⟨hb.1, by rw [← hk]; omega⟩ hrim
      · exact hb
    have hc := (cos_band (key _ ((M.angle_band p k).2 h0 (by omega))
      ((M.angle_band q k).2 (by omega) h1))).2
    rwa [show Real.pi + (a - (Real.pi + 2 * Real.pi * k)) = a + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_int_mul_two_pi] at hc

/-- In a band the hole function is positive. -/
theorem holeFn_pos_of_inBand {p q : ℤ} (h : M.InBand p q) {a : ℝ}
    (ha : a ∈ Icc (M.toScale.angle p) (M.toScale.angle q)) (x : ℝ) : 0 < holeFn a x := by
  refine holeFn_pos_of_radius ?_ x
  by_cases hr : M.InRim p
  · exact Or.inr (one_lt_outerRadius ((M.cos_of_inBand h ha).1 hr) x).1
  · exact Or.inl (outerRadius_lt_one ((M.cos_of_inBand h ha).2 hr) x).1

/-- A node: in a band, free of the starts and of the ends of all strands. -/
def IsNode (p : ℤ) : Prop :=
  M.InBand p p ∧ ∀ s ∈ M.strands,
    M.toScale.IsFree (p - 1) p s.bottom s.width ∧ M.toScale.IsFree (p - 1) p s.top s.width

instance (p : ℤ) : Decidable (M.IsNode p) := by unfold IsNode; infer_instance

/-- The chart point of a node after `i` turns. -/
def node {p : ℤ} (hp : M.IsNode p) (i : ℤ) : ↥chartDomain :=
  ⟨(M.toScale.angle p, (i : ℝ)), Or.inl (M.holeFn_pos_of_inBand hp.1 ⟨le_rfl, le_rfl⟩ _)⟩

/-- The pass of a node. -/
def nodePass (p : ℤ) : FreeGroup (Fin 2) :=
  if M.InRim p then FreeGroup.of 1 else FreeGroup.of 0

/-- The word of the side of a node. -/
def nodeSide (p : ℤ) : FreeGroup (Fin 2) :=
  if M.InRim p then (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 else 1

/-- The side and the pass of a node. -/
theorem outerRadius_node {p : ℤ} (hp : M.IsNode p) (x : ℝ) :
    passWord (outerRadius (M.toScale.angle p) x) = M.nodePass p ∧
      sideWord (outerRadius (M.toScale.angle p) x) = M.nodeSide p := by
  obtain ⟨h1, h2⟩ := M.cos_of_inBand hp.1 (a := M.toScale.angle p) ⟨le_rfl, le_rfl⟩
  rw [nodePass, nodeSide]
  split_ifs with h
  · exact passWord_outerRadius_rim (Or.inl (h1 h)) x
  · exact passWord_outerRadius_centre (Or.inl (h2 h)) x

/-! ### The steps -/

/-- A chart path off the curves from `P` to `Q` reading `v` on the second side. -/
def Joins (P Q : ↥chartDomain) (v : FreeGroup (Fin 2)) : Prop :=
  ∃ γ : Path P Q, (∀ t, M.IsOff (γ t).1) ∧ chartReading γ = v

variable {M}

/-- Chains compose with their words. -/
theorem Joins.trans {P Q R : ↥chartDomain} {v v' : FreeGroup (Fin 2)} (h : M.Joins P Q v)
    (h' : M.Joins Q R v') : M.Joins P R (v * v') := by
  obtain ⟨γ, h1, h2⟩ := h
  obtain ⟨δ, h3, h4⟩ := h'
  refine ⟨γ.trans δ, fun t => ?_, by rw [chartReading_trans, h2, h4]⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [h1 _, h3 _]

/-- A chain backwards reads the inverse word. -/
theorem Joins.symm {P Q : ↥chartDomain} {v : FreeGroup (Fin 2)} (h : M.Joins P Q v) :
    M.Joins Q P v⁻¹ := by
  obtain ⟨γ, h1, h2⟩ := h
  exact ⟨γ.symm, fun t => h1 _, by rw [chartReading_symm, h2]⟩

/-- A curve in the plane as a path of the chart. -/
def curvePath (f : I → ℝ × ℝ) (hf : Continuous f) (hpos : ∀ t, IsChartPoint (f t))
    {P Q : ↥chartDomain} (h0 : f 0 = P.1) (h1 : f 1 = Q.1) : Path P Q where
  toFun t := ⟨f t, hpos t⟩
  continuous_toFun := hf.subtype_mk _
  source' := Subtype.ext h0
  target' := Subtype.ext h1

variable (M)

/-- An angle lies just after the one before it. -/
theorem mem_Ioc_angle (p : ℤ) :
    M.toScale.angle p ∈ Ioc (M.toScale.angle (p - 1)) (M.toScale.angle p) :=
  ⟨M.toScale.strictMono_angle (by omega), le_rfl⟩

/-- In the outer thirds of a turn a node is off the braid and the line. -/
theorem isOff_node {p : ℤ} (hp : M.IsNode p) (x : ℝ) {i : ℤ}
    (hx : (i : ℝ) ≤ x ∧ x ≤ i + 1 / 3 ∨ (i : ℝ) + 2 / 3 ≤ x ∧ x < i + 1) :
    M.IsOff (M.toScale.angle p, x) := by
  refine M.isOff_of_avoids (M.holeFn_pos_of_inBand hp.1 ⟨le_rfl, le_rfl⟩ x) ?_
  rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact M.toScale.avoids_low (fun s hs => (hp.2 s hs).1) h0 h1 (M.mem_Ioc_angle p)
  · exact M.toScale.avoids_high (fun s hs => (hp.2 s hs).2) h0 h1 (M.mem_Ioc_angle p)

/-- **Along a strip** a step reads the pass at its end. -/
theorem joins_strip {p q : ℤ} (hp : M.IsNode p) (hq : M.IsNode q)
    (h : ∀ s ∈ M.strands, M.toScale.IsApart p q s) (i : ℤ) :
    M.Joins (M.node hp i) (M.node hq (i + 1)) (M.nodePass q) := by
  set τ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hτ
  let f : I → ℝ × ℝ := fun t =>
    ((1 - τ t) * M.toScale.angle p + τ t * M.toScale.angle q, (i : ℝ) + t)
  have hf : Continuous f := by
    have : Continuous τ := Real.smoothTransition.continuous.comp (by fun_prop)
    fun_prop
  have hoff : ∀ t, 0 < holeFn (f t).1 (f t).2 ∧ M.toScale.Avoids M.strands (f t).1 (f t).2 := by
    intro t
    rcases t.2.2.eq_or_lt with h1 | h1
    · have e1 : τ t = 1 := Real.smoothTransition.one_of_one_le (by rw [h1]; norm_num)
      have e : f t = (M.toScale.angle q, (((i + 1 : ℤ) : ℝ))) := by
        simp only [f]; rw [e1, h1]; push_cast; simp
      rw [e]
      exact ⟨M.holeFn_pos_of_inBand hq.1 ⟨le_rfl, le_rfl⟩ _,
        M.toScale.avoids_low (fun s hs => (hq.2 s hs).1) le_rfl (by simp) (M.mem_Ioc_angle q)⟩
    have hfr : Int.fract ((i : ℝ) + t) = t := by
      rw [Int.fract_intCast_add]; exact Int.fract_eq_self.2 ⟨t.2.1, h1⟩
    have hb : blendAt ((i : ℝ) + t) = τ t := by rw [blendAt, hfr]
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (t : ℝ) (1 / 3) with h0 | h0
      · have e1 : τ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simpa [f, e1] using M.holeFn_pos_of_inBand hp.1 ⟨le_rfl, le_rfl⟩ ((i : ℝ) + t)
      rcases le_or_gt (2 / 3 : ℝ) t with h2 | h2
      · have e1 : τ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        simpa [f, e1] using M.holeFn_pos_of_inBand hq.1 ⟨le_rfl, le_rfl⟩ ((i : ℝ) + t)
      refine holeFn_pos_of_cos_nonpos ?_
      show Real.cos (2 * Real.pi * ((i : ℝ) + t)) ≤ 0
      rw [mul_add, add_comm, mul_comm (2 * Real.pi) (i : ℝ), Real.cos_add_int_mul_two_pi]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    · have := M.toScale.avoids_between h ((i : ℝ) + t)
      simpa only [Scale.piece, hb, f] using this
  refine ⟨curvePath f hf (fun t => Or.inl (hoff t).1) ?_ ?_,
    fun t => M.isOff_of_avoids (hoff t).1 (hoff t).2, ?_⟩
  · simp [f, node, τ, Real.smoothTransition.zero_of_nonpos]
  · simp [f, node, τ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
  · rw [chartReading_up (i := i) _ (fun t => ?_) rfl (by simp [node])]
    · exact (M.outerRadius_node hq _).1
    · show (i : ℝ) + t ∈ _
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The three sides of a rectangle over an interval of angles. -/
theorem joins_hook {p q : ℤ} (hp : M.IsNode p) (hq : M.IsNode q) (hpq : p < q) (i : ℤ) {e : ℝ}
    (he : e = 1 / 3 ∨ e = -1 / 3)
    (hfree : M.toScale.Avoids M.strands (M.toScale.angle p) ((i : ℝ) + e) ∧
      ∀ a ∈ Ioc (M.toScale.angle p) (M.toScale.angle q),
        M.toScale.Avoids M.strands a ((i : ℝ) + e)) :
    ∃ γ : Path (M.node hp i) (M.node hq i), (∀ t, M.IsOff (γ t).1) ∧
      ∀ t, (γ t).1.2 ∈ uIcc (i : ℝ) (i + e) := by
  obtain ⟨hfp, hfree⟩ := hfree
  set A := M.toScale.angle p
  set B := M.toScale.angle q
  have hAB : A < B := M.toScale.strictMono_angle hpq
  have hcos : Real.cos (2 * Real.pi * ((i : ℝ) + e)) ≤ 0 := by
    rw [mul_add, add_comm, mul_comm (2 * Real.pi) (i : ℝ), Real.cos_add_int_mul_two_pi]
    rcases he with rfl | rfl
    · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    · rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
  -- a polygon over the unit interval
  let f : I → ℝ × ℝ := fun t =>
    (A + max 0 (min (3 * (t : ℝ) - 1) 1) * (B - A),
      (i : ℝ) + e * max 0 (min (min (3 * (t : ℝ)) (3 - 3 * (t : ℝ))) 1))
  have hf : Continuous f := by fun_prop
  have hmem : ∀ t, 0 < holeFn (f t).1 (f t).2 ∧ M.IsOff (f t) ∧
      (f t).2 ∈ uIcc (i : ℝ) (i + e) := by
    intro t
    set μ := max 0 (min (min (3 * (t : ℝ)) (3 - 3 * t)) 1) with hμ
    have hμ1 : μ ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hx : (i : ℝ) + e * μ ∈ uIcc (i : ℝ) (i + e) := by
      rcases he with rfl | rfl
      · rw [uIcc_of_le (by linarith)]; constructor <;> nlinarith [hμ1.1, hμ1.2]
      · rw [uIcc_of_ge (by linarith)]; constructor <;> nlinarith [hμ1.1, hμ1.2]
    rcases eq_or_ne μ 1 with h1 | h1
    · -- along the top
      have hs : max 0 (min (3 * (t : ℝ) - 1) 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      have e2 : (f t).2 = i + e := by show (i : ℝ) + e * μ = _; rw [h1, mul_one]
      rw [e2]
      have hpos := holeFn_pos_of_cos_nonpos (a := (f t).1) hcos
      refine ⟨hpos, ?_, e2 ▸ hx⟩
      show M.IsOff ((f t).1, (f t).2)
      rw [e2]
      refine M.isOff_of_avoids hpos ?_
      rcases hs.1.eq_or_lt with h0 | h0
      · have : (f t).1 = A := by simp [f, ← h0]
        rw [this]; exact hfp
      · exact hfree _ ⟨lt_add_of_pos_right _ (mul_pos h0 (by linarith)), by
          show A + _ * (B - A) ≤ B
          nlinarith [hs.2]⟩
    · -- along one of the verticals
      have hend : (f t).1 = A ∨ (f t).1 = B := by
        rcases le_or_gt (3 * (t : ℝ)) 1 with h | h
        · exact Or.inl (by simp [f, max_eq_left ((min_le_left _ _).trans (by linarith) :
            min (3 * (t : ℝ) - 1) 1 ≤ 0)])
        rcases le_or_gt 2 (3 * (t : ℝ)) with h' | h'
        · exact Or.inr (by simp [f, min_eq_right (show (1 : ℝ) ≤ 3 * t - 1 by linarith)])
        · exact absurd (by rw [hμ, min_eq_right (le_min (by linarith) (by linarith)),
            max_eq_right zero_le_one]) h1
      have hflat : (i : ℝ) ≤ i + e * μ ∧ i + e * μ ≤ i + 1 / 3 ∨
          ((i - 1 : ℤ) : ℝ) + 2 / 3 ≤ i + e * μ ∧ i + e * μ < (i - 1 : ℤ) + 1 := by
        push_cast
        rcases he with rfl | rfl
        · left; constructor <;> nlinarith [hμ1.1, hμ1.2]
        rcases hμ1.1.eq_or_lt with h0 | h0
        · left; rw [← h0]; norm_num
        · right; constructor <;> nlinarith [hμ1.2]
      have hoff : ∀ {r : ℤ} (hr : M.IsNode r),
          0 < holeFn (M.toScale.angle r) (i + e * μ) ∧
            M.IsOff (M.toScale.angle r, i + e * μ) := fun {r} hr => by
        refine ⟨M.holeFn_pos_of_inBand hr.1 ⟨le_rfl, le_rfl⟩ _, ?_⟩
        rcases hflat with h | h
        · exact M.isOff_node hr _ (i := i) (Or.inl h)
        · exact M.isOff_node hr _ (i := i - 1) (Or.inr h)
      show 0 < holeFn (f t).1 (i + e * μ) ∧ M.IsOff ((f t).1, i + e * μ) ∧ _
      rcases hend with h | h <;> rw [h]
      exacts [⟨(hoff hp).1, (hoff hp).2, hx⟩, ⟨(hoff hq).1, (hoff hq).2, hx⟩]
  refine ⟨curvePath f hf (fun t => Or.inl (hmem t).1) ?_ ?_, fun t => (hmem t).2.1,
    fun t => (hmem t).2.2⟩
  · simp [f, node, A]
  · simp [f, node, B]; norm_num

/-- **Round a foot just above a whole turn** a step reads nothing. -/
theorem joins_above {p q : ℤ} (hp : M.IsNode p) (hq : M.IsNode q) (hpq : p < q)
    (h : ∀ s ∈ M.strands, M.toScale.IsFree p q s.bottom s.width) (i : ℤ) :
    M.Joins (M.node hp i) (M.node hq i) 1 := by
  obtain ⟨γ, h1, h2⟩ := M.joins_hook hp hq hpq i (Or.inl rfl)
    ⟨M.toScale.avoids_low (fun s hs => (hp.2 s hs).1) (i := i) (by norm_num) le_rfl
      (M.mem_Ioc_angle p),
      fun a ha => M.toScale.avoids_low h (i := i) (by norm_num) le_rfl ha⟩
  refine ⟨γ, h1, chartReading_above γ (fun t => ?_) rfl rfl⟩
  have := h2 t
  rw [uIcc_of_le (by norm_num)] at this
  exact ⟨this.1, by linarith [this.2]⟩

/-- **Round a foot just below a whole turn** a step reads the change of side. -/
theorem joins_below {p q : ℤ} (hp : M.IsNode p) (hq : M.IsNode q) (hpq : p < q)
    (h : ∀ s ∈ M.strands, M.toScale.IsFree p q s.top s.width) (i : ℤ) :
    M.Joins (M.node hp i) (M.node hq i) (M.nodeSide p * (M.nodeSide q)⁻¹) := by
  have hflat : ((i - 1 : ℤ) : ℝ) + 2 / 3 ≤ i + (-1 / 3 : ℝ) ∧
      (i : ℝ) + -1 / 3 < (i - 1 : ℤ) + 1 := by push_cast; constructor <;> linarith
  obtain ⟨γ, h1, h2⟩ := M.joins_hook hp hq hpq i (Or.inr rfl)
    ⟨M.toScale.avoids_high (fun s hs => (hp.2 s hs).2) hflat.1 hflat.2 (M.mem_Ioc_angle p),
      fun a ha => M.toScale.avoids_high h hflat.1 hflat.2 ha⟩
  refine ⟨γ, h1, ?_⟩
  rw [chartReading_below γ (fun t => ?_) rfl rfl, ← (M.outerRadius_node hp i).2,
    ← (M.outerRadius_node hq i).2]
  · rfl
  · have := h2 t
    rw [uIcc_of_ge (by norm_num)] at this
    exact ⟨by linarith [this.1], this.2⟩

/-! ### The far points -/

/-- The further strands are in bands at both ends. -/
def LineInBand : Prop :=
  ∀ s ∈ M.line, M.InBand (s.bottom - s.width) (s.bottom + s.width) ∧
    M.InBand (s.top - s.width) (s.top + s.width)

instance : Decidable M.LineInBand := by unfold LineInBand; infer_instance

/-- The far point over the turn `i`. -/
def farUpper (k i : ℤ) : ↥chartDomain :=
  ⟨(farAngle + 2 * Real.pi * k, (i : ℝ)), Or.inr (by
    have hr : meridRadius (farAngle + 2 * Real.pi * k) = highEnd := by
      rw [meridRadius_eq_highEnd_iff, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi,
        cos_farAngle]
    exact ⟨by rw [holeFn_farEnd hr, mul_comm Real.pi, Real.sin_int_mul_pi]; ring, Or.inr hr⟩)⟩

/-- The same point from below. -/
def farLower (k i : ℤ) : ↥chartDomain :=
  ⟨(-farAngle + 2 * Real.pi * k, (i : ℝ)), Or.inr (by
    have hr : meridRadius (-farAngle + 2 * Real.pi * k) = highEnd := by
      rw [meridRadius_eq_highEnd_iff, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi,
        Real.cos_neg, cos_farAngle]
    exact ⟨by rw [holeFn_farEnd hr, mul_comm Real.pi, Real.sin_int_mul_pi]; ring, Or.inr hr⟩)⟩

variable {M} in
/-- At the far end over a whole turn a point is off the curves. -/
theorem isOff_far (hl : M.LineInBand) {a : ℝ} (ha : meridRadius a = highEnd) (i : ℤ) :
    M.IsOff (a, (i : ℝ)) := by
  have hc := (meridRadius_eq_highEnd_iff a).1 ha
  refine ⟨surfacePoint_notMem M.turns_pos M.period_pos fun d h0 h1 => Or.inl ?_, ?_⟩
  · rw [hc]
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (a := i + d) (by
      have : ((0 : ℤ) : ℝ) ≤ ((i + d : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this)
    have hjw : j < M.turns := by
      have : ((i + d : ℤ) : ℝ) < ((M.turns : ℤ) : ℝ) := by push_cast; linarith
      have : i + d < (M.turns : ℤ) := by exact_mod_cast this
      omega
    rw [show (i : ℝ) + d = ((i + d : ℤ) : ℝ) by push_cast; ring, hj, braidAngle_intCast]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Nat.cast_zero, crossingAngle_zero, Real.cos_neg, cos_seamAngle]
      exact farCos_bounds.1.ne'
    · obtain ⟨s1, s2⟩ := crossingAngle_spec (a := M.lift) M.period_pos hj0 hjw
      by_cases hr : residue M.lift M.period j < residue M.lift M.period M.turns
      · exact (farCos_bounds.2.trans_le (s1 hr)).ne
      · exact fun e => by
          linarith [s2 hr, farCos_bounds.1, seamCos_bounds.1]
  · rintro ⟨s, hs, x, b, hb, he⟩
    obtain ⟨-, hcb, d, hd⟩ := surfacePoint_eq_iff.1 he
    simp only at hcb hd
    have hx : x = ((i - d : ℤ) : ℝ) := by push_cast; linarith
    rw [hx] at hb
    rw [Scale.Over, blendAt_low (i := i - d) le_rfl (by simp)] at hb
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hb
    obtain ⟨h1, h2⟩ := M.cos_of_inBand (hl s hs).1 hb
    rw [hc] at hcb
    by_cases hr : M.InRim (s.bottom - s.width)
    · linarith [h1 hr, farCos_bounds.2]
    · linarith [h2 hr, farCos_bounds.1, seamCos_bounds.1]

/-- A horizontal step at a whole turn up to the far end. -/
theorem joins_level (hl : M.LineInBand) {p q : ℤ} {i : ℤ} {A B : ↥chartDomain}
    (hA : A.1.2 = i) (hB : B.1.2 = i)
    (h : ∀ s ∈ M.strands, M.toScale.IsFree p q s.bottom s.width)
    (hmem : ∀ a ∈ uIcc A.1.1 B.1.1, meridRadius a = highEnd ∨
      highEnd < meridRadius a ∧ a ∈ Ioc (M.toScale.angle p) (M.toScale.angle q)) :
    M.Joins A B 1 := by
  let f : I → ℝ × ℝ := fun t => (A.1.1 + t * (B.1.1 - A.1.1), (i : ℝ))
  have hf : Continuous f := by fun_prop
  have hu : ∀ t : I, (f t).1 ∈ uIcc A.1.1 B.1.1 := fun t => by
    show A.1.1 + _ ∈ _
    rcases le_total A.1.1 B.1.1 with h | h
    · rw [uIcc_of_le h]; constructor <;> nlinarith [t.2.1, t.2.2]
    · rw [uIcc_of_ge h]; constructor <;> nlinarith [t.2.1, t.2.2]
  have hp : ∀ t, IsChartPoint (f t) ∧ M.IsOff (f t) := fun t => by
    rcases hmem _ (hu t) with h1 | ⟨h1, h2⟩
    · exact ⟨Or.inr ⟨by rw [holeFn_farEnd h1]; simp [f, mul_comm Real.pi, Real.sin_int_mul_pi],
        Or.inr h1⟩, M.isOff_far hl h1 i⟩
    · have hpos := holeFn_pos_of_radius (Or.inr h1) (i : ℝ)
      exact ⟨Or.inl hpos, M.isOff_of_avoids hpos
        (M.toScale.avoids_low h (i := i) le_rfl (by simp) h2)⟩
  refine ⟨curvePath f hf (fun t => (hp t).1) ?_ ?_, fun t => (hp t).2,
    chartReading_above (i := i) _ (fun t => ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩) hA hB⟩
  · exact Prod.ext (by simp [f]) (by simp [f, hA])
  · exact Prod.ext (by simp [f]) (by simp [f, hB])

/-- **To the far point from below it.** -/
theorem joins_farUpper (hl : M.LineInBand) {p : ℤ} (k : ℤ) (hp : M.IsNode p) (i : ℤ)
    (hk : 0 < p - k * M.size ∧ p - k * M.size < M.foot)
    (h : ∀ s ∈ M.strands, M.toScale.IsFree (p - 1) (M.foot + k * M.size) s.bottom s.width) :
    M.Joins (M.node hp i) (farUpper k i) 1 := by
  refine M.joins_level hl rfl rfl h fun a ha => ?_
  obtain ⟨hb, -⟩ := M.angle_band p k
  obtain ⟨b1, b2⟩ := abs_le.1 (hb hk.1 hk.2)
  obtain ⟨f1, f2⟩ := farAngle_bounds
  change a ∈ uIcc (M.toScale.angle p) (farAngle + 2 * Real.pi * k) at ha
  rw [uIcc_of_le (by linarith)] at ha
  rcases ha.2.eq_or_lt with rfl | hlt
  · exact Or.inl (by rw [meridRadius_eq_highEnd_iff, mul_comm (2 * Real.pi),
      Real.cos_add_int_mul_two_pi, cos_farAngle])
  refine Or.inr ⟨highEnd_lt_meridRadius ?_, (M.mem_Ioc_angle p).1.trans_le ha.1, ?_⟩
  · rw [← Real.cos_sub_int_mul_two_pi a k, ← Real.cos_abs, ← cos_farAngle]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _)
      (abs_lt.2 ⟨by linarith [ha.1], by linarith⟩)
  · rw [M.toScale.angle_add, Scale.angle, ← Scale.gap, turnAngle,
      Int.fract_eq_self.2 ⟨M.toScale.gap_mem.1.le, M.toScale.gap_mem.2⟩,
      Int.floor_eq_zero_iff.2 ⟨M.toScale.gap_mem.1.le, M.toScale.gap_mem.2⟩,
      bandAngle_self M.toScale.gap_mem.1.ne', Int.cast_zero, mul_zero, add_zero]
    linarith

/-- **From the far point to above it.** -/
theorem joins_farLower (hl : M.LineInBand) {p : ℤ} (k : ℤ) (hp : M.IsNode p) (i : ℤ)
    (hk : 0 < p - k * M.size ∧ p - k * M.size < M.foot)
    (h : ∀ s ∈ M.strands, M.toScale.IsFree (k * M.size) p s.bottom s.width) :
    M.Joins (farLower k i) (M.node hp i) 1 := by
  refine M.joins_level hl rfl rfl h fun a ha => ?_
  obtain ⟨hb, -⟩ := M.angle_band p k
  obtain ⟨b1, b2⟩ := abs_le.1 (hb hk.1 hk.2)
  obtain ⟨f1, f2⟩ := farAngle_bounds
  change a ∈ uIcc (-farAngle + 2 * Real.pi * k) (M.toScale.angle p) at ha
  rw [uIcc_of_le (by linarith)] at ha
  rcases ha.1.eq_or_lt with rfl | hlt
  · exact Or.inl (by rw [meridRadius_eq_highEnd_iff, mul_comm (2 * Real.pi),
      Real.cos_add_int_mul_two_pi, Real.cos_neg, cos_farAngle])
  refine Or.inr ⟨highEnd_lt_meridRadius ?_, ?_, ha.2⟩
  · rw [← Real.cos_sub_int_mul_two_pi a k, ← Real.cos_abs, ← cos_farAngle]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _)
      (abs_lt.2 ⟨by linarith, by linarith [ha.2]⟩)
  · rw [show k * (M.size : ℤ) = 0 + k * M.size by ring, M.toScale.angle_add, Scale.angle,
      Int.cast_zero, zero_div, turnAngle, Int.fract_zero, bandAngle_zero, Int.floor_zero,
      Int.cast_zero, mul_zero, add_zero]
    linarith

end Model

end FloerLinks.Greene.Sporadic

end
