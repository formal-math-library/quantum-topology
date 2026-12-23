/-
Disjoint arcs in the half-plane between two levels.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PlanarLines

/-!
# Systems of arcs between two levels

An arc of the half-plane of the points `r + t i`, `0 < r`, has two ends, which are vertical
half-lines below the level `0` or above the level `1`.  Two systems of disjoint arcs with the same
ends are isotopic between the levels.

## Main definitions

* `FurtherNotions.AnnularCobordism.IsArc`: the arcs, with their ends.

## Main results

* `FurtherNotions.AnnularCobordism.exists_isSupportedFamily_arcs`: the classification.
-/

open Set Function Filter Topology Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

open PlaneCurve (IsCurveAt)

/-- A positive smooth function that is the absolute value off the interval `(-1, 1)`. -/
def posAbs (y : ℝ) : ℝ := √(y ^ 2 + (1 - Real.smoothTransition (y ^ 2)))

/-- The number under the root in `posAbs` is positive. -/
theorem posAbs_arg_pos (y : ℝ) : 0 < y ^ 2 + (1 - Real.smoothTransition (y ^ 2)) := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · have := Real.smoothTransition.le_one (y ^ 2)
    positivity

/-- The smoothed absolute value is positive. -/
theorem posAbs_pos (y : ℝ) : 0 < posAbs y := Real.sqrt_pos.2 (posAbs_arg_pos y)

/-- The smoothed absolute value is a smooth function. -/
theorem contDiff_posAbs : ContDiff ℝ ∞ posAbs :=
  ((contDiff_id.pow 2).add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.pow 2)))).sqrt fun y => (posAbs_arg_pos y).ne'

/-- Off the interval `(-1, 1)` the smoothed absolute value is the absolute value. -/
theorem posAbs_of_one_le {y : ℝ} (h : 1 ≤ |y|) : posAbs y = |y| := by
  rw [posAbs, Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs y]), sub_self, add_zero,
    Real.sqrt_sq_eq_abs]

/-- The plane as the half-plane between the levels `0` and `1`: far out rays become vertical
segments. -/
def slabChart (z : ℂ) : ℂ :=
  ⟨Real.exp (z.re / posAbs z.im), 2⁻¹ + Real.arctan z.im / Real.pi⟩

/-- The inverse of the chart. -/
def slabChartInv (p : ℂ) : ℂ :=
  ⟨Real.log p.re * posAbs (Real.tan (Real.pi * (p.im - 2⁻¹))), Real.tan (Real.pi * (p.im - 2⁻¹))⟩

/-- The chart of the half-slab is smooth. -/
theorem contDiff_slabChart : ContDiff ℝ ∞ slabChart := by
  have h : slabChart = fun z => Complex.equivRealProdCLM.symm
      (Real.exp (z.re / posAbs z.im), 2⁻¹ + Real.arctan z.im / Real.pi) := rfl
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((Real.contDiff_exp.comp
    (Complex.reCLM.contDiff.div (contDiff_posAbs.comp Complex.imCLM.contDiff)
      fun z => (posAbs_pos _).ne')).prodMk (contDiff_const.add
        ((Real.contDiff_arctan.comp Complex.imCLM.contDiff).div_const _)))

/-- The chart takes its values between the levels `0` and `1`. -/
theorem slabChart_mem (z : ℂ) : slabChart z ∈ halfSlab := by
  have h1 := Real.neg_pi_div_two_lt_arctan z.im
  have h2 := Real.arctan_lt_pi_div_two z.im
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · show 0 < 2⁻¹ + Real.arctan z.im / Real.pi
    rw [← sub_lt_iff_lt_add', zero_sub, lt_div_iff₀ Real.pi_pos]
    linarith
  · show 2⁻¹ + Real.arctan z.im / Real.pi < 1
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ Real.pi_pos]
    linarith

/-- The inverse of the chart, after the chart, is the identity. -/
theorem slabChartInv_slabChart (z : ℂ) : slabChartInv (slabChart z) = z := by
  have h1 : Real.tan (Real.pi * ((slabChart z).im - 2⁻¹)) = z.im := by
    rw [show Real.pi * ((slabChart z).im - 2⁻¹) = Real.arctan z.im by
      simp only [slabChart]
      field_simp
      ring, Real.tan_arctan]
  apply Complex.ext
  · simp only [slabChartInv, h1]
    rw [show (slabChart z).re = Real.exp (z.re / posAbs z.im) from rfl, Real.log_exp,
      div_mul_cancel₀ _ (posAbs_pos _).ne']
  · exact h1

/-- The chart, after its inverse, is the identity of the half-slab. -/
theorem slabChart_slabChartInv {p : ℂ} (hp : p ∈ halfSlab) : slabChart (slabChartInv p) = p := by
  obtain ⟨h0, h1, h2⟩ := hp
  apply Complex.ext
  · simp only [slabChart, slabChartInv]
    rw [mul_div_cancel_right₀ _ (posAbs_pos _).ne', Real.exp_log h0]
  · simp only [slabChart, slabChartInv]
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    field_simp
    ring

/-- The chart of the half-slab has a bijective differential. -/
theorem bijective_fderiv_slabChart (z : ℂ) : Bijective (fderiv ℝ slabChart z) := by
  have hinj : Injective (fderiv ℝ slabChart z) := by
    obtain ⟨h0, h1, h2⟩ := slabChart_mem z
    have hd : DifferentiableAt ℝ slabChartInv (slabChart z) := by
      have ht : DifferentiableAt ℝ (fun p : ℂ => Real.tan (Real.pi * (p.im - 2⁻¹)))
          (slabChart z) := by
        refine DifferentiableAt.comp (g := Real.tan) _ (Real.differentiableAt_tan.2 ?_)
          ((Complex.imCLM.differentiableAt.sub_const _).const_mul _)
        exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
      have hl : DifferentiableAt ℝ (fun p : ℂ => Real.log p.re) (slabChart z) :=
        DifferentiableAt.comp (g := Real.log) _ (Real.differentiableAt_log h0.ne')
          Complex.reCLM.differentiableAt
      exact Complex.equivRealProdCLM.symm.differentiableAt.comp _ ((hl.mul
        (DifferentiableAt.comp (g := posAbs) _ (contDiff_posAbs.differentiable (by simp) _)
          ht)).prodMk ht)
    have h3 := hd.hasFDerivAt.comp z (contDiff_slabChart.differentiable (by simp) z).hasFDerivAt
    rw [show slabChartInv ∘ slabChart = id from funext slabChartInv_slabChart] at h3
    have h4 := h3.unique (hasFDerivAt_id z)
    exact LeftInverse.injective (g := fderiv ℝ slabChartInv (slabChart z)) fun v =>
      congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h4
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ slabChart z).toLinearMap) hinj⟩

/-- A smooth arc of the half-plane.  Its two ends are vertical half-lines, each given by its edge,
`true` for the upper one, and its radius. -/
structure IsArc (K : Set ℂ) (e e' : Bool × ℝ) : Prop where
  isClosed : IsClosed K
  isPreconnected : IsPreconnected K
  isCurveAt : ∀ p ∈ K, IsCurveAt K p
  exists_bound : ∃ a b : ℝ, 0 < a ∧ ∀ p ∈ K, a ≤ p.re ∧ p.re ≤ b
  exists_collar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℂ,
    (p.im < ε → (p ∈ K ↔ (false, p.re) = e ∨ (false, p.re) = e')) ∧
      (1 - ε < p.im → (p ∈ K ↔ (true, p.re) = e ∨ (true, p.re) = e'))

/-- The argument of the ray that an end becomes in the chart. -/
def endAngle (e : Bool × ℝ) : ℝ := (⟨Real.log e.2, if e.1 then 1 else -1⟩ : ℂ).arg

/-- The points on the ray of an end. -/
theorem arg_eq_endAngle_iff {z : ℂ} (hz : z ≠ 0) (e : Bool × ℝ) : z.arg = endAngle e ↔
    z.re = Real.log e.2 * |z.im| ∧ 0 < (if e.1 then 1 else -1) * z.im := by
  set σ : ℝ := if e.1 then 1 else -1 with hσ
  have hσ2 : σ * σ = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  set w : ℂ := ⟨Real.log e.2, σ⟩ with hw
  have hw0 : w ≠ 0 := fun h => by
    have h1 : σ = 0 := congrArg Complex.im h
    rw [h1] at hσ2
    norm_num at hσ2
  have hew : endAngle e = w.arg := rfl
  rw [hew]
  constructor
  · intro h
    have h1 := (Complex.arg_eq_arg_iff hw0 hz).1 h.symm
    have hs : 0 < ‖z‖ / ‖w‖ := div_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw0)
    rw [← Complex.ofReal_div] at h1
    set s := ‖z‖ / ‖w‖
    have h2 : z.re = s * Real.log e.2 := by rw [← h1, Complex.re_ofReal_mul]
    have h3 : z.im = s * σ := by rw [← h1, Complex.im_ofReal_mul]
    have h4 : σ * z.im = s := by rw [h3, mul_left_comm, hσ2, mul_one]
    refine ⟨?_, h4 ▸ hs⟩
    have h5 : |z.im| = s := by
      rw [h3, abs_mul, abs_of_pos hs, show |σ| = 1 by
        rw [hσ]
        split_ifs <;> simp, mul_one]
    rw [h5, h2, mul_comm]
  · rintro ⟨h1, h2⟩
    have h3 : |z.im| = σ * z.im := by
      rw [← abs_of_pos h2, abs_mul, show |σ| = 1 by
        rw [hσ]
        split_ifs <;> simp, one_mul]
    have h4 : z = ((σ * z.im : ℝ) : ℂ) * w := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, h1, h3, mul_comm]
      · rw [Complex.im_ofReal_mul]
        show z.im = σ * z.im * σ
        rw [mul_right_comm, hσ2, one_mul]
    rw [h4, Complex.arg_real_mul _ h2]

variable {K K' : Set ℂ} {e e' : Bool × ℝ}

/-- The order of the ends does not matter. -/
theorem IsArc.symm (h : IsArc K e e') : IsArc K e' e := by
  refine ⟨h.isClosed, h.isPreconnected, h.isCurveAt, h.exists_bound, ?_⟩
  obtain ⟨ε, hε, hc⟩ := h.exists_collar
  refine ⟨ε, hε, fun p => ?_⟩
  rw [or_comm (b := (false, p.re) = e), or_comm (b := (true, p.re) = e)]
  exact hc p

/-- An arc contains the points far out on its ends. -/
theorem IsArc.exists_end_mem (h : IsArc K e e') : ∃ y : ℝ, (⟨e.2, y⟩ : ℂ) ∈ K := by
  obtain ⟨ε, hε, hc⟩ := h.exists_collar
  rcases e with ⟨_ | _, r⟩
  · exact ⟨0, ((hc _).1 hε).2 (Or.inl rfl)⟩
  · exact ⟨1, ((hc _).2 (sub_lt_self 1 hε)).2 (Or.inl rfl)⟩

/-- The ends have positive radii. -/
theorem IsArc.radius_pos (h : IsArc K e e') : 0 < e.2 := by
  obtain ⟨a, b, ha, hab⟩ := h.exists_bound
  obtain ⟨y, hy⟩ := h.exists_end_mem
  exact ha.trans_le (hab _ hy).1

/-- The part of an arc between the levels is connected. -/
theorem IsArc.isPreconnected_inter (h : IsArc K e e') : IsPreconnected (K ∩ halfSlab) := by
  obtain ⟨ε, hε, hc⟩ := h.exists_collar
  obtain ⟨a, b, ha, hab⟩ := h.exists_bound
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  obtain ⟨δ, hδ, h1, h2, h3, h4, h5, h6⟩ : ∃ δ > 0, δ < ε ∧ δ < 1 / 2 ∧ δ ≤ p.im ∧ p.im ≤ 1 - δ ∧
      δ ≤ q.im ∧ q.im ≤ 1 - δ := by
    obtain ⟨⟨-, -, p1, p2⟩, -, -, q1, q2⟩ := hp, hq
    refine ⟨min (min (ε / 2) (1 / 4)) (min (min p.im (1 - p.im)) (min q.im (1 - q.im))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff, gt_iff_lt]
      refine ⟨⟨by linarith, by norm_num⟩, ⟨p1, by linarith⟩, q1, by linarith⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · linarith [(min_le_right (min (ε / 2) (1 / 4)) _).trans
        ((min_le_left (min p.im (1 - p.im)) (min q.im (1 - q.im))).trans (min_le_right _ _))]
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · linarith [(min_le_right (min (ε / 2) (1 / 4)) _).trans
        ((min_le_right (min p.im (1 - p.im)) (min q.im (1 - q.im))).trans (min_le_right _ _))]
  let f : ℂ → ℂ := fun z => ⟨z.re, max δ (min z.im (1 - δ))⟩
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (continuous_const.max
      (Complex.continuous_im.min continuous_const)))
  have hfid : ∀ z : ℂ, δ ≤ z.im → z.im ≤ 1 - δ → f z = z := fun z h7 h8 =>
    Complex.ext rfl (by simp only [f, min_eq_left h8, max_eq_right h7])
  refine ⟨f '' K, ?_, ⟨p, hp.1, hfid p h3 h4⟩, ⟨q, hq.1, hfid q h5 h6⟩,
    h.isPreconnected.image f hf.continuousOn⟩
  rintro _ ⟨z, hz, rfl⟩
  have hfz : f z ∈ K := by
    rcases lt_or_ge z.im δ with h7 | h7
    · have h8 : (f z).im = δ := by
        simp only [f, min_eq_left (show z.im ≤ 1 - δ by linarith), max_eq_left h7.le]
      exact ((hc (f z)).1 (by linarith)).2 (((hc z).1 (by linarith)).1 hz)
    · rcases le_or_gt z.im (1 - δ) with h8 | h8
      · rwa [hfid z h7 h8]
      · have h9 : (f z).im = 1 - δ := by
          simp only [f, min_eq_right h8.le, max_eq_right (show δ ≤ 1 - δ by linarith)]
        exact ((hc (f z)).2 (by linarith)).2 (((hc z).2 (by linarith)).1 hz)
  refine ⟨hfz, ha.trans_le (hab _ hfz).1, ?_, ?_⟩
  · exact hδ.trans_le (le_max_left _ _)
  · exact max_lt (by linarith) ((min_le_right _ _).trans_lt (by linarith))

/-- **In the chart an arc is a line that consists of two rays far out.** -/
theorem IsArc.isRadialLine (h : IsArc K e e') : IsRadialLine (slabChart ⁻¹' K)
    (min (endAngle e) (endAngle e')) (max (endAngle e) (endAngle e')) := by
  have hopen : IsOpenMap slabChart := isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun z => (LinearEquiv.ofBijective (fderiv ℝ slabChart z : ℂ →ₗ[ℝ] ℂ)
      (bijective_fderiv_slabChart z)).toContinuousLinearEquiv)
    fun z => contDiff_slabChart.contDiffAt.hasStrictFDerivAt (by simp)
  refine ⟨h.isClosed.preimage contDiff_slabChart.continuous, ?_, fun p hp =>
    isCurveAt_preimage (h.isCurveAt _ hp) contDiff_slabChart (bijective_fderiv_slabChart p).2, ?_⟩
  · have h1 : slabChart ⁻¹' K = slabChart ⁻¹' (K ∩ halfSlab) := by
      ext z
      exact ⟨fun h => ⟨h, slabChart_mem z⟩, fun h => h.1⟩
    rw [h1]
    exact h.isPreconnected_inter.preimage_of_isOpenMap
      (LeftInverse.injective slabChartInv_slabChart) hopen fun p hp =>
        ⟨_, slabChart_slabChartInv hp.2⟩
  · have h2 : ∀ x : ℝ, x = min (endAngle e) (endAngle e') ∨ x = max (endAngle e) (endAngle e') ↔
        x = endAngle e ∨ x = endAngle e' := fun x => by
      rcases le_total (endAngle e) (endAngle e') with h3 | h3
      · rw [min_eq_left h3, max_eq_right h3]
      · rw [min_eq_right h3, max_eq_left h3, or_comm]
    simp only [h2]
    obtain ⟨a, b, ha, hab⟩ := h.exists_bound
    obtain ⟨ε, hε, hc⟩ := h.exists_collar
    -- the height from which on the chart is in the collar
    set δ : ℝ := min ε (1 / 4)
    have hδ : 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 / 4 := ⟨by positivity, min_le_left _ _, min_le_right _ _⟩
    set y : ℝ := max 1 (Real.tan (Real.pi * (2⁻¹ - δ)))
    have hy : 1 ≤ y := le_max_left _ _
    have hty : Real.pi * (2⁻¹ - δ) ≤ Real.arctan y := by
      rw [← Real.arctan_tan (x := Real.pi * (2⁻¹ - δ)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])]
      exact Real.arctan_strictMono.monotone (le_max_right _ _)
    have htop : ∀ z : ℂ, y < z.im → 1 - ε < (slabChart z).im := fun z hz => by
      have h3 := hty.trans_lt (Real.arctan_strictMono hz)
      have h4 : 2⁻¹ - δ < Real.arctan z.im / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]
        linarith
      show 1 - ε < 2⁻¹ + Real.arctan z.im / Real.pi
      linarith [hδ.2.1]
    have hbot : ∀ z : ℂ, z.im < -y → (slabChart z).im < ε := fun z hz => by
      have h3 := Real.arctan_strictMono hz
      rw [Real.arctan_neg] at h3
      have h4 : Real.arctan z.im / Real.pi < -(2⁻¹ - δ) := by
        rw [div_lt_iff₀ Real.pi_pos]
        linarith
      show 2⁻¹ + Real.arctan z.im / Real.pi < ε
      linarith [hδ.2.1]
    set N : ℝ := |Real.log a| + |Real.log b| + |Real.log e.2| + |Real.log e'.2|
    have hN : 0 ≤ N := by positivity
    refine ⟨N * (y + 1) + y, fun z hz => ?_⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hz
      nlinarith
    rw [arg_eq_endAngle_iff hz0, arg_eq_endAngle_iff hz0, mem_preimage]
    rcases le_or_gt |z.im| y with h3 | h3
    · -- near the equator both sides fail
      have h4 : N * (y + 1) < |z.re| := by
        linarith [Complex.norm_le_abs_re_add_abs_im z]
      have h5 : ∀ l : ℝ, |l| ≤ N → z.re ≠ l * |z.im| := fun l hl h5 => by
        rw [h5, abs_mul, abs_abs] at h4
        nlinarith [mul_le_mul hl h3 (abs_nonneg _) hN]
      have h6 : posAbs z.im ≤ y + 1 := by
        refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by linarith : 0 ≤ y + 1)).le
        have := Real.smoothTransition.nonneg (z.im ^ 2)
        nlinarith [sq_abs z.im, abs_nonneg z.im]
      have h7 : slabChart z ∉ K := fun h7 => by
        obtain ⟨h8, h9⟩ := hab _ h7
        have h10 := Real.log_le_log ha h8
        have h11 := Real.log_le_log (Real.exp_pos _) h9
        rw [show (slabChart z).re = Real.exp (z.re / posAbs z.im) from rfl, Real.log_exp] at h10
        rw [Real.log_exp] at h11
        have h12 : |z.re / posAbs z.im| ≤ N := by
          have h13 := abs_nonneg (Real.log e.2)
          have h14 := abs_nonneg (Real.log e'.2)
          rw [abs_le]
          constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log b),
            abs_nonneg (Real.log a), abs_nonneg (Real.log b)]
        rw [abs_div, abs_of_pos (posAbs_pos _), div_le_iff₀ (posAbs_pos _)] at h12
        nlinarith
      refine iff_of_false h7 ?_
      have h8 := abs_nonneg (Real.log a)
      have h9 := abs_nonneg (Real.log b)
      have h10 := abs_nonneg (Real.log e.2)
      have h11 := abs_nonneg (Real.log e'.2)
      rintro (⟨h12, -⟩ | ⟨h12, -⟩)
      · exact h5 _ (by linarith) h12
      · exact h5 _ (by linarith) h12
    · -- in the collar the arc is vertical
      have h4 : posAbs z.im = |z.im| := posAbs_of_one_le (hy.trans h3.le)
      have h5 : 0 < |z.im| := by linarith
      have h6 : ∀ d : Bool × ℝ, 0 < d.2 →
          (z.re = Real.log d.2 * |z.im| ↔ (slabChart z).re = d.2) := fun d hd => by
        rw [show (slabChart z).re = Real.exp (z.re / posAbs z.im) from rfl, h4, ← div_eq_iff h5.ne']
        exact ⟨fun h => by rw [h, Real.exp_log hd], fun h => by rw [← h, Real.log_exp]⟩
      rw [h6 e h.radius_pos, h6 e' h.symm.radius_pos]
      rcases lt_abs.1 h3 with h7 | h7
      · rw [(hc (slabChart z)).2 (htop z h7)]
        have h8 : ∀ d : Bool × ℝ, 0 < (if d.1 = true then 1 else -1) * z.im ↔ d.1 = true :=
          fun d => by
            rcases d with ⟨_ | _, r⟩
            · simp only [Bool.false_eq_true, if_false, iff_false]
              linarith
            · simp only [if_true, iff_true]
              linarith
        rw [h8, h8, Prod.ext_iff, Prod.ext_iff]
        simp only [eq_comm (a := true), and_comm]
      · rw [(hc (slabChart z)).1 (hbot z (by linarith))]
        have h8 : ∀ d : Bool × ℝ, 0 < (if d.1 = true then 1 else -1) * z.im ↔ d.1 = false :=
          fun d => by
            rcases d with ⟨_ | _, r⟩
            · simp only [Bool.false_eq_true, if_false, iff_true]
              linarith
            · simp only [if_true, Bool.true_eq_false, iff_false]
              linarith
        rw [h8, h8, Prod.ext_iff, Prod.ext_iff]
        simp only [eq_comm (a := false), and_comm]

/-- Different ends become different rays. -/
theorem endAngle_ne (he : 0 < e.2) (he' : 0 < e'.2) (hne : e ≠ e') :
    endAngle e ≠ endAngle e' := fun h => hne <| by
  set z : ℂ := ⟨Real.log e.2, if e.1 then 1 else -1⟩ with hz
  have hz0 : z ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp only [hz, Complex.zero_im] at this
    split_ifs at this <;> norm_num at this
  have h1 := (arg_eq_endAngle_iff hz0 e').1 (show z.arg = _ from h)
  have h2 : |z.im| = 1 := by
    simp only [hz]
    split_ifs <;> simp
  rw [h2, mul_one] at h1
  refine Prod.ext ?_ (Real.log_injOn_pos he he' h1.1)
  have h3 := h1.2
  simp only [hz] at h3
  rcases hb : e.1 with _ | _ <;> rcases hb' : e'.1 with _ | _ <;> rw [hb, hb'] at h3 <;>
    first | rfl | norm_num at h3

/-- Off the slab two arcs with the same ends agree. -/
theorem IsArc.mem_iff_of_notMem (h : IsArc K e e') (h' : IsArc K' e e') {p : ℂ}
    (hp : p ∉ halfSlab) : p ∈ K ↔ p ∈ K' := by
  obtain ⟨a, b, ha, hab⟩ := h.exists_bound
  obtain ⟨a', b', ha', hab'⟩ := h'.exists_bound
  obtain ⟨ε, hε, hc⟩ := h.exists_collar
  obtain ⟨ε', hε', hc'⟩ := h'.exists_collar
  rcases le_or_gt p.re 0 with h1 | h1
  · exact iff_of_false (fun h2 => by linarith [(hab p h2).1]) fun h2 => by linarith [(hab' p h2).1]
  · rcases le_or_gt p.im 0 with h2 | h2
    · rw [(hc p).1 (h2.trans_lt hε), (hc' p).1 (h2.trans_lt hε')]
    · have h3 : 1 ≤ p.im := le_of_not_gt fun h3 => hp ⟨h1, h2, h3⟩
      rw [(hc p).2 (by linarith), (hc' p).2 (by linarith)]

/-- **Systems of arcs are classified by their ends.**  Two finite systems of disjoint arcs with the
same ends are isotopic between the levels. -/
theorem exists_isSupportedFamily_arcs {ι : Type*} [Finite ι] {K K' : ι → Set ℂ}
    {e e' : ι → Bool × ℝ} (h : ∀ i, IsArc (K i) (e i) (e' i)) (h' : ∀ i, IsArc (K' i) (e i) (e' i))
    (hne : ∀ i, e i ≠ e' i) (hd : Pairwise (Disjoint on K)) (hd' : Pairwise (Disjoint on K')) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily halfSlab Θ ∧ ∀ i, Θ 1 '' K i = K' i := by
  have := Fintype.ofFinite ι
  obtain ⟨Θ, hΘ, hΘK⟩ := exists_isSupportedFamily_radialLines (fun i => (h i).isRadialLine)
    (fun i => (h' i).isRadialLine) (fun i j hij => (hd hij).preimage _)
    (fun i j hij => (hd' hij).preimage _)
    (fun i => lt_min (Complex.neg_pi_lt_arg _) (Complex.neg_pi_lt_arg _))
    (fun i => min_lt_max.2 (endAngle_ne (h i).radius_pos (h i).symm.radius_pos (hne i)))
    (fun i => max_le (Complex.arg_le_pi _) (Complex.arg_le_pi _)) Finset.univ
  obtain ⟨R, hR, hRΘ⟩ := hΘ.exists_conj (φ := slabChart) isOpen_univ contDiff_slabChart.contDiffOn
    (LeftInverse.injective slabChartInv_slabChart).injOn fun z _ => bijective_fderiv_slabChart z
  have hR' : IsSupportedFamily halfSlab R := hR.mono (by
    rintro _ ⟨z, -, rfl⟩
    exact slabChart_mem z)
  refine ⟨R, hR', fun i => ?_⟩
  have key : ∀ p, R 1 p ∈ K' i ↔ p ∈ K i := fun p => by
    by_cases hp : p ∈ halfSlab
    · obtain ⟨z, rfl⟩ : ∃ z, slabChart z = p := ⟨_, slabChart_slabChartInv hp⟩
      rw [hRΘ 1 z (mem_univ z)]
      have h1 := hΘK i (Finset.mem_univ i)
      rw [← mem_preimage, ← h1, (hΘ.bijective 1).1.mem_set_image, mem_preimage]
    · rw [hR'.eq_of_notMem 1 hp]
      exact (h' i).mem_iff_of_notMem (h i) hp
  ext q
  obtain ⟨p, rfl⟩ := (hR'.bijective 1).2 q
  rw [(hR'.bijective 1).1.mem_set_image, key]

end FurtherNotions.AnnularCobordism
