/-
The coordinates of the transport to the page of angle `π`.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutAnnuli
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutTorus
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Proofs.TurnField

/-!
# The coordinates of the transport

The transport to the page of angle `π` carries the solid torus of a critical point to its annulus.
In the coordinates of both it is smooth, also at the core.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.contDiffOn_cutCoord`: the coordinates are smooth.
* `FurtherProofs.ContactClass.LefschetzFlow.norm_cutCoord`: they lie near the annulus.
* `FurtherProofs.ContactClass.LefschetzFlow.page_cutTorus`: the transport of the solid torus.
* `FurtherProofs.ContactClass.LefschetzFlow.exists_cutTorus_eq`: what is carried to the annulus.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Function Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} {f : LefschetzFlow ρ c F C} {k s δ : ℝ} {p : V} {u x y z : ℂ}

/-- An orbit that passes a bidisc leaves it at the point with the same invariant. -/
theorem exists_apply_eq_outPoint (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) (hx0 : x ≠ 0)
    (hxy : ‖x‖ * ‖y‖ < (f.size / 2) ^ 2) :
    ∃ t, f t (saddlePoint (f.chart p) x y) = f.outPoint p (x / ‖x‖) (conj x * y) := by
  have hr := half_pos f.size_pos
  have hs0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast f.size_pos.ne'
  have hx1 := norm_pos_iff.2 hx0
  have hx1' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx1.ne'
  have he : Real.exp (Real.log (f.size / 2 / ‖x‖)) = f.size / 2 / ‖x‖ :=
    Real.exp_log (div_pos hr hx1)
  refine ⟨Real.log (f.size / 2 / ‖x‖), ?_⟩
  rw [f.apply_saddlePoint p hp x y _ hx hy (by
    rw [he, div_mul_cancel₀ _ hx1.ne']
    exact half_lt_self f.size_pos) (by
    rw [Real.exp_neg, he, inv_div, div_mul_eq_mul_div, div_lt_iff₀ hr]
    nlinarith), outPoint, Real.exp_neg, he]
  congr 1
  · push_cast
    field_simp
  · have h1 : conj x * x = (‖x‖ : ℂ) ^ 2 := Complex.conj_mul' x
    push_cast
    field_simp
    linear_combination -y * h1

/-- An orbit that passes a bidisc enters it at the point with the same invariant. -/
theorem exists_apply_eq_inPoint (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) (hy0 : y ≠ 0)
    (hxy : ‖x‖ * ‖y‖ < (f.size / 2) ^ 2) :
    ∃ t, f t (saddlePoint (f.chart p) x y) = f.inPoint p (y / ‖y‖) (conj x * y) := by
  have hr := half_pos f.size_pos
  have hs0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast f.size_pos.ne'
  have hy1 := norm_pos_iff.2 hy0
  have hy1' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
  have he : Real.exp (Real.log (‖y‖ / (f.size / 2))) = ‖y‖ / (f.size / 2) :=
    Real.exp_log (div_pos hy1 hr)
  refine ⟨Real.log (‖y‖ / (f.size / 2)), ?_⟩
  rw [f.apply_saddlePoint p hp x y _ hx hy (by
    rw [he, div_mul_eq_mul_div, div_lt_iff₀ hr]
    nlinarith) (by
    rw [Real.exp_neg, he, inv_div, div_mul_cancel₀ _ hy1.ne']
    exact half_lt_self f.size_pos), inPoint, Real.exp_neg, he]
  congr 1
  · have h1 : conj y * y = (‖y‖ : ℂ) ^ 2 := Complex.conj_mul' y
    simp only [map_mul, Complex.conj_conj]
    push_cast
    field_simp
    linear_combination -x * h1
  · push_cast
    field_simp

/-- A positive multiple of a point of the circle determines the point. -/
theorem circle_eq_of_mul_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v w : Circle}
    (h : (a : ℂ) * v = b * w) : v = w := by
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at h1
  rw [h1] at h
  exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hb.ne') h)

/-- A continuous function on an interval whose values are multiples of `π` is constant. -/
theorem eq_zero_of_continuousOn_uIcc {g : ℝ → ℝ} {a : ℝ} (hg : ContinuousOn g (uIcc 0 a))
    (h0 : g 0 = 0) (h : ∀ b ∈ uIcc 0 a, ∃ n : ℤ, g b = n * Real.pi) : g a = 0 := by
  obtain ⟨n, hn⟩ := h a right_mem_uIcc
  by_contra hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hn)
  have hpi := Real.pi_pos
  have key : ∀ r : ℝ, r ∈ uIcc (g 0) (g a) → ∃ m : ℤ, r = m * Real.pi := fun r hr => by
    obtain ⟨b, hb, rfl⟩ := intermediate_value_uIcc hg hr
    exact h b hb
  rw [h0, hn] at key
  rcases lt_or_gt_of_ne hn0 with h1 | h1
  · obtain ⟨m, hm⟩ := key (-(Real.pi / 2)) (by
      have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
      rw [uIcc_of_ge (mul_nonpos_of_nonpos_of_nonneg (h2.trans (by norm_num)) hpi.le)]
      constructor <;> nlinarith)
    have h3 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      nlinarith [mul_left_cancel₀ hpi.ne' (show Real.pi * (2 * m + 1) = Real.pi * 0 by linarith)]
    have h4 : 2 * m + 1 = 0 := by exact_mod_cast h3
    omega
  · obtain ⟨m, hm⟩ := key (Real.pi / 2) (by
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
      rw [uIcc_of_le (mul_nonneg (zero_le_one.trans h2) hpi.le)]
      constructor <;> nlinarith)
    have h3 : ((2 * m - 1 : ℤ) : ℝ) = 0 := by
      push_cast
      nlinarith [mul_left_cancel₀ hpi.ne' (show Real.pi * (2 * m - 1) = Real.pi * 0 by linarith)]
    have h4 : 2 * m - 1 = 0 := by exact_mod_cast h3
    omega

namespace IsCutScale

variable (h : f.IsCutScale k s δ)
include h

/-- A point near a critical point is turned by `α` near the zero fibre: the real part of its
invariant grows by half of `α`. -/
theorem exists_slide_eq_saddlePoint (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C)
    (hp : p ∈ C) (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 2 * k) (hzδ : |z.re| ≤ k * δ) {α : ℝ}
    (hα : |α| ≤ 2 * k * δ) :
    ∃ x y : ℂ, ‖x‖ < f.size / 2 ∧ f.size / 4 < ‖y‖ ∧ ‖y‖ < f.size ∧
      |(conj x * y).im - z.im| < k / 8 ∧ (conj x * y).re = z.re + α / 2 ∧
        f.slide s (Circle.exp α) (f.inPoint p u z) = saddlePoint (f.chart p) x y := by
  have hr := half_lt_self f.size_pos
  have hq := (h.level_inPoint_lt hp hu hz).le
  have hlt := h.norm_lt_depth p hp u z hu hz hzδ
  have hq' := f.isRadialFlow.apply_le hρ hq h.time_nonpos
  have hI : ∀ β ∈ uIcc 0 α, |β| ≤ 2 * k * δ := fun β hβ => by
    refine le_trans ?_ hα
    have := abs_sub_left_of_mem_uIcc hβ
    simpa using this
  set X : ℝ → V := fun β => f.slide s (Circle.exp β) (f.inPoint p u z) with hX
  have hXβ : ∀ β ∈ uIcc 0 α, ∃ x y : ℂ, ‖x‖ < f.size / 2 ∧ f.size / 4 < ‖y‖ ∧ ‖y‖ < f.size ∧
      |(conj x * y).im - z.im| < k / 8 ∧ X β = saddlePoint (f.chart p) x y := fun β hβ =>
    h.exists_slide_eq p hp u z hu hz hzδ β (hI β hβ)
  set g : ℝ → ℝ := fun β =>
    (conj (saddleCoord (f.chart p) (X β)).1 * (saddleCoord (f.chart p) (X β)).2).re with hg
  -- the value of `F` at the moved point
  have hexp : ∀ β ∈ uIcc 0 α, ∃ n : ℤ, g β - z.re - β / 2 = n * Real.pi := fun β hβ => by
    obtain ⟨x, y, hx, -, hy, -, hxy⟩ := hXβ β hβ
    have hXc : ρ (X β) ≤ c := by
      rw [hxy]
      exact (f.level_saddlePoint_lt p hp x y (hx.trans hr) hy).le
    have h1 := apply_saddlePoint_eq_norm_mul hp (hx.trans hr) hy
    have h2 := apply_saddlePoint_eq_norm_mul hp ((h.norm_div_lt hu hz).trans hr)
      ((norm_half_size_mul f hu).trans_lt hr)
    rw [conj_mul_inPoint f hu, ← inPoint] at h2
    have hgβ : g β = (conj x * y).re := by
      simp only [hg, hxy, saddleCoord_saddlePoint (f.mem_target p hp x y (hx.trans hr) hy)]
    rw [← hgβ, ← hxy] at h1
    have h3 : f s (X β) = f.turn (Circle.exp β) (f s (f.inPoint p u z)) := by
      simp only [hX, slide]
      rw [← f.isRadialFlow.map_add, add_neg_cancel, f.isRadialFlow.map_zero]
    obtain ⟨a, ha, h4, -⟩ := f.isRadialFlow.exists_mul hρ hq h.time_nonpos
    obtain ⟨b, hb, h5, -⟩ := f.isRadialFlow.exists_mul hρ hXc h.time_nonpos
    rw [h3, apply_turn hq' hlt (Circle.norm_coe _).le] at h5
    have h0 := norm_pos_iff.2 (h.apply_inPoint_ne_zero hF hp hu hz)
    have h0' : 0 < ‖F (X β)‖ := by
      rw [hxy, f.norm_apply_saddlePoint hp (hx.trans hr) hy]
      exact mul_pos (Real.exp_pos _)
        (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)))
    have h6 : Circle.exp ((F p).arg + 2 * g β) = Circle.exp (β + ((F p).arg + 2 * z.re)) := by
      refine circle_eq_of_mul_eq (mul_pos (zero_lt_one.trans_le ha) h0')
        (mul_pos (zero_lt_one.trans_le hb) h0) ?_
      rw [Circle.exp_add β, Circle.coe_mul, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc,
        ← h1, h5]
      linear_combination (-(b * Circle.exp β : ℂ)) * h4 + (b * Circle.exp β : ℂ) * h2
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h6
    exact ⟨n, by linarith⟩
  have hcont : ContinuousOn (fun β => g β - z.re - β / 2) (uIcc 0 α) := fun β hβ => by
    obtain ⟨x, y, hx, -, hy, -, hxy⟩ := hXβ β hβ
    have h1 : Continuous X := by
      refine (f.isRadialFlow.contMDiff.continuous.comp (by fun_prop : Continuous fun x : V =>
        (-s, x))).comp (f.tube.contMDiff_toFun.continuous.comp (continuous_const.prodMk ?_))
      exact (continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const
    have h2 : ContinuousAt (fun β => saddleCoord (f.chart p) (X β)) β := by
      refine ContinuousAt.comp (g := saddleCoord (f.chart p))
        (contMDiffAt_saddleCoord (f.chart_mem p hp) ?_).continuousAt h1.continuousAt
      rw [hxy]
      exact saddlePoint_mem_source (f.mem_target p hp x y (hx.trans hr) hy)
    have h3 : ContinuousAt g β := Complex.continuous_re.continuousAt.comp
      ((Complex.continuous_conj.continuousAt.comp h2.fst).mul h2.snd)
    exact ((h3.sub continuousAt_const).sub (by fun_prop)).continuousWithinAt
  have hg0 : g 0 = z.re := by
    have h1 : X 0 = f.inPoint p u z := by
      simp only [hX, slide, Circle.exp_zero, Circle.coe_one]
      rw [turn_one hq' hlt, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]
    simp only [hg, h1]
    rw [inPoint, saddleCoord_saddlePoint (f.mem_target p hp _ _ ((h.norm_div_lt hu hz).trans hr)
      ((norm_half_size_mul f hu).trans_lt hr)), conj_mul_inPoint f hu]
  have key := eq_zero_of_continuousOn_uIcc hcont (by simp [hg0]) hexp
  obtain ⟨x, y, hx, hy, hy', him, hxy⟩ := hXβ α right_mem_uIcc
  refine ⟨x, y, hx, hy, hy', him, ?_, hxy⟩
  rw [hg] at key
  simp only [hxy, saddleCoord_saddlePoint (f.mem_target p hp x y (hx.trans hr) hy')] at key
  linarith

/-- The orbits of the solid tori are near the ones that end at a critical point. -/
theorem bounds_of_mem_cutBox {ζ : ℂ} (hζ : ζ ∈ cutBox δ) : ‖(k : ℂ) * ζ‖ ≤ 2 * k ∧
    |((k : ℂ) * ζ).re| ≤ k * δ ∧ |-(2 * k * ζ.re)| ≤ 2 * k * δ := by
  have hk := h.scale_pos
  refine ⟨h.norm_mul_le hζ, ?_, ?_⟩
  · rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left hζ.1.le hk.le
  · rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hζ.1.le (by positivity)

end IsCutScale

/-- The coordinates have the period of the angle. -/
theorem cutCoord_add (f : LefschetzFlow ρ c F C) (b : ℝ) (ζ : ℂ) :
    f.cutCoord k s p (b + 2 * Real.pi, ζ) = f.cutCoord k s p (b, ζ) := by
  simp only [cutCoord, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The coordinates are polar coordinates on the page of the core. -/
theorem cutCoord_mul_I (hρ : IsSteinFillable.IsSteinDomain ρ c) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (b : ℝ) {w : ℝ} (hw : |w| < 1) :
    f.cutCoord k s p (b, w * Complex.I) = (3 / 2 - w) * Complex.exp (b * Complex.I) := by
  have hu := Circle.norm_coe (Circle.exp b)
  have hζ : (w * Complex.I : ℂ) ∈ cutBox δ := by
    constructor <;> simp [h.width_pos, hw]
  obtain ⟨h1, h2, -⟩ := h.bounds_of_mem_cutBox hζ
  have h3 := h.norm_lt_depth p hp _ _ hu h1 h2
  have h4 := f.isRadialFlow.apply_le hρ.1.continuous (h.level_inPoint_lt hp hu h1).le
    h.time_nonpos
  have h5 := f.mem_target p hp _ _ ((h.norm_div_lt hu h1).trans (half_lt_self f.size_pos))
      ((norm_half_size_mul f hu).trans_lt (half_lt_self f.size_pos))
  have h6 : f.slide s (Circle.exp (-(2 * k * (w * Complex.I : ℂ).re)))
      (f.inPoint p (Circle.exp b) (k * (w * Complex.I))) =
        f.inPoint p (Circle.exp b) (k * (w * Complex.I)) := by
    have h7 : (Circle.exp (-(2 * k * (w * Complex.I : ℂ).re)) : ℂ) = 1 := by simp
    rw [slide, h7, turn_one h4 h3, ← f.isRadialFlow.map_add, neg_add_cancel,
      f.isRadialFlow.map_zero]
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast h.scale_pos.ne'
  rw [cutCoord, h6, blockCoord_eq f k hu (z := k * (w * Complex.I)) (t := 0) (by
    rw [inPoint, saddleCoord_saddlePoint h5]; simp) (by
    rw [inPoint, saddleCoord_saddlePoint h5]; simp), Circle.coe_exp]
  congr 1
  simp
  field_simp

/-- The norm of the coordinate in the annulus of a point of the bidisc. -/
theorem norm_blockCoord (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) (hy0 : y ≠ 0)
    (hxy : (conj x * y).im / k ≤ 3 / 2) :
    ‖f.blockCoord k p (saddlePoint (f.chart p) x y)‖ = 3 / 2 - (conj x * y).im / k := by
  rw [blockCoord, saddleCoord_saddlePoint (f.mem_target p hp x y hx hy), norm_mul, norm_div,
    Complex.norm_real, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hy0), mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 hxy)]

/-- The coordinates of the transport lie near the annulus. -/
theorem norm_cutCoord (h : f.IsCutScale k s δ) (hp : p ∈ C) (b : ℝ) {ζ : ℂ} (hζ : ζ ∈ cutBox δ) :
    |‖f.cutCoord k s p (b, ζ)‖ - (3 / 2 - ζ.im)| < 1 / 8 := by
  have hk := h.scale_pos
  obtain ⟨h1, h2, h3⟩ := h.bounds_of_mem_cutBox hζ
  obtain ⟨x, y, hx, hy, hy', him, hxy⟩ :=
    h.exists_slide_eq p hp _ _ (Circle.norm_coe (Circle.exp b)) h1 h2 _ h3
  have h4 : |(conj x * y).im / k - ζ.im| < 1 / 8 := by
    have h5 : (conj x * y).im / k - ζ.im = ((conj x * y).im - ((k : ℂ) * ζ).im) / k := by
      rw [Complex.im_ofReal_mul]
      field_simp
    rw [h5, abs_div, abs_of_pos hk, div_lt_iff₀ hk]
    linarith
  have h5 := abs_lt.1 h4
  have h6 := abs_lt.1 hζ.2
  rw [cutCoord, hxy, norm_blockCoord hp (hx.trans (half_lt_self f.size_pos)) hy'
    (norm_pos_iff.1 (lt_trans (div_pos ((norm_nonneg _).trans_lt hy') zero_lt_four) hy))
        (by linarith [h5.2, h6.2]),
    sub_sub_sub_cancel_left, abs_sub_comm]
  exact h4

/-- The coordinates of the transport are smooth. -/
theorem contDiffOn_cutCoord (hF : IsLefschetzFunction ρ c F C) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) : ContDiffOn ℝ ∞ (f.cutCoord k s p) (univ ×ˢ cutBox δ) := fun q hq => by
  have hr := half_lt_self f.size_pos
  have hu := Circle.norm_coe (Circle.exp q.1)
  obtain ⟨h1, h2, h3⟩ := h.bounds_of_mem_cutBox hq.2
  obtain ⟨x, y, hx, hy, hy', -, hxy⟩ := h.exists_slide_eq p hp _ _ hu h1 h2 _ h3
  have hxy' := f.mem_target p hp x y (hx.trans hr) hy'
  have hfs : ∀ t : ℝ, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (f t) := fun t =>
    f.isRadialFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  -- the point where the orbit comes in
  have hin : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℝ × ℂ => f.inPoint p (Circle.exp q.1) (k * q.2)) q := by
    refine ContMDiffAt.comp (g := fun z : ℂ × ℂ => saddlePoint (f.chart p) z.1 z.2)
      (f := fun q : ℝ × ℂ => (conj (k * q.2 : ℂ) * Circle.exp q.1 / (f.size / 2 : ℂ),
        (f.size / 2 : ℂ) * Circle.exp q.1)) q
      (contMDiffAt_saddlePoint (f.chart_mem p hp) (f.mem_target p hp _ _
        ((h.norm_div_lt hu h1).trans hr) ((norm_half_size_mul f hu).trans_lt hr)))
      (ContDiff.contMDiff ?_).contMDiffAt
    exact (((hc.comp (contDiff_const.mul contDiff_snd)).mul contDiff_exp_fst).div_const _).prodMk
      (contDiff_const.mul contDiff_exp_fst)
  have hl : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => (Circle.exp (-(2 * k * q.2.re)) : ℂ)) q := by
    refine (ContDiff.contMDiff ?_).contMDiffAt
    have h4 : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((-(2 * k * q.2.re) : ℝ), q.2) :=
      (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)).neg.prodMk contDiff_snd
    exact contDiff_exp_fst.comp h4
  have hslide : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun q : ℝ × ℂ =>
      f.slide s (Circle.exp (-(2 * k * q.2.re))) (f.inPoint p (Circle.exp q.1) (k * q.2))) q :=
    (hfs (-s)).contMDiffAt.comp q (contMDiffAt_turn hF.contMDiff
      ((hfs s).contMDiffAt.comp q hin) hl)
  refine (ContMDiffAt.contDiffAt (ContMDiffAt.comp (g := f.blockCoord k p) q ?_
    hslide)).contDiffWithinAt
  rw [hxy]
  refine contMDiffAt_blockCoord f k hp (saddlePoint_mem_source hxy') ?_
  rw [saddleCoord_saddlePoint hxy']
  exact norm_pos_iff.1 (lt_trans (by linarith [f.size_pos]) hy)

/-- The point where an orbit is when it has been turned near the zero fibre. -/
theorem apply_slide (l : ℂ) (q : V) : f s (f.slide s l q) = f.turn l (f s q) := by
  rw [slide, ← f.isRadialFlow.map_add, add_neg_cancel, f.isRadialFlow.map_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M]
  {ι : M → V}

/-- The points near a critical point whose values lie on the ray of the critical value are carried
to the annulus. -/
theorem page_saddlePoint (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) (hy0 : y ≠ 0)
    (hre : (conj x * y).re = 0) (him : |(conj x * y).im| ≤ 5 / 4 * k)
    (hs : ‖F (f s (saddlePoint (f.chart p) x y))‖ < f.depth) :
    f.page ι (saddlePoint (f.chart p) x y) =
      f.cutAnnulus ι k p (f.blockCoord k p (saddlePoint (f.chart p) x y)) := by
  have hk := h.scale_pos
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hy1 : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy0
  have hz : conj x * y = ((conj x * y).im : ℂ) * Complex.I :=
    Complex.ext (by simpa using hre) (by simp)
  have hn : ‖conj x * y‖ = |(conj x * y).im| := by
    conv_lhs => rw [hz]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hn2 : ‖conj x * y‖ ≤ 2 * k := by
    rw [hn]
    exact him.trans (mul_le_mul_of_nonneg_right (by norm_num) hk.le)
  have hu : ‖y / (‖y‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hy0)]
  obtain ⟨t, ht⟩ := exists_apply_eq_inPoint hp hx hy hy0 (by
    rw [← Complex.norm_conj x, ← norm_mul]
    exact hn2.trans_lt h.lt_sq)
  have hpos : 0 < 3 / 2 - (conj x * y).im / k := by
    have h1 : (conj x * y).im / k ≤ 5 / 4 := by
      rw [div_le_iff₀ hk]
      exact (le_abs_self _).trans him
    linarith
  have hF0 : F (saddlePoint (f.chart p) x y) ≠ 0 := by
    rw [← norm_pos_iff, f.norm_apply_saddlePoint hp hx hy]
    exact mul_pos (Real.exp_pos _)
      (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)))
  have h1 := page_apply hρ hF hι (f.level_saddlePoint_lt p hp x y hx hy).le hF0 h.time_nonpos hs
    (t := t) (by
      rw [ht]
      exact (h.level_inPoint_lt hp hu hn2).le)
  rw [← h1, ht, cutAnnulus, norm_blockCoord hp hx hy hy0 (sub_nonneg.1 hpos.le), blockCoord,
    saddleCoord_saddlePoint (f.mem_target p hp x y hx hy)]
  have h2 : k * (3 / 2 - (3 / 2 - (conj x * y).im / k)) = (conj x * y).im := by
    field_simp
    ring
  rw [h2, ← hz, mul_div_cancel_left₀ _ (by exact_mod_cast hpos.ne')]

/-- **The transport of the solid torus.** -/
theorem page_cutTorus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (a : ℝ) {ζ : ℂ} (hζ : ζ ∈ cutBox δ) (hζ0 : ζ ≠ 0) :
    f.page ι (ι (f.cutTorus ι k p (a, ζ))) =
      f.cutAnnulus ι k p (f.cutCoord k s p (a + ζ.arg, ζ)) := by
  have hρc := hρ.1.continuous
  have hr := half_lt_self f.size_pos
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast h.scale_pos.ne'
  have hs0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast f.size_pos.ne'
  have hu := Circle.norm_coe (Circle.exp (a + ζ.arg))
  obtain ⟨h1, h2, h3⟩ := h.bounds_of_mem_cutBox hζ
  set q := f.inPoint p (Circle.exp (a + ζ.arg)) (k * ζ) with hq
  have hqc := (h.level_inPoint_lt hp hu h1).le
  have hq0 := h.apply_inPoint_ne_zero hF hp hu h1
  have hqs := h.norm_lt_depth p hp _ _ hu h1 h2
  -- the orbit of the solid torus passes the point `q`
  have hx0 : conj (k * ζ : ℂ) * (Circle.exp (a + ζ.arg) : ℂ) / (f.size / 2 : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero ((map_ne_zero _).2 (mul_ne_zero hk0 hζ0)) (Circle.coe_ne_zero _))
      (div_ne_zero hs0 two_ne_zero)
  obtain ⟨t, ht⟩ := exists_apply_eq_outPoint hp ((h.norm_div_lt hu h1).trans hr)
    ((norm_half_size_mul f hu).trans_lt hr) hx0 (by
      rw [← Complex.norm_conj, ← norm_mul, conj_mul_inPoint f hu]
      exact h1.trans_lt h.lt_sq)
  rw [← inPoint, ← hq, conj_mul_inPoint f hu] at ht
  have hdir : conj (k * ζ : ℂ) * (Circle.exp (a + ζ.arg) : ℂ) / (f.size / 2 : ℂ) /
      (‖conj (k * ζ : ℂ) * (Circle.exp (a + ζ.arg) : ℂ) / (f.size / 2 : ℂ)‖ : ℂ) =
        Circle.exp a := by
    have h4 : (0 : ℝ) < k * ‖ζ‖ / (f.size / 2) :=
      div_pos (mul_pos h.scale_pos (norm_pos_iff.2 hζ0)) (half_pos f.size_pos)
    have h5 : conj ζ * (Circle.exp ζ.arg : ℂ) = ‖ζ‖ := by
      refine mul_left_cancel₀ (show (‖ζ‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.2 hζ0) ?_
      rw [mul_left_comm, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I, Complex.conj_mul', sq]
    have h6 : conj (k * ζ : ℂ) * (Circle.exp (a + ζ.arg) : ℂ) / (f.size / 2 : ℂ) =
        (k * ‖ζ‖ / (f.size / 2) : ℝ) * Circle.exp a := by
      rw [map_mul, Complex.conj_ofReal, Circle.exp_add, Circle.coe_mul, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      linear_combination k * Circle.exp a / (f.size / 2 : ℂ) * h5
    rw [h6, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h4.le,
      mul_div_cancel_left₀ _ (by exact_mod_cast h4.ne')]
  rw [hdir] at ht
  obtain ⟨t', y, -, hy, hFy⟩ := h.exists_apply_outPoint hρc hF hι hp
    (Circle.norm_coe (Circle.exp a)) h1
  have hexit : f.cutTorus ι k p (a, ζ) = y := f.isRadialFlow.exitPoint_eq hρc hι hy hFy
  rw [← ht, ← f.isRadialFlow.map_add] at hy
  -- turn the orbit near the zero fibre to the ray of the critical value
  obtain ⟨x₁, y₁, hx₁, hy₁, hy₁', him, hre, hxy⟩ :=
    h.exists_slide_eq_saddlePoint hρc hF hp hu h1 h2 h3
  have h4 : f.page ι (f.slide s (Circle.exp (-(2 * k * ζ.re))) q) = f.page ι q :=
    page_eq_of_turn hρ hF hι hqc (by
      rw [hq, hxy]
      exact (f.level_saddlePoint_lt p hp _ _ (hx₁.trans hr) hy₁').le) hq0 h.time_nonpos
      h.time_nonpos hqs (Circle.norm_coe _) (apply_slide _ _)
  rw [hexit, ← hy, page_apply hρ hF hι hqc hq0 h.time_nonpos hqs (by rw [hy, hι.apply_eq]), ← h4,
    cutCoord, hq, hxy]
  refine page_saddlePoint hρ hF hι h hp (hx₁.trans hr) hy₁'
    (norm_pos_iff.1 (lt_trans (div_pos ((norm_nonneg _).trans_lt hy₁') zero_lt_four) hy₁)) ?_ ?_ ?_
  · rw [hre, Complex.re_ofReal_mul]
    ring
  · rw [Complex.im_ofReal_mul] at him
    have h5 := abs_lt.1 him
    have h6 := abs_lt.1 hζ.2
    have hk := h.scale_pos
    exact abs_le.2 ⟨by nlinarith [h5.1, h6.1], by nlinarith [h5.2, h6.2]⟩
  · rw [← hxy, apply_slide]
    exact norm_turn_lt (f.isRadialFlow.apply_le hρc hqc h.time_nonpos) hqs (Circle.norm_coe _).le

/-- **What is carried to the annulus.**  On the pages near the core only points of the solid torus
are carried to the middle part of the annulus. -/
theorem exists_cutTorus_eq (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) {y : M} (hFy : F (ι y) ≠ 0)
    (hy : y ∉ cuts fun p : C => f.cutTorus ι k p) {r : ℝ} (hr : |r| < δ)
    (hπ : F (ι y) = ‖F (ι y)‖ * (Circle.exp ((F p).arg + 2 * k * r) : ℂ)) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hz' : ‖z‖ ≤ 2) (e : f.page ι (ι y) = f.cutAnnulus ι k p z) :
    ∃ a, ∃ ζ ∈ cutBox δ, |ζ.im| ≤ 3 / 4 ∧ f.cutTorus ι k p (a, ζ) = y := by
  have hρc := hρ.1.continuous
  have hsr := half_lt_self f.size_pos
  have hk := h.scale_pos
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨hu, h1, h2⟩ := h.norm_annulus (show 1 / 2 < ‖z‖ from lt_of_lt_of_le (by norm_num) hz)
      (show ‖z‖ < 3 from
      hz'.trans_lt (by norm_num))
  set q := f.inPoint p (z / ‖z‖) ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I) with hq
  have hqc := (h.level_inPoint_lt hp hu h1).le
  have hq0 := h.apply_inPoint_ne_zero hF hp hu h1
  have hqs := h.norm_lt_depth p hp _ _ hu h1 h2
  -- turn the orbit near the zero fibre to the ray of the value at `y`
  obtain ⟨x₁, y₁, hx₁, hy₁, hy₁', him, hre, hxy⟩ :=
    h.exists_slide_eq_saddlePoint hρc hF hp hu h1 h2 (α := 2 * k * r) (by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hr.le (by positivity))
  have hy0 : y₁ ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [f.size_pos]) hy₁)
  have hre' : (conj x₁ * y₁).re = k * r := by
    rw [hre, Complex.re_ofReal_mul, Complex.I_re]
    ring
  have him' : |(conj x₁ * y₁).im / k| ≤ 3 / 4 := by
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at him
    have h3 := abs_lt.1 him
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk, abs_le]
    constructor <;> nlinarith [h3.1, h3.2]
  have hqc₁ := f.level_saddlePoint_lt p hp x₁ y₁ (hx₁.trans hsr) hy₁'
  have hF1 := apply_saddlePoint_eq_norm_mul hp (hx₁.trans hsr) hy₁'
  rw [hre', ← mul_assoc] at hF1
  have hF0 : F (saddlePoint (f.chart p) x₁ y₁) ≠ 0 := by
    rw [← norm_pos_iff, f.norm_apply_saddlePoint hp (hx₁.trans hsr) hy₁']
    exact mul_pos (Real.exp_pos _)
      (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)))
  have h4 : f.page ι (saddlePoint (f.chart p) x₁ y₁) = f.page ι q :=
    page_eq_of_turn hρ hF hι hqc hqc₁.le hq0 h.time_nonpos h.time_nonpos hqs
      (Circle.norm_coe (Circle.exp (2 * k * r))) (by rw [← hxy, apply_slide])
  obtain ⟨s', hs', hys⟩ := exists_norm_lt_depth hρ hF hι hy
  obtain ⟨t, ht⟩ := exists_apply_eq_of_page_eq hρ hF hι hqc₁.le (hι.apply_eq y).le hF0
    h.time_nonpos hs' (by
      rw [← hxy, apply_slide]
      exact norm_turn_lt (f.isRadialFlow.apply_le hρc hqc h.time_nonpos) hqs (Circle.norm_coe _).le)
    hys (by
      rw [hF1, hπ]
      simp only [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
      ring) hFy (e.trans h4.symm)
  -- the orbit of `y` does not end at the critical point
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    have h5 := f.isRadialFlow.pos_of_apply_eq hρc hqc₁ (t := t) (by rw [ht, hι.apply_eq])
      (by rwa [ht])
    have h6 : Real.exp (-t) * ‖y₁‖ < f.size :=
      (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 h5.le))).trans_lt
          hy₁'
    have h7 := f.apply_saddlePoint p hp 0 y₁ t (by simpa using f.size_pos) hy₁'
      (by simpa using f.size_pos) h6
    have h8 := f.level_saddlePoint_lt p hp (Real.exp t * 0) (Real.exp (-t) * y₁)
      (by simpa using f.size_pos) (by
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)])
    rw [← h7, ht, hι.apply_eq] at h8
    exact h8.false
  set ζ := conj x₁ * y₁ / k with hζ
  have hζk : (k : ℂ) * ζ = conj x₁ * y₁ := by
    rw [hζ]
    field_simp
  have hζre : ζ.re = r := by
    rw [hζ, Complex.div_ofReal_re, hre']
    field_simp
  have hζim : |ζ.im| ≤ 3 / 4 := by rwa [hζ, Complex.div_ofReal_im]
  have hζδ : ζ ∈ cutBox δ := ⟨by rwa [hζre], hζim.trans_lt (by norm_num)⟩
  refine ⟨x₁.arg, ζ, hζδ, hζim, ?_⟩
  obtain ⟨t₂, ht₂⟩ := exists_apply_eq_outPoint hp (hx₁.trans hsr) hy₁' hx0 (by
    rw [← Complex.norm_conj x₁, ← norm_mul, ← hζk]
    exact (h.norm_mul_le hζδ).trans_lt h.lt_sq)
  have hdir : x₁ / ‖x₁‖ = Circle.exp x₁.arg := by
    rw [div_eq_iff (by exact_mod_cast norm_ne_zero_iff.2 hx0), Circle.coe_exp, mul_comm,
      Complex.norm_mul_exp_arg_mul_I]
  rw [hdir, ← hζk] at ht₂
  refine f.isRadialFlow.exitPoint_eq hρc hι (t := t - t₂) ?_ hFy
  rw [← ht₂, ← f.isRadialFlow.map_add, sub_add_cancel, ht]

end FurtherProofs.ContactClass.LefschetzFlow
