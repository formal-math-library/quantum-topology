/-
The circle around a crossing does not link the knot.
-/
import Canon.Lemmas.Analysis.GaussLinking.PathPairing
import Canon.Lemmas.Knot.CrossingTwist.Core
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.SkeinTriple.Pictures
import Canon.Lemmas.Skein.WindowReplacement

/-!
# The circle around a crossing and the knot

A knot that shows the standard crossing in a coordinate ball has linking number zero with the
circle left out by the twist.  The two points of the knot over the centre of the crossing cut it
into two arcs; each arc, closed by the vertical segment between the two points, avoids a disc
bounded by the circle on one side of the plane of the circle, so it does not link the circle.  In
the sum of the two integrals the segment cancels.

## Main results

* `Knot.integral_pairing_add_eq_zero_of_disc`: a closed path of two smooth pieces that avoids a
  disc.
* `Knot.CrossingTwist.linkingIntegral_coreKnot_eq_zero`: the linking with the circle.
-/

open MeasureTheory Set Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot

variable {C : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The inner integral of the Gauss double integral is continuous along a curve that misses the
other one. -/
theorem continuous_integral_gaussIntegrand {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (hC : ContDiff ℝ 1 C) (hne : ∀ t u, γ t ≠ C u) :
    Continuous fun t => ∫ u in (0 : ℝ)..2 * Real.pi, GaussLinking.gaussIntegrand
      (deriv (fun t => coords3 (γ t)) t) (deriv (fun u => coords3 (C u)) u)
      (coords3 (γ t) - coords3 (C u)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (GaussLinking.continuous_gaussIntegrand_of_contDiff (coords3.contDiff.comp hγ)
      (coords3.contDiff.comp hC) fun t u h => hne t u (coords3_injective h)) _ _

/-- The Gauss double integral along a reparametrized piece of a curve. -/
theorem integral_gaussIntegrand_comp {γ G : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (hC : ContDiff ℝ 1 C) (hne : ∀ t u, γ t ≠ C u) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) {a b : ℝ}
    (hG : ∀ t ∈ uIcc a b, G =ᶠ[𝓝 t] fun x => γ (θ x)) :
    (∫ t in a..b, ∫ u in (0 : ℝ)..2 * Real.pi, GaussLinking.gaussIntegrand
      (deriv (fun t => coords3 (G t)) t) (deriv (fun u => coords3 (C u)) u)
      (coords3 (G t) - coords3 (C u))) =
    ∫ t in θ a..θ b, ∫ u in (0 : ℝ)..2 * Real.pi, GaussLinking.gaussIntegrand
      (deriv (fun t => coords3 (γ t)) t) (deriv (fun u => coords3 (C u)) u)
      (coords3 (γ t) - coords3 (C u)) := by
  rw [← intervalIntegral.integral_comp_mul_deriv (f := θ) (f' := deriv θ)
    (fun x _ => (hθ.differentiable one_ne_zero x).hasDerivAt)
    (hθ.continuous_deriv le_rfl).continuousOn (continuous_integral_gaussIntegrand hγ hC hne)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hd : deriv (fun t => coords3 (G t)) t =
      deriv θ t • deriv (fun t => coords3 (γ t)) (θ t) := by
    have e : (fun t => coords3 (G t)) =ᶠ[𝓝 t] fun x => coords3 (γ (θ x)) :=
      (hG t ht).fun_comp _
    rw [e.deriv_eq]
    exact (((coords3.contDiff.comp hγ).differentiable one_ne_zero (θ t)).hasDerivAt.scomp t
      (hθ.differentiable one_ne_zero t).hasDerivAt).deriv
  simp only [hd, (hG t ht).eq_of_nhds, GaussLinking.gaussIntegrand_smul_left,
    intervalIntegral.integral_const_mul, Function.comp_apply]
  ring

/-- **A closed path of two pieces that avoids a disc.**  Let the piece of `γ` from `p` to `q` and
the piece of the curve `v` from `r` to `s` form a closed path, and let the closed curve `C` bound
a disc that meets neither.  Then the two Gauss double integrals with `C` add up to zero. -/
theorem integral_pairing_add_eq_zero_of_disc {γ v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v) (hC : ContDiff ℝ 1 C)
    (hγC : ∀ t u, γ t ≠ C u) (hvC : ∀ t u, v t ≠ C u) {p q r s : ℝ} (hqr : γ q = v r)
    (hsp : v s = γ p) {D : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hD : ContinuousOn D (Metric.closedBall 0 1))
    (hDC : ∀ t : ℝ, D (Complex.exp (t * Complex.I)) = C t)
    (hDγ : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∀ t ∈ uIcc p q, D w ≠ γ t)
    (hDv : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∀ t, D w ≠ v t) :
    (∫ t in p..q, ∫ u in (0 : ℝ)..2 * Real.pi, GaussLinking.gaussIntegrand
      (deriv (fun t => coords3 (γ t)) t) (deriv (fun u => coords3 (C u)) u)
      (coords3 (γ t) - coords3 (C u))) +
    (∫ t in r..s, ∫ u in (0 : ℝ)..2 * Real.pi, GaussLinking.gaussIntegrand
      (deriv (fun t => coords3 (v t)) t) (deriv (fun u => coords3 (C u)) u)
      (coords3 (v t) - coords3 (C u))) = 0 := by
  have hπ := Real.pi_gt_d2
  set θ₁ : ℝ → ℝ := fun t => p + (q - p) * Real.smoothTransition ((t - 1) / 2) with hθ₁
  set θ₂ : ℝ → ℝ := fun t => r + (s - r) * Real.smoothTransition ((t - 4) / 2) with hθ₂
  have hc₁ : ContDiff ℝ ∞ θ₁ := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hc₂ : ContDiff ℝ ∞ θ₂ := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have h₁l : ∀ t, t ≤ 1 → θ₁ t = p := fun t ht => by
    simp [θ₁, Real.smoothTransition.zero_of_nonpos (show (t - 1) / 2 ≤ 0 by linarith)]
  have h₁r : ∀ t, 3 ≤ t → θ₁ t = q := fun t ht => by
    simp [θ₁, Real.smoothTransition.one_of_one_le (show 1 ≤ (t - 1) / 2 by linarith)]
  have h₂l : ∀ t, t ≤ 4 → θ₂ t = r := fun t ht => by
    simp [θ₂, Real.smoothTransition.zero_of_nonpos (show (t - 4) / 2 ≤ 0 by linarith)]
  have h₂r : ∀ t, 6 ≤ t → θ₂ t = s := fun t ht => by
    simp [θ₂, Real.smoothTransition.one_of_one_le (show 1 ≤ (t - 4) / 2 by linarith)]
  -- the closed path, stopped at both junctions
  set G : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => γ (θ₁ t) + v (θ₂ t) - v r with hG
  have hGγ : ∀ t, t ≤ 4 → G t = γ (θ₁ t) := fun t ht => by simp [G, h₂l t ht]
  have hGv : ∀ t, 3 ≤ t → G t = v (θ₂ t) := fun t ht => by simp [G, h₁r t ht, hqr]
  have hG0 : ∀ t, t ≤ 1 → G t = γ p := fun t ht => by rw [hGγ t (by linarith), h₁l t ht]
  have hG1 : ∀ t, 6 ≤ t → G t = γ p := fun t ht => by rw [hGv t (by linarith), h₂r t ht, hsp]
  -- its periodic extension
  set Γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => G (2 * Real.pi * Int.fract (t / (2 * Real.pi))) with hΓ
  have hΓc : ContDiff ℝ ∞ Γ := by
    have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ => G (2 * Real.pi * x.1) - γ p :=
      ((((hγ.comp hc₁).add (hv.comp hc₂)).sub contDiff_const).comp
        (contDiff_const.mul contDiff_fst)).sub contDiff_const
    have h := Skein.WindowReplacement.contDiff_comp_fract hg (a := 1 / (2 * Real.pi))
      (b := 6 / (2 * Real.pi)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
      fun x _ hx => by
        rw [Set.mem_Icc, not_and_or, not_le, not_le, lt_div_iff₀ (by positivity),
          div_lt_iff₀ (by positivity)] at hx
        rcases hx with hx | hx
        · simp [hG0 (2 * Real.pi * x) (by linarith)]
        · simp [hG1 (2 * Real.pi * x) (by linarith)]
    have h' := (h.comp ((contDiff_id.div_const (2 * Real.pi)).prodMk
      (contDiff_const (c := (0 : ℝ))))).add (contDiff_const (c := γ p))
    simpa [Function.comp_def, Γ] using h'
  have hper : Function.Periodic Γ (2 * Real.pi) := fun t => by
    simp only [Γ]
    rw [add_div, div_self (by positivity), Int.fract_add_one]
  have hnhds : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), Γ =ᶠ[𝓝 t] G := by
    intro t ht
    filter_upwards [Ioo_mem_nhds (show (-(1 / 4) : ℝ) < t by linarith [ht.1])
      (show t < 2 * Real.pi + 1 / 4 by linarith [ht.2])] with x hx
    show G _ = G x
    by_cases h0 : 0 ≤ x
    · by_cases h1 : x < 2 * Real.pi
      · rw [Int.fract_eq_self.2 ⟨by positivity, by rw [div_lt_one (by positivity)]; exact h1⟩,
          mul_div_cancel₀ _ (by positivity)]
      · have e : Int.fract (x / (2 * Real.pi)) = x / (2 * Real.pi) - 1 := by
          rw [Int.fract_eq_iff]
          refine ⟨?_, ?_, 1, by simp⟩
          · rw [sub_nonneg, one_le_div (by positivity)]
            linarith
          · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
            linarith [hx.2]
        rw [e, mul_sub, mul_div_cancel₀ _ (by positivity), hG1 x (by linarith),
          hG0 _ (by linarith [hx.2])]
    · have e : Int.fract (x / (2 * Real.pi)) = x / (2 * Real.pi) + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨?_, ?_, -1, by push_cast; ring⟩
        · rw [← neg_le_iff_add_nonneg, le_div_iff₀ (by positivity)]
          linarith [hx.1]
        · rw [add_lt_iff_neg_right]
          exact div_neg_of_neg_of_pos (not_le.1 h0) (by positivity)
      rw [e, mul_add, mul_div_cancel₀ _ (by positivity), hG0 x (by linarith),
        hG1 _ (by linarith [hx.1])]
  -- it avoids the disc
  have hmiss : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, D w ∉ range Γ := by
    rintro w hw ⟨t, ht⟩
    set y := 2 * Real.pi * Int.fract (t / (2 * Real.pi))
    rcases le_total y 4 with hy | hy
    · refine hDγ w hw _ ?_ (ht.symm.trans (hGγ y hy))
      set e := Real.smoothTransition ((y - 1) / 2)
      have he0 : 0 ≤ e := Real.smoothTransition.nonneg _
      have he1 : e ≤ 1 := Real.smoothTransition.le_one _
      rw [mem_uIcc]
      rcases le_total p q with h | h
      · exact Or.inl ⟨by simp only [θ₁]; nlinarith, by simp only [θ₁]; nlinarith⟩
      · exact Or.inr ⟨by simp only [θ₁]; nlinarith, by simp only [θ₁]; nlinarith⟩
    · exact hDv w hw _ (ht.symm.trans (hGv y (by linarith)))
  have hzero := linkingIntegral_eq_zero_of_disc (hΓc.of_le ENat.LEInfty.out) hper hC hD hDC hmiss
  -- split its integral at a point between the two ramps
  have hΓC : ∀ t u, Γ t ≠ C u := fun t u h => hmiss _ (by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I])
    ⟨t, h.trans (hDC u).symm⟩
  have hint := continuous_integral_gaussIntegrand (hΓc.of_le ENat.LEInfty.out) hC hΓC
  unfold linkingIntegral GaussLinking.gaussLinking at hzero
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 7 / 2)
    (hint.intervalIntegrable _ _) (hint.intervalIntegrable _ _),
    integral_gaussIntegrand_comp (G := Γ) (a := 0) (b := 7 / 2) (hγ.of_le ENat.LEInfty.out) hC
      hγC (hc₁.of_le ENat.LEInfty.out) fun t ht => ?_,
    integral_gaussIntegrand_comp (G := Γ) (a := 7 / 2) (b := 2 * Real.pi)
      (hv.of_le ENat.LEInfty.out) hC hvC (hc₂.of_le ENat.LEInfty.out) fun t ht => ?_,
    h₁l 0 zero_le_one, h₁r (7 / 2) (by norm_num), h₂l (7 / 2) (by norm_num),
    h₂r _ (by linarith : (6 : ℝ) ≤ 2 * Real.pi)] at hzero
  · exact hzero
  · rw [uIcc_of_le (by linarith)] at ht
    refine (hnhds t ⟨by linarith [ht.1], ht.2⟩).trans ?_
    filter_upwards [Ioi_mem_nhds (show 3 < t by linarith [ht.1])] with x hx
    exact hGv x hx.le
  · rw [uIcc_of_le (by norm_num)] at ht
    refine (hnhds t ⟨ht.1, by linarith [ht.2]⟩).trans ?_
    filter_upwards [Iio_mem_nhds (show t < 4 by linarith [ht.2])] with x hx
    exact hGγ x hx.le

namespace CrossingTwist

/-- A point of the standard crossing is a point of one of the strands. -/
theorem exists_arc_of_mem_inter {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ crossingArcs ∩ Skein.standardBall) :
    ∃ t ∈ Icc (-3 : ℝ) 3, x = overArc t ∨ x = underArc t := by
  obtain ⟨⟨h1, h2⟩ | ⟨h0, h2⟩, hB⟩ := hx
  · refine ⟨x 0, abs_le.1 (hB 0), Or.inl ?_⟩
    ext k
    fin_cases k <;> simp [overArc, h1, h2]
  · refine ⟨x 1, abs_le.1 (hB 1), Or.inr ?_⟩
    ext k
    fin_cases k <;> simp [underArc, h0, h2]

/-- The height of the hill over the centre. -/
theorem hill_zero : Skein.hill 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The upper strand misses the lower centre. -/
theorem overArc_ne_underArc_zero (t : ℝ) : overArc t ≠ underArc 0 := fun h => by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [overArc, underArc] at h0 h2
  subst h0
  rw [hill_zero] at h2
  linarith

/-- The lower strand misses the upper centre. -/
theorem underArc_ne_overArc_zero (t : ℝ) : underArc t ≠ overArc 0 := fun h => by
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [overArc, underArc] at h1 h2
  subst h1
  rw [hill_zero] at h2
  linarith

/-- The two centres are at distance one from the axis. -/
theorem normSq_planeCoord_centre {x : EuclideanSpace ℝ (Fin 3)}
    (h : x = overArc 0 ∨ x = underArc 0) : Complex.normSq (planeCoord x) = 1 := by
  rcases h with rfl | rfl <;>
    simp [(coords_overArc 0).2, (coords_underArc 0).2, Complex.normSq_apply, strand, hill_zero]

/-- The disc bounded by the circle, pushed to the side of the sign `e`, in standard
coordinates. -/
def capPoint (e : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint (e * (1 - ‖z‖ ^ 2)) (((9 / 4 : ℝ) : ℂ) * z)

/-- The segment between the two centres, run through back and forth. -/
def centreSegment (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint 0 ((Real.sin t : ℂ) * Complex.I)

/-- The centre segment is smooth. -/
theorem contDiff_centreSegment : ContDiff ℝ ∞ centreSegment :=
  contDiff_axisPoint.comp (contDiff_const.prodMk
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const))

/-- The cap is continuous. -/
theorem continuous_capPoint (e : ℝ) : Continuous (capPoint e) :=
  contDiff_axisPoint.continuous.comp (Continuous.prodMk
    (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))
    (continuous_const.mul continuous_id))

/-- The centre segment lies in the standard ball. -/
theorem centreSegment_mem_standardBall (t : ℝ) : centreSegment t ∈ Skein.standardBall := fun k => by
  have h := abs_le.1 (Real.abs_sin_le_one t)
  rw [abs_le]
  fin_cases k <;> constructor <;> simp [centreSegment, axisPoint, -Complex.ofReal_sin] <;>
    linarith

/-- At `π/2` the centre segment is the middle of the upper arc. -/
theorem centreSegment_pi_div_two : centreSegment (Real.pi / 2) = overArc 0 := by
  rw [← axisPoint_coords (overArc 0), (coords_overArc 0).1, (coords_overArc 0).2]
  simp [centreSegment, strand, hill_zero]

/-- At `-π/2` the centre segment is the middle of the lower arc. -/
theorem centreSegment_neg_pi_div_two : centreSegment (-(Real.pi / 2)) = underArc 0 := by
  rw [← axisPoint_coords (underArc 0), (coords_underArc 0).1, (coords_underArc 0).2]
  simp [centreSegment, strand, hill_zero]

/-- The caps over the closed unit disc lie in the standard ball. -/
theorem capPoint_mem_standardBall {e : ℝ} (he : |e| = 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : capPoint e z ∈ Skein.standardBall := fun k => by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have h3 := norm_nonneg z
  have h4 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ h3 hz
  rw [abs_le]
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl <;>
    fin_cases k <;> constructor <;> simp [capPoint, axisPoint] <;> nlinarith

/-- The boundary of the pushed disc is the circle. -/
theorem capPoint_exp (e t : ℝ) : capPoint e (Complex.exp (t * Complex.I)) = tubeMap (t, 0) := by
  simp only [capPoint, tubeMap, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The points of the pushed disc in the plane of the circle lie on the circle. -/
theorem normSq_planeCoord_capPoint {e : ℝ} (he : |e| = 1) {z : ℂ}
    (h0 : axisCoord (capPoint e z) = 0) :
    Complex.normSq (planeCoord (capPoint e z)) = 81 / 16 := by
  rw [capPoint, axisCoord_axisPoint] at h0
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hz : ‖z‖ ^ 2 = 1 := by linarith [(mul_eq_zero.1 h0).resolve_left he0]
  rw [capPoint, planeCoord_axisPoint, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    hz]
  norm_num

/-- The pushed disc misses the segment. -/
theorem capPoint_ne_centreSegment {e : ℝ} (he : |e| = 1) (z : ℂ) (t : ℝ) :
    capPoint e z ≠ centreSegment t := fun h => by
  have hn := normSq_planeCoord_capPoint he (z := z) (by rw [h]; simp [centreSegment])
  rw [h, centreSegment, planeCoord_axisPoint, map_mul, Complex.normSq_ofReal,
    Complex.normSq_I] at hn
  nlinarith [Real.sin_sq_le_one t]

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b c d : ℝ}

/-- The parameters at which a knot that shows the crossing is in the ball. -/
theorem exists_param_of_apply_eq (hinj : InjOn φ Skein.standardBall)
    (hover : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (a + c * t) = φ (overArc t))
    (hunder : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (b + d * t) = φ (underArc t))
    (hball : K.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
    {x : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Skein.standardBall) (hxy : K 0 x = φ y) :
    ∃ t ∈ Icc (-3 : ℝ) 3,
      (y = overArc t ∧ ∃ k : ℤ, x = a + c * t + k * (2 * Real.pi)) ∨
        y = underArc t ∧ ∃ k : ℤ, x = b + d * t + k * (2 * Real.pi) := by
  have hm : φ y ∈ K.carrier ∩ φ '' Skein.standardBall :=
    ⟨Set.mem_iUnion.2 ⟨0, x, hxy⟩, mem_image_of_mem _ hy⟩
  rw [hball] at hm
  obtain ⟨y', hy', he⟩ := hm
  obtain rfl := hinj hy'.2 hy he
  obtain ⟨t, ht, rfl | rfl⟩ := exists_arc_of_mem_inter hy'
  · obtain ⟨-, k, hk⟩ := K.injective (hxy.trans (hover t ht).symm)
    exact ⟨t, ht, Or.inl ⟨rfl, k, by linarith⟩⟩
  · obtain ⟨-, k, hk⟩ := K.injective (hxy.trans (hunder t ht).symm)
    exact ⟨t, ht, Or.inr ⟨rfl, k, by linarith⟩⟩

/-- A point of the knot in the pushed disc lies on a strand on the side of the disc. -/
theorem exists_param_of_apply_eq_capPoint (hinj : InjOn φ Skein.standardBall)
    (hover : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (a + c * t) = φ (overArc t))
    (hunder : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (b + d * t) = φ (underArc t))
    (hball : K.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
    {e : ℝ} (he : |e| = 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) {x : ℝ}
    (hx : K 0 x = φ (capPoint e z)) :
    ∃ t ∈ Icc (-3 : ℝ) 3, (0 < e * t ∧ ∃ k : ℤ, x = a + c * t + k * (2 * Real.pi)) ∨
      (e * t < 0 ∧ ∃ k : ℤ, x = b + d * t + k * (2 * Real.pi)) := by
  obtain ⟨t, ht, h⟩ := exists_param_of_apply_eq hinj hover hunder hball
    (capPoint_mem_standardBall he hz) hx
  have hz' : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (by simpa using hz)
  have he2 : e * e = 1 := by rw [← sq, ← sq_abs, he, one_pow]
  have hne : e ≠ 0 := fun h => by simp [h] at he
  have hs : axisCoord (capPoint e z) = e * (1 - ‖z‖ ^ 2) := axisCoord_axisPoint _ _
  refine ⟨t, ht, ?_⟩
  rcases h with ⟨hy, hk⟩ | ⟨hy, hk⟩
  · rw [hy, (coords_overArc t).1] at hs
    refine Or.inl ⟨lt_of_le_of_ne ?_ fun h => ?_, hk⟩
    · rw [hs, ← mul_assoc, he2, one_mul]
      linarith
    · obtain rfl : t = 0 := (mul_eq_zero.1 h.symm).resolve_left hne
      have hn := normSq_planeCoord_capPoint he (z := z) (by rw [hy, (coords_overArc 0).1])
      rw [normSq_planeCoord_centre (Or.inl hy)] at hn
      norm_num at hn
  · rw [hy, (coords_underArc t).1] at hs
    refine Or.inr ⟨lt_of_le_of_ne ?_ fun h => ?_, hk⟩
    · rw [show t = -(e * (1 - ‖z‖ ^ 2)) by linarith, mul_neg, ← mul_assoc, he2, one_mul]
      linarith
    · obtain rfl : t = 0 := (mul_eq_zero.1 h).resolve_left hne
      have hn := normSq_planeCoord_capPoint he (z := z)
        (by rw [hy, (coords_underArc 0).1, neg_zero])
      rw [normSq_planeCoord_centre (Or.inr hy)] at hn
      norm_num at hn

/-- On the upper strand there is no lower centre. -/
theorem not_mem_overArc_param (hinj : InjOn φ Skein.standardBall) (hc : 0 < c)
    (hover : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (a + c * t) = φ (overArc t))
    (hb : K 0 b = φ (underArc 0)) {t : ℝ} (k : ℤ) (ht : t ∈ Icc (-3 : ℝ) 3) :
    b - a - k * (2 * Real.pi) ∉ uIcc (c * t) 0 := fun h => by
  set u := (b - a - k * (2 * Real.pi)) / c
  have hu : u ∈ Icc (-3 : ℝ) 3 := by
    have hcu : c * u = b - a - k * (2 * Real.pi) := mul_div_cancel₀ _ hc.ne'
    rw [← hcu] at h
    rcases mem_uIcc.1 h with h | h <;> constructor <;> nlinarith [ht.1, ht.2]
  have h' := hover u hu
  rw [show a + c * u = b - k * (2 * Real.pi) by
    rw [mul_div_cancel₀ _ hc.ne']; ring, (K.periodic 0).sub_int_mul_eq k, hb] at h'
  exact overArc_ne_underArc_zero u (hinj (overArc_mem_standardBall hu)
    (underArc_mem_standardBall (by norm_num)) h'.symm)

/-- On the lower strand there is no upper centre. -/
theorem not_mem_underArc_param (hinj : InjOn φ Skein.standardBall) (hd : 0 < d)
    (hunder : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (b + d * t) = φ (underArc t))
    (ha : K 0 a = φ (overArc 0)) {t : ℝ} (k : ℤ) (ht : t ∈ Icc (-3 : ℝ) 3) :
    a - b - k * (2 * Real.pi) ∉ uIcc (d * t) 0 := fun h => by
  set u := (a - b - k * (2 * Real.pi)) / d
  have hu : u ∈ Icc (-3 : ℝ) 3 := by
    have hdu : d * u = a - b - k * (2 * Real.pi) := mul_div_cancel₀ _ hd.ne'
    rw [← hdu] at h
    rcases mem_uIcc.1 h with h | h <;> constructor <;> nlinarith [ht.1, ht.2]
  have h' := hunder u hu
  rw [show b + d * u = a - k * (2 * Real.pi) by
    rw [mul_div_cancel₀ _ hd.ne']; ring, (K.periodic 0).sub_int_mul_eq k, ha] at h'
  exact underArc_ne_overArc_zero u (hinj (underArc_mem_standardBall hu)
    (overArc_mem_standardBall (by norm_num)) h'.symm)

/-- The arc from the upper centre to the lower one misses the disc pushed to the negative side,
the other arc the disc pushed to the positive side. -/
theorem apply_ne_capPoint (hinj : InjOn φ Skein.standardBall) (hc : 0 < c) (hd : 0 < d)
    (hover : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (a + c * t) = φ (overArc t))
    (hunder : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (b + d * t) = φ (underArc t))
    (hball : K.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
    (hab : a < b) (hba : b < a + 2 * Real.pi) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (∀ x ∈ uIcc a b, φ (capPoint (-1) z) ≠ K 0 x) ∧
      ∀ x ∈ uIcc b (a + 2 * Real.pi), φ (capPoint 1 z) ≠ K 0 x := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hO : K 0 a = φ (overArc 0) := by simpa using hover 0 (by norm_num)
  have hU : K 0 b = φ (underArc 0) := by simpa using hunder 0 (by norm_num)
  have hk1 : ∀ {k : ℤ}, 0 < (k : ℝ) * (2 * Real.pi) → 1 ≤ (k : ℝ) := fun {k} h => by
    have h1 : (0 : ℝ) < k := pos_of_mul_pos_left h hT.le
    have h2 : 0 < k := by exact_mod_cast h1
    exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : ∀ {k : ℤ}, (k : ℝ) * (2 * Real.pi) < 2 * Real.pi → (k : ℝ) ≤ 0 := fun {k} h => by
    have h1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) hT.le
    have h2 : k < 1 := by exact_mod_cast h1
    exact_mod_cast (by omega : k ≤ 0)
  rw [uIcc_of_le hab.le, uIcc_of_le hba.le]
  refine ⟨fun x hx hxz => ?_, fun x hx hxz => ?_⟩
  · obtain ⟨t, ht, ⟨he, k, hk⟩ | ⟨he, k, hk⟩⟩ := exists_param_of_apply_eq_capPoint hinj hover
      hunder hball (e := -1) (by simp) hz hxz.symm
    · have hct : c * t < 0 := mul_neg_of_pos_of_neg hc (by linarith)
      have hk' := hk1 (k := k) (by linarith [hx.1])
      exact not_mem_overArc_param hinj hc hover hU k ht
        (mem_uIcc.2 (Or.inl ⟨by linarith [hx.2], by nlinarith⟩))
    · have hdt : 0 < d * t := mul_pos hd (by linarith)
      have hk' := hk1 (k := -k) (by push_cast; linarith [hx.2])
      push_cast at hk'
      exact not_mem_underArc_param hinj hd hunder hO k ht
        (mem_uIcc.2 (Or.inr ⟨by nlinarith, by linarith [hx.1]⟩))
  · obtain ⟨t, ht, ⟨he, k, hk⟩ | ⟨he, k, hk⟩⟩ := exists_param_of_apply_eq_capPoint hinj hover
      hunder hball (e := 1) (by simp) hz hxz.symm
    · have hct : 0 < c * t := mul_pos hc (by linarith)
      have hk' := hk0 (k := k) (by linarith [hx.2])
      exact not_mem_overArc_param hinj hc hover hU k ht
        (mem_uIcc.2 (Or.inr ⟨by nlinarith, by linarith [hx.1]⟩))
    · have hdt : d * t < 0 := mul_neg_of_pos_of_neg hd (by linarith)
      have hk' := hk1 (k := k) (by linarith [hx.1])
      exact not_mem_underArc_param hinj hd hunder hO (k - 1) ht
        (mem_uIcc.2 (Or.inl ⟨by push_cast; linarith [hx.2], by push_cast; nlinarith⟩))

variable (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)

/-- **The circle around a crossing does not link the knot.** -/
theorem linkingIntegral_coreKnot_eq_zero (hc : 0 < c) (hd : 0 < d)
    (hover : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (a + c * t) = φ (overArc t))
    (hunder : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (b + d * t) = φ (underArc t))
    (hball : K.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall)) :
    linkingIntegral (K 0) (coreKnot hφ hinj hdet 0) = 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hper := K.periodic 0
  have h30 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hO : K 0 a = φ (overArc 0) := by simpa using hover 0 h30
  -- the parameter of the lower centre after `a`
  obtain ⟨b', k, ⟨hab, hba⟩, hbb⟩ :
      ∃ (b' : ℝ) (k : ℤ), b' ∈ Ico a (a + 2 * Real.pi) ∧ b' = b + k * (2 * Real.pi) :=
    ⟨toIcoMod hT a b, -toIcoDiv hT a b, toIcoMod_mem_Ico hT a b, by
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring⟩
  have hunder' : ∀ t ∈ Icc (-3 : ℝ) 3, K 0 (b' + d * t) = φ (underArc t) := fun t ht => by
    rw [hbb, show b + k * (2 * Real.pi) + d * t = b + d * t + k * (2 * Real.pi) by ring,
      hper.int_mul k (b + d * t), hunder t ht]
  have hU : K 0 b' = φ (underArc 0) := by simpa using hunder' 0 h30
  replace hab : a < b' := lt_of_le_of_ne hab fun h => by
    rw [← h, hO] at hU
    exact overArc_ne_underArc_zero 0 (hinj (overArc_mem_standardBall h30)
      (underArc_mem_standardBall h30) hU)
  have hC : ContDiff ℝ 1 (coreKnot hφ hinj hdet 0) :=
    ((coreKnot hφ hinj hdet).contDiff 0).of_le ENat.LEInfty.out
  have hDC : ∀ e t : ℝ, φ (capPoint e (Complex.exp (t * Complex.I))) =
      coreKnot hφ hinj hdet 0 t := fun e t => by rw [capPoint_exp, coreKnot_apply]
  have hexp : ∀ u : ℝ, Complex.exp (u * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := fun u => by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have hDv : ∀ e, |e| = (1 : ℝ) → ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ t,
      φ (capPoint e z) ≠ φ (centreSegment t) := fun e he z hz t h =>
    capPoint_ne_centreSegment he z t (hinj (capPoint_mem_standardBall he hz)
      (centreSegment_mem_standardBall t) h)
  have hKC : ∀ x u, K 0 x ≠ coreKnot hφ hinj hdet 0 u := by
    intro x u h
    have hm := tubeMap_zero_mem u
    obtain ⟨t, -, ⟨hy, -⟩ | ⟨hy, -⟩⟩ := exists_param_of_apply_eq hinj hover hunder' hball
      (supportSet_subset_standardBall (coreSet_subset_supportSet hm)) h <;>
    · have h0 := hm.1
      have hn := hm.2
      rw [hy] at h0 hn
      simp only [(coords_overArc t).1, (coords_underArc t).1, neg_eq_zero] at h0
      subst h0
      rw [normSq_planeCoord_centre (by simp)] at hn
      norm_num at hn
  have hvC : ∀ t u, φ (centreSegment t) ≠ coreKnot hφ hinj hdet 0 u := fun t u h =>
    hDv 1 abs_one _ (hexp u) t ((hDC 1 u).trans h.symm)
  have hKc : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  have hv : ContDiff ℝ ∞ fun t => φ (centreSegment t) := hφ.comp contDiff_centreSegment
  have hDc : ∀ e, ContinuousOn (fun z => φ (capPoint e z)) (Metric.closedBall 0 1) := fun e =>
    (hφ.continuous.comp (continuous_capPoint e)).continuousOn
  have hside := fun z (hz : z ∈ Metric.closedBall (0 : ℂ) 1) =>
    apply_ne_capPoint hinj hc hd hover hunder' hball hab hba hz
  have h1 := integral_pairing_add_eq_zero_of_disc hKc hv hC hKC hvC
    (p := a) (q := b') (r := -(Real.pi / 2)) (s := Real.pi / 2)
    (by rw [hU, centreSegment_neg_pi_div_two]) (by rw [hO, centreSegment_pi_div_two]) (hDc (-1))
    (hDC (-1)) (fun z hz => (hside z hz).1) (hDv (-1) (by simp))
  have h2 := integral_pairing_add_eq_zero_of_disc hKc hv hC hKC hvC
    (p := b') (q := a + 2 * Real.pi) (r := Real.pi / 2) (s := -(Real.pi / 2))
    (by rw [hper a, hO, centreSegment_pi_div_two]) (by rw [hU, centreSegment_neg_pi_div_two])
    (hDc 1) (hDC 1) (fun z hz => (hside z hz).2) (hDv 1 abs_one)
  rw [intervalIntegral.integral_symm (-(Real.pi / 2)) (Real.pi / 2)] at h2
  have hint := continuous_integral_gaussIntegrand (hKc.of_le ENat.LEInfty.out) hC hKC
  have hp2 : Function.Periodic (fun t => ∫ u in (0 : ℝ)..2 * Real.pi, GaussLinking.gaussIntegrand
      (deriv (fun t => coords3 (K 0 t)) t) (deriv (fun u => coords3 (coreKnot hφ hinj hdet 0 u)) u)
      (coords3 (K 0 t) - coords3 (coreKnot hφ hinj hdet 0 u))) (2 * Real.pi) := fun t => by
    simp only
    rw [hper t, ← deriv_comp_add_const (f := fun t => coords3 (K 0 t)) (2 * Real.pi) t]
    simp only [hper _]
  have hshift := hp2.intervalIntegral_add_eq 0 a
  rw [zero_add] at hshift
  unfold linkingIntegral GaussLinking.gaussLinking
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals (b := b')
    (hint.intervalIntegrable _ _) (hint.intervalIntegrable _ _)]
  linarith

end CrossingTwist

end Knot
