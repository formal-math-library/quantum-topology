/-
An annulus between two round circles whose height dips, with explicit critical points.
-/
import Canon.Knot.Concordance
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Knot.Concordance.MorseHeight
import Canon.Lemmas.Knot.Concordance.Perturbation
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Dipped annuli

The annulus `(t, u) ↦ (r(u) (cos t, sin t, 0), u + a b(u) (α + β cos t))`, where the radius `r`
climbs from `1` to `2` and `b` is a bump in the middle, is a concordance between two round
circles.  For a suitable depth `a` all critical points of its height are non-degenerate.  For
`(α, β) = (0, 1)` it has a maximum and a minimum; for `(α, β) = (-1/2, -1/2)` it has a saddle and
no maximum.

## Main results

* `Knot.DippedAnnulus.isConcordance`
* `Knot.DippedAnnulus.exists_depth`
* `Knot.DippedAnnulus.nondegenerate`, `exists_isMaxAt`, `exists_isMinAt`, `exists_isSaddleAt`,
  `not_isMaxAt`.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace Knot.DippedAnnulus

/-- The radius of the circle at the parameter `u`, from `1` to `2`. -/
def radius (u : ℝ) : ℝ := 1 + Real.smoothTransition (2 * u - 1 / 2)

/-- A bump with values in `[0, 1]`, supported between `3/8` and `5/8`, equal to `1` at `1/2`. -/
def bump (u : ℝ) : ℝ := Real.smoothTransition (8 * u - 3) * Real.smoothTransition (5 - 8 * u)

/-- The height of the dipped annulus. -/
def height (a α β : ℝ) (q : ℝ × ℝ) : ℝ := q.2 + a * bump q.2 * (α + β * Real.cos q.1)

/-- The dipped annulus. -/
def annulus (a α β : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (radius q.2 • unknotCurve q.1, height a α β q)

/-- The round circle of radius `2`. -/
def wideUnknot : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ t => (2 : ℝ) • unknotCurve t)
    (fun _ => contDiff_unknotCurve.const_smul (2 : ℝ))
    (fun _ t => congrArg ((2 : ℝ) • ·) (periodic_unknotCurve t))
    (fun _ t => by
      have h : HasDerivAt (fun t => (2 : ℝ) • unknotCurve t)
          ((2 : ℝ) • deriv unknotCurve t) t :=
        (contDiff_unknotCurve.differentiable (by simp) t).hasDerivAt.const_smul (2 : ℝ)
      rw [h.deriv]
      exact smul_ne_zero two_ne_zero (deriv_unknotCurve_ne_zero t))
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      unknotCurve_injective (smul_right_injective _ (two_ne_zero' ℝ) h)⟩)

theorem contDiff_radius : ContDiff ℝ ∞ radius :=
  contDiff_const.add (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem bump_mem (u : ℝ) : bump u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem bump_eq_zero {u : ℝ} (hu : u ≤ 3 / 8 ∨ 5 / 8 ≤ u) : bump u = 0 := by
  rcases hu with hu | hu
  · simp [bump, Real.smoothTransition.zero_of_nonpos (show 8 * u - 3 ≤ 0 by linarith)]
  · simp [bump, Real.smoothTransition.zero_of_nonpos (show 5 - 8 * u ≤ 0 by linarith)]

theorem bump_half : bump (1 / 2) = 1 := by
  norm_num [bump, Real.smoothTransition.one]

theorem deriv_bump_eq_zero {u : ℝ} (hu : bump u = 0) : deriv bump u = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => ?_)
  rw [hu]
  exact (bump_mem v).1

theorem radius_pos (u : ℝ) : 0 < radius u := by
  have := Real.smoothTransition.nonneg (2 * u - 1 / 2)
  unfold radius
  linarith

theorem monotone_radius : Monotone radius := fun u v huv => by
  have := Real.smoothTransition.monotone (show 2 * u - 1 / 2 ≤ 2 * v - 1 / 2 by linarith)
  unfold radius
  linarith

theorem deriv_radius_pos {u : ℝ} (hu : u ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : 0 < deriv radius u := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * u - 1 / 2) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const (1 / 2)
  have h2 : DifferentiableAt ℝ Real.smoothTransition (2 * u - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _
  have h3 : HasDerivAt radius (deriv Real.smoothTransition (2 * u - 1 / 2) * 2) u := by
    exact (h2.hasDerivAt.comp (h₂ := Real.smoothTransition) u h1).const_add (1 : ℝ)
  rw [h3.deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos (by linarith [hu.1]) (by linarith [hu.2]))
    two_pos

theorem eq_of_radius_eq {u v : ℝ} (hu : u ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (h : radius u = radius v) :
    u = v := by
  by_contra hne
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, x < y ∧ radius x = radius y ∧ (x = u ∨ y = u) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨u, v, hlt, h, Or.inl rfl⟩
    · exact ⟨v, u, hgt, h.symm, Or.inr rfl⟩
  have hconst : ∀ w ∈ Icc x y, radius w = radius x := fun w hw =>
    le_antisymm ((monotone_radius hw.2).trans hx.ge) (monotone_radius hw.1)
  obtain ⟨w, hw, hwI⟩ : ∃ w ∈ Ioo x y, w ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    rcases hy with rfl | rfl
    · have hb : x < min y (3 / 4) := lt_min hxy hu.2
      exact ⟨(x + min y (3 / 4)) / 2, ⟨by linarith, by linarith [min_le_left y (3 / 4)]⟩,
        by linarith [hu.1], by linarith [min_le_right y (3 / 4)]⟩
    · have hb : max x (1 / 4) < y := max_lt hxy hu.1
      exact ⟨(max x (1 / 4) + y) / 2, ⟨by linarith [le_max_left x (1 / 4)], by linarith⟩,
        by linarith [le_max_right x (1 / 4)], by linarith [hu.2]⟩
  have hev : radius =ᶠ[𝓝 w] fun _ => radius x := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
    exact hconst z (Ioo_subset_Icc_self hz)
  have := deriv_radius_pos hwI
  rw [hev.deriv_eq, deriv_const] at this
  exact lt_irrefl _ this

theorem eq_of_smul_unknotCurve_eq {r r' s t : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r • unknotCurve s = r' • unknotCurve t) :
    r = r' ∧ unknotCurve s = unknotCurve t := by
  have h0 : r * Real.cos s = r' * Real.cos t := by
    simpa [unknotCurve] using congrArg (fun v => v 0) h
  have h1 : r * Real.sin s = r' * Real.sin t := by
    simpa [unknotCurve] using congrArg (fun v => v 1) h
  have hsq : r ^ 2 = r' ^ 2 := by
    calc r ^ 2 = (r * Real.cos s) ^ 2 + (r * Real.sin s) ^ 2 := by
          linear_combination (-(r ^ 2)) * Real.sin_sq_add_cos_sq s
      _ = r' ^ 2 := by
          rw [h0, h1]
          linear_combination (r' ^ 2) * Real.sin_sq_add_cos_sq t
  have hr2 : r = r' := (sq_eq_sq₀ hr.le hr'.le).1 hsq
  exact ⟨hr2, smul_right_injective _ hr'.ne' (by rw [hr2] at h; exact h)⟩

theorem contDiff_height (a α β : ℝ) : ContDiff ℝ ∞ (height a α β) :=
  contDiff_snd.add ((contDiff_const.mul (contDiff_bump.comp contDiff_snd)).mul
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst))))

/-- The two partial derivatives of the height. -/
def partials (a α β : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-(a * bump q.2 * (β * Real.sin q.1)), 1 + a * deriv bump q.2 * (α + β * Real.cos q.1))

theorem hasFDerivAt_height (a α β : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (height a α β) ((partials a α β q).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (partials a α β q).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hb : HasFDerivAt (fun p : ℝ × ℝ => a * bump p.2)
      ((a * deriv bump q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((contDiff_bump.differentiable (by simp) q.2).hasDerivAt.const_mul a)).comp_hasFDerivAt q
      hasFDerivAt_snd
  have hc : HasFDerivAt (fun p : ℝ × ℝ => α + β * Real.cos p.1)
      ((β * -Real.sin q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (((Real.hasDerivAt_cos q.1).const_mul β).const_add α).comp_hasFDerivAt q hasFDerivAt_fst
  refine (hasFDerivAt_snd.add (hb.mul hc)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [partials]
  ring

theorem fderiv_height_eq_zero_iff (a α β : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (height a α β) q = 0 ↔
      a * bump q.2 * (β * Real.sin q.1) = 0 ∧
        a * deriv bump q.2 * (α + β * Real.cos q.1) = -1 := by
  rw [(hasFDerivAt_height a α β q).fderiv]
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h ((1 : ℝ), (0 : ℝ))
    have h2 := DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))
    simp [partials] at h1 h2
    exact ⟨by simpa using h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ContinuousLinearMap.ext fun v => ?_
    simp [partials, h1, h2]

/-- The second derivative of the height. -/
theorem fderiv_fderiv_height (a α β : ℝ) (q v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (height a α β)) q v w =
      -(a * bump q.2 * (β * Real.cos q.1)) * (v.1 * w.1)
        - a * deriv bump q.2 * (β * Real.sin q.1) * (v.1 * w.2 + v.2 * w.1)
        + a * deriv (deriv bump) q.2 * (α + β * Real.cos q.1) * (v.2 * w.2) := by
  have hb := contDiff_bump.differentiable (by simp) q.2
  have hb' : DifferentiableAt ℝ (deriv bump) q.2 :=
    ((contDiff_infty_iff_deriv.1 contDiff_bump).2.differentiable (by simp)) q.2
  have hA : HasFDerivAt (fun p : ℝ × ℝ => -(a * bump p.2 * (β * Real.sin p.1)))
      (-((a * bump q.2) • ((β * Real.cos q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (β * Real.sin q.1) • ((a * deriv bump q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    ((((hb.hasDerivAt.const_mul a)).comp_hasFDerivAt q hasFDerivAt_snd).mul
      (((Real.hasDerivAt_sin q.1).const_mul β).comp_hasFDerivAt q hasFDerivAt_fst)).neg
  have hB : HasFDerivAt (fun p : ℝ × ℝ => 1 + a * deriv bump p.2 * (α + β * Real.cos p.1))
      ((a * deriv bump q.2) • ((β * -Real.sin q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (α + β * Real.cos q.1) •
          ((a * deriv (deriv bump) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((((hb'.hasDerivAt.const_mul a)).comp_hasFDerivAt q hasFDerivAt_snd).mul
      ((((Real.hasDerivAt_cos q.1).const_mul β).const_add α).comp_hasFDerivAt q
        hasFDerivAt_fst)).const_add 1
  have hD : fderiv ℝ (height a α β) = fun p => (partials a α β p).1 •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (partials a α β p).2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun p => (hasFDerivAt_height a α β p).fderiv
  have hP : HasFDerivAt (fun p => (partials a α β p).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (partials a α β p).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) _ q :=
    (hA.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hB.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [hD, hP.fderiv]
  simp
  ring

/-- Every dipped annulus of moderate depth is a concordance between the two circles. -/
theorem isConcordance {a α β : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 4)) (hαβ : |α| + |β| ≤ 1) :
    IsConcordance unknot wideUnknot (annulus a α β) := by
  have hmove : ∀ t u, |a * bump u * (α + β * Real.cos t)| ≤ 1 / 4 := by
    intro t u
    obtain ⟨b0, b1⟩ := bump_mem u
    have h1 : |α + β * Real.cos t| ≤ 1 := by
      refine (abs_add_le _ _).trans (le_trans ?_ hαβ)
      rw [abs_mul]
      have := mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one t)
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg b0]
    calc a * bump u * |α + β * Real.cos t| ≤ 1 / 4 * 1 * 1 :=
          mul_le_mul (mul_le_mul ha.2 b1 b0 (by norm_num)) h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => radius q.2 := contDiff_radius.comp contDiff_snd
  refine isConcordance_iff_fderiv.2 ⟨(hr.smul (contDiff_unknotCurve.comp contDiff_fst)).prodMk
    (contDiff_height a α β), fun t u => ?_, ⟨1 / 4, by norm_num, fun t u hu => ?_⟩,
    ⟨1 / 4, by norm_num, fun t u hu => ?_⟩, fun t u h0 h1 => ?_, fun s t u v h => ?_,
    fun p => ?_⟩
  · simp [annulus, height, periodic_unknotCurve t, Real.cos_periodic t]
  · simp [annulus, height, bump_eq_zero (Or.inl (show u ≤ 3 / 8 by linarith)), radius,
      Real.smoothTransition.zero_of_nonpos (show 2 * u - 2⁻¹ ≤ 0 by linarith)]
    rfl
  · simp [annulus, height, bump_eq_zero (Or.inr (show 5 / 8 ≤ u by linarith)), radius,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * u - 2⁻¹ by linarith), one_add_one_eq_two]
    rfl
  · show 0 < height a α β (t, u) ∧ height a α β (t, u) < 1
    by_cases hb : bump u = 0
    · simp [height, hb, h0, h1]
    · have hu : ¬(u ≤ 3 / 8 ∨ 5 / 8 ≤ u) := fun h => hb (bump_eq_zero h)
      push Not at hu
      obtain ⟨m1, m2⟩ := abs_le.1 (hmove t u)
      constructor <;> simp only [height] <;> linarith [hu.1, hu.2]
  · obtain ⟨h1, h2⟩ : radius u • unknotCurve s = radius v • unknotCurve t ∧
        height a α β (s, u) = height a α β (t, v) := Prod.mk.inj h
    obtain ⟨hr2, hc⟩ := eq_of_smul_unknotCurve_eq (radius_pos u) (radius_pos v) h1
    refine ⟨?_, unknotCurve_injective hc⟩
    by_cases hb : bump u = 0 ∧ bump v = 0
    · simpa [height, hb.1, hb.2] using h2
    · rw [not_and_or] at hb
      rcases hb with hb | hb
      · have hu : ¬(u ≤ 3 / 8 ∨ 5 / 8 ≤ u) := fun h => hb (bump_eq_zero h)
        push Not at hu
        exact eq_of_radius_eq ⟨by linarith [hu.1], by linarith [hu.2]⟩ hr2
      · have hu : ¬(v ≤ 3 / 8 ∨ 5 / 8 ≤ v) := fun h => hb (bump_eq_zero h)
        push Not at hu
        exact (eq_of_radius_eq ⟨by linarith [hu.1], by linarith [hu.2]⟩ hr2.symm).symm
  · have hd1 : HasFDerivAt (fun q : ℝ × ℝ => radius q.2)
        (deriv radius p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (contDiff_radius.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
    have hd2 : HasFDerivAt (fun q : ℝ × ℝ => unknotCurve q.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv unknotCurve p.1)) p := by
      refine ((contDiff_unknotCurve.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p
        hasFDerivAt_fst).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => by simp
    have hd := (hd1.smul hd2).prodMk (hasFDerivAt_height a α β p)
    rw [show fderiv ℝ (annulus a α β) p = _ from hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e1 := congrArg Prod.fst hv
    have e2 := congrArg Prod.snd hv
    simp at e1 e2
    have hder : deriv unknotCurve p.1 = !₂[-Real.sin p.1, Real.cos p.1, 0] := by
      refine HasDerivAt.deriv ?_
      have h' : HasDerivAt (fun t => ![Real.cos t, Real.sin t, 0])
          ![-Real.sin p.1, Real.cos p.1, 0] p.1 := by
        refine hasDerivAt_pi.2 fun i => ?_
        fin_cases i
        · exact Real.hasDerivAt_cos p.1
        · exact Real.hasDerivAt_sin p.1
        · exact hasDerivAt_const p.1 (0 : ℝ)
      exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt p.1 h'
    rw [hder] at e1
    have c0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e1
    have c1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e1
    simp [unknotCurve] at c0 c1
    have k1 : radius p.2 * v.1 = 0 := by
      linear_combination Real.cos p.1 * c1 - Real.sin p.1 * c0 -
        (radius p.2 * v.1) * Real.sin_sq_add_cos_sq p.1
    have hv1 : v.1 = 0 := (mul_eq_zero.1 k1).resolve_left (radius_pos p.2).ne'
    have k2 : deriv radius p.2 * v.2 = 0 := by
      linear_combination Real.cos p.1 * c0 + Real.sin p.1 * c1 -
        (deriv radius p.2 * v.2) * Real.sin_sq_add_cos_sq p.1
    by_cases hb : bump p.2 = 0
    · have hp2 : (partials a α β p).2 = 1 := by simp [partials, deriv_bump_eq_zero hb]
      rw [hv1, hp2] at e2
      exact Prod.ext hv1 (by simpa using e2)
    · have hu : ¬(p.2 ≤ 3 / 8 ∨ 5 / 8 ≤ p.2) := fun h => hb (bump_eq_zero h)
      push Not at hu
      exact Prod.ext hv1 ((mul_eq_zero.1 k2).resolve_left
        (deriv_radius_pos ⟨by linarith [hu.1], by linarith [hu.2]⟩).ne')

/-- A depth between `1/6` and `1/4` whose inverse and its negative are regular values of the
derivative of the bump. -/
theorem exists_depth :
    ∃ a ∈ Ioo (1 / 6 : ℝ) (1 / 4),
      ∀ u, (a * deriv bump u = 1 ∨ a * deriv bump u = -1) → deriv (deriv bump) u ≠ 0 := by
  have hd : Differentiable ℝ (deriv bump) :=
    (contDiff_infty_iff_deriv.1 contDiff_bump).2.differentiable (by simp)
  have hnull : ∀ σ : ℝ, volume
      ((fun u => σ * deriv bump u) '' {u | deriv (deriv bump) u = 0}) = 0 := by
    intro σ
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun u => fderiv ℝ (fun u => σ * deriv bump u) u)
      (fun u _ => ((hd u).const_mul σ).hasFDerivAt.hasFDerivWithinAt) fun u hu => ?_
    have h0 : fderiv ℝ (fun u => σ * deriv bump u) u = 0 := by
      refine ContinuousLinearMap.ext_ring ?_
      rw [fderiv_apply_one_eq_deriv, deriv_const_mul σ (hd u),
        show deriv (deriv bump) u = 0 from hu]
      simp
    simp [h0, ContinuousLinearMap.det]
  by_contra! h
  have hsub : Ioo (4 : ℝ) 6 ⊆ ((fun u => (1 : ℝ) * deriv bump u) '' {u | deriv (deriv bump) u = 0})
      ∪ (fun u => (-1 : ℝ) * deriv bump u) '' {u | deriv (deriv bump) u = 0} := by
    intro c hc
    have hc0 : 0 < c := by linarith [hc.1]
    obtain ⟨u, hu, hu'⟩ := h c⁻¹ ⟨by rw [one_div]; exact inv_strictAnti₀ hc0 hc.2,
      by rw [one_div]; exact inv_strictAnti₀ four_pos hc.1⟩
    rcases hu with hu | hu
    · refine Or.inl ⟨u, hu', ?_⟩
      field_simp at hu
      linarith
    · refine Or.inr ⟨u, hu', ?_⟩
      field_simp at hu
      linarith
  have := measure_mono_null hsub (measure_union_null (hnull 1) (hnull (-1)))
  rw [Real.volume_Ioo] at this
  norm_num at this

/-- A local maximum of a smooth function of one variable with non-zero second derivative has
negative second derivative. -/
theorem deriv_deriv_neg_of_isLocalMax {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x)
    (h : IsLocalMax f x) (hne : deriv (deriv f) x ≠ 0) : deriv (deriv f) x < 0 := by
  refine lt_of_le_of_ne (not_lt.1 fun hpos => hne ?_) hne
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hf
  have hc : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin, h] with y h1 h2
    exact le_antisymm h2 h1
  rw [hc.deriv.deriv_eq]
  simp

theorem deriv_slice (a k u : ℝ) :
    deriv (fun v => v + a * bump v * k) u = 1 + a * deriv bump u * k :=
  ((hasDerivAt_id u).add
    (((contDiff_bump.differentiable (by simp) u).hasDerivAt.const_mul a).mul_const k)).deriv

theorem deriv_deriv_slice (a k u : ℝ) :
    deriv (deriv fun v => v + a * bump v * k) u = a * deriv (deriv bump) u * k := by
  rw [show deriv (fun v => v + a * bump v * k) = fun v => 1 + a * deriv bump v * k from
    funext fun v => deriv_slice a k v]
  exact ((((((contDiff_infty_iff_deriv.1 contDiff_bump).2.differentiable (by simp))
    u).hasDerivAt.const_mul a).mul_const k).const_add 1).deriv

section Depth

variable {a : ℝ} (ha : a ∈ Ioo (1 / 6 : ℝ) (1 / 4))
  (hreg : ∀ u, (a * deriv bump u = 1 ∨ a * deriv bump u = -1) → deriv (deriv bump) u ≠ 0)

include ha in
/-- At a critical point the bump does not vanish and `cos` is `1` or `-1`. -/
theorem critical_cases {α β : ℝ} (hβ : β ≠ 0) {q : ℝ × ℝ}
    (hq : fderiv ℝ (height a α β) q = 0) :
    0 < bump q.2 ∧ Real.sin q.1 = 0 ∧ (Real.cos q.1 = 1 ∨ Real.cos q.1 = -1) ∧
      a * deriv bump q.2 * (α + β * Real.cos q.1) = -1 := by
  obtain ⟨h1, h2⟩ := (fderiv_height_eq_zero_iff a α β q).1 hq
  have hb : bump q.2 ≠ 0 := fun hb => by
    rw [deriv_bump_eq_zero hb] at h2
    norm_num at h2
  have hsin : Real.sin q.1 = 0 := by
    have := ha.1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (mul_ne_zero (by linarith) hb)
    · exact (mul_eq_zero.1 h).resolve_left hβ
  refine ⟨lt_of_le_of_ne (bump_mem _).1 (Ne.symm hb), hsin, ?_, h2⟩
  have h3 := Real.sin_sq_add_cos_sq q.1
  rw [hsin] at h3
  exact sq_eq_one_iff.1 (by linarith)

include ha hreg in
/-- All critical points of the height of the two dipped annuli are non-degenerate. -/
theorem nondegenerate {α β : ℝ} (hαβ : (α = 0 ∧ β = 1) ∨ (α = -1 / 2 ∧ β = -1 / 2))
    {q : ℝ × ℝ} (hq : fderiv ℝ (height a α β) q = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (height a α β)) q) := by
  have hβ : β ≠ 0 := by rcases hαβ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  obtain ⟨hb, hsin, hcos, hcrit⟩ := critical_cases ha hβ hq
  have hk : α + β * Real.cos q.1 = 1 ∨ α + β * Real.cos q.1 = -1 := by
    rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hcos with h | h <;> simp [h]
    · rcases hcos with h | h
      · exact Or.inr (by rw [h]; norm_num)
      · rw [h] at hcrit
        norm_num at hcrit
  have hb2 : deriv (deriv bump) q.2 ≠ 0 := hreg q.2 (by
    rcases hk with h | h <;> rw [h] at hcrit
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith))
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have hcos0 : Real.cos q.1 ≠ 0 := by rcases hcos with h | h <;> rw [h] <;> norm_num
  have hk0 : α + β * Real.cos q.1 ≠ 0 := by rcases hk with h | h <;> rw [h] <;> norm_num
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e1 := DFunLike.congr_fun hv ((1 : ℝ), (0 : ℝ))
  have e2 := DFunLike.congr_fun hv ((0 : ℝ), (1 : ℝ))
  rw [fderiv_fderiv_height, hsin] at e1 e2
  simp only [mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add,
    _root_.zero_apply] at e1 e2
  refine Prod.ext ((mul_eq_zero.1 e1).resolve_left ?_) ((mul_eq_zero.1 e2).resolve_left ?_)
  · exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ha0 hb.ne') (mul_ne_zero hβ hcos0))
  · exact mul_ne_zero (mul_ne_zero ha0 hb2) hk0

include ha hreg in
/-- The dip with `(α, β) = (0, 1)` has a non-degenerate maximum, which is a local maximum. -/
theorem exists_isMaxAt :
    ∃ q, IsMaxAt (height a 0 1) q ∧ IsLocalMax (height a 0 1) q := by
  set f : ℝ → ℝ := fun v => v + a * bump v * 1 with hf
  have hfc : Continuous f := by
    have := contDiff_bump.continuous
    fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (show (3 / 8 : ℝ) ≤ 5 / 8 by norm_num)) hfc.continuousOn
  have h12 : f (1 / 2) ≤ f u := hmax (show (1 / 2 : ℝ) ∈ Icc (3 / 8 : ℝ) (5 / 8) by norm_num)
  have hI : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
    have h38 : f (3 / 8) = 3 / 8 := by simp [hf, bump_eq_zero (Or.inl le_rfl)]
    have h58 : f (5 / 8) = 5 / 8 := by simp [hf, bump_eq_zero (Or.inr le_rfl)]
    have hhalf : f (1 / 2) = 1 / 2 + a := by simp only [hf, bump_half]; ring
    refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
    · rw [← e, h38, hhalf] at h12
      linarith [ha.1]
    · rw [e, h58, hhalf] at h12
      linarith [ha.1]
  have hloc : IsLocalMax f u := hmax.isLocalMax (Icc_mem_nhds hI.1 hI.2)
  have hd := hloc.deriv_eq_zero
  rw [deriv_slice] at hd
  have hlm : IsLocalMax (height a 0 1) (0, u) := by
    have ht : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 ((0 : ℝ), u)) (𝓝 u) :=
      continuous_snd.tendsto _
    filter_upwards [ht.eventually hloc] with q hq
    have hle : a * bump q.2 * Real.cos q.1 ≤ a * bump q.2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _)
        (mul_nonneg (by linarith [ha.1]) (bump_mem _).1)
    simp [height, hf] at hq hle ⊢
    linarith
  have hcrit := hlm.fderiv_eq_zero
  obtain ⟨hb, -, -, -⟩ := critical_cases ha one_ne_zero hcrit
  have hneg := deriv_deriv_neg_of_isLocalMax hfc.continuousAt hloc (by
    rw [deriv_deriv_slice, mul_one]
    exact mul_ne_zero (by linarith [ha.1]) (hreg u (Or.inr (by linarith))))
  rw [deriv_deriv_slice, mul_one] at hneg
  refine ⟨(0, u), ⟨hcrit, fun v hv => ?_⟩, hlm⟩
  rw [fderiv_fderiv_height]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add, zero_mul,
    sub_zero]
  have hab : 0 < a * bump u := mul_pos (by linarith [ha.1]) hb
  rcases eq_or_ne v.2 0 with h2 | h2
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
    rw [h2]
    have := mul_pos hab (mul_self_pos.2 h1)
    linarith
  · have := mul_pos (neg_pos.2 hneg) (mul_self_pos.2 h2)
    have := mul_nonneg hab.le (mul_self_nonneg v.1)
    linarith

include ha hreg in
/-- The dip with `(α, β) = (0, 1)` has a non-degenerate minimum, which is a local minimum. -/
theorem exists_isMinAt :
    ∃ q, IsMinAt (height a 0 1) q ∧ IsLocalMin (height a 0 1) q := by
  set f : ℝ → ℝ := fun v => -(v + a * bump v * -1) with hf
  have hfc : Continuous f := by
    have := contDiff_bump.continuous
    fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (show (3 / 8 : ℝ) ≤ 5 / 8 by norm_num)) hfc.continuousOn
  have h12 : f (1 / 2) ≤ f u := hmax (show (1 / 2 : ℝ) ∈ Icc (3 / 8 : ℝ) (5 / 8) by norm_num)
  have hI : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
    have h38 : f (3 / 8) = -(3 / 8) := by simp [hf, bump_eq_zero (Or.inl le_rfl)]
    have h58 : f (5 / 8) = -(5 / 8) := by simp [hf, bump_eq_zero (Or.inr le_rfl)]
    have hhalf : f (1 / 2) = -(1 / 2) + a := by simp only [hf, bump_half]; ring
    refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
    · rw [← e, h38, hhalf] at h12
      linarith [ha.1]
    · rw [e, h58, hhalf] at h12
      linarith [ha.1]
  have hloc : IsLocalMax f u := hmax.isLocalMax (Icc_mem_nhds hI.1 hI.2)
  have hdf : deriv f = fun v => -(1 + a * deriv bump v * -1) := funext fun v => by
    rw [hf, deriv.fun_neg, deriv_slice]
  have hd := congrFun hdf u
  rw [hloc.deriv_eq_zero] at hd
  have hreg' := hreg u (Or.inl (by linarith))
  have hddf : deriv (deriv f) u = -(a * deriv (deriv bump) u * -1) := by
    rw [hdf, ← deriv_deriv_slice a (-1) u,
      show deriv (fun v => v + a * bump v * -1) = fun v => 1 + a * deriv bump v * -1 from
        funext fun v => deriv_slice a (-1) v, deriv.fun_neg]
  have hneg := deriv_deriv_neg_of_isLocalMax hfc.continuousAt hloc (by
    rw [hddf]
    simpa using ⟨(show a ≠ 0 by linarith [ha.1]), hreg'⟩)
  rw [hddf] at hneg
  have hb : 0 < bump u := lt_of_le_of_ne (bump_mem _).1 fun hb => by
    rw [deriv_bump_eq_zero hb.symm] at hd
    norm_num at hd
  have hlm : IsLocalMin (height a 0 1) (Real.pi, u) := by
    have ht : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (Real.pi, u)) (𝓝 u) := continuous_snd.tendsto _
    filter_upwards [ht.eventually hloc] with q hq
    have hle : a * bump q.2 * -1 ≤ a * bump q.2 * Real.cos q.1 :=
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _)
        (mul_nonneg (by linarith [ha.1]) (bump_mem _).1)
    simp [height, hf] at hq hle ⊢
    linarith
  refine ⟨(Real.pi, u), ⟨(fderiv_height_eq_zero_iff _ _ _ _).2 ⟨by simp, ?_⟩, fun v hv => ?_⟩,
    hlm⟩
  · simp only [Real.cos_pi, one_mul, zero_add]
    linarith
  rw [fderiv_fderiv_height]
  simp only [Real.cos_pi, Real.sin_pi, mul_zero, zero_mul, sub_zero, one_mul, zero_add]
  have hab : 0 < a * bump u := mul_pos (by linarith [ha.1]) hb
  rcases eq_or_ne v.2 0 with h2 | h2
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
    rw [h2]
    have := mul_pos hab (mul_self_pos.2 h1)
    linarith
  · have := mul_pos (neg_pos.2 hneg) (mul_self_pos.2 h2)
    have := mul_nonneg hab.le (mul_self_nonneg v.1)
    linarith

include ha in
/-- The dip with `(α, β) = (-1/2, -1/2)` has no maximum. -/
theorem not_isMaxAt (q : ℝ × ℝ) : ¬ IsMaxAt (height a (-1 / 2) (-1 / 2)) q := by
  intro h
  obtain ⟨hb, hsin, hcos, hcrit⟩ := critical_cases ha (by norm_num) h.1
  rcases hcos with hc | hc
  · have h1 := h.2 (1, 0) (by simp)
    rw [fderiv_fderiv_height, hc, hsin] at h1
    have := mul_pos (show 0 < a by linarith [ha.1]) hb
    norm_num at h1
    linarith
  · rw [hc] at hcrit
    norm_num at hcrit

include ha hreg in
/-- The dip with `(α, β) = (-1/2, -1/2)` has a saddle. -/
theorem exists_isSaddleAt : ∃ q : ℝ × ℝ, q.1 = 0 ∧
    IsSaddleAt (height a (-1 / 2) (-1 / 2)) q := by
  set f : ℝ → ℝ := fun v => v + a * bump v * -1 with hf
  have hfc : Continuous f := by
    have := contDiff_bump.continuous
    fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)) hfc.continuousOn
  have h12 : f (3 / 8) ≤ f u := hmax (show (3 / 8 : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2) by norm_num)
  have hI : u ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    have h38 : f (3 / 8) = 3 / 8 := by simp [hf, bump_eq_zero (Or.inl le_rfl)]
    have h14 : f (1 / 4) = 1 / 4 := by
      simp only [hf, bump_eq_zero (Or.inl (show (1 / 4 : ℝ) ≤ 3 / 8 by norm_num))]
      ring
    have hhalf : f (1 / 2) = 1 / 2 - a := by simp only [hf, bump_half]; ring
    refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
    · rw [← e, h14, h38] at h12
      linarith
    · rw [e, hhalf, h38] at h12
      linarith [ha.1]
  have hloc : IsLocalMax f u := hmax.isLocalMax (Icc_mem_nhds hI.1 hI.2)
  have hd := hloc.deriv_eq_zero
  rw [deriv_slice] at hd
  have hneg := deriv_deriv_neg_of_isLocalMax hfc.continuousAt hloc (by
    rw [deriv_deriv_slice]
    exact mul_ne_zero (mul_ne_zero (by linarith [ha.1]) (hreg u (Or.inl (by linarith))))
      (by norm_num))
  rw [deriv_deriv_slice] at hneg
  have hb : 0 < bump u := lt_of_le_of_ne (bump_mem _).1 fun hb => by
    rw [deriv_bump_eq_zero hb.symm] at hd
    norm_num at hd
  refine ⟨(0, u), rfl, (fderiv_height_eq_zero_iff _ _ _ _).2 ⟨by simp, ?_⟩, ⟨(0, 1), ?_⟩,
    (1, 0), ?_⟩
  · simp only [Real.cos_zero, mul_one]
    linarith
  · rw [fderiv_fderiv_height]
    norm_num
    linarith
  · rw [fderiv_fderiv_height]
    have := mul_pos (show 0 < a by linarith [ha.1]) hb
    norm_num
    linarith

end Depth

/-- With `(α, β) = (-1, 0)` and `a > 1/8` the height has a circle of critical points. -/
theorem exists_critical_circle {a : ℝ} (ha : 1 / 8 < a) :
    ∃ u : ℝ, ∀ t : ℝ, fderiv ℝ (height a (-1) 0) (t, u) = 0 := by
  set f : ℝ → ℝ := fun v => v + a * bump v * -1 with hf
  have hfc : Continuous f := by
    have := contDiff_bump.continuous
    fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)) hfc.continuousOn
  have h12 : f (3 / 8) ≤ f u := hmax (show (3 / 8 : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2) by norm_num)
  have hI : u ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
    · rw [← e] at h12
      simp only [hf, bump_eq_zero (Or.inl le_rfl),
        bump_eq_zero (Or.inl (show (1 / 4 : ℝ) ≤ 3 / 8 by norm_num))] at h12
      linarith
    · rw [e] at h12
      simp only [hf, bump_eq_zero (Or.inl le_rfl), bump_half] at h12
      linarith
  have hd := (hmax.isLocalMax (Icc_mem_nhds hI.1 hI.2)).deriv_eq_zero
  rw [deriv_slice] at hd
  refine ⟨u, fun t => ?_⟩
  rw [fderiv_height_eq_zero_iff]
  exact ⟨by simp, by linarith⟩

end Knot.DippedAnnulus

end
