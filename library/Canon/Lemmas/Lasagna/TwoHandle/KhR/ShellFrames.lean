/-
The orientation of a shell over the reversed cap.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FoamCategories.Lasagna.RadialShells
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle
import Canon.Knot.CobordismReverse
import Canon.Lemmas.Knot.RadialPush
import Canon.Lemmas.Lasagna.TwoHandle.KhR.SurfaceChart
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The frames of a shell over the reversed cap

The cap seen backwards is a disc with one global chart `z ↦ (g • z, τ)`, `τ` and `g` functions of
`‖z‖²`.  So the bases of a surface on it put in the shell are those of one sign of the
determinant, and the way a diagram crosses the inner sphere fixes the sign.

## Main results

* `Lasagna.DeathShell.surface_eq`: the chart covers the surface.
* `Lasagna.DeathShell.wedge_chart_neg`: it is negative for the coframe.
* `Lasagna.DeathShell.isOrientedShellOver`: a diagram with the shell as surface is oriented by it.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Knot Module

noncomputable section

namespace Lasagna.DeathShell

/-- Four-space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

open FoamCat

/-- Euclidean space of dimension two. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Euclidean space of dimension three. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The time over the square `m` of the radius in the chart. -/
def discTime (m : ℝ) : ℝ := (1 - m) / (2 * (1 + m))

/-- The square of the factor of the chart. -/
def spread (m : ℝ) : ℝ := if m ≤ 1 / 20 then 4 / (1 + m) else capProfile (1 - discTime m) / m

theorem discTime_gt {m : ℝ} (hm : -1 < m) : -1 / 2 < discTime m := by
  rw [discTime, lt_div_iff₀ (by linarith)]
  linarith

theorem discTime_le {m : ℝ} (hm : 0 ≤ m) : discTime m ≤ 1 / 2 := by
  rw [discTime, div_le_iff₀ (by linarith)]
  linarith

theorem one_sub_discTime {m : ℝ} (hm : -1 < m) : 1 - discTime m = 1 / 2 + m / (1 + m) := by
  have : 1 + m ≠ 0 := by linarith
  unfold discTime
  field_simp
  ring

theorem capProfile_discTime {m : ℝ} (hm : -1 < m) (hm' : m ≤ 1 / 19) :
    capProfile (1 - discTime m) = 4 * m / (1 + m) := by
  rw [one_sub_discTime hm, capProfile_of_le]
  · ring
  · have : m / (1 + m) ≤ 1 / 20 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

theorem spread_eq_of_lt {m : ℝ} (hm : -1 < m) (hm' : m ≤ 1 / 19) : spread m = 4 / (1 + m) := by
  unfold spread
  split_ifs with h
  · rfl
  · rw [capProfile_discTime hm hm']
    have : m ≠ 0 := by linarith
    have : 1 + m ≠ 0 := by linarith
    field_simp

theorem spread_mul {m : ℝ} (hm : -1 < m) : spread m * m = capProfile (1 - discTime m) := by
  unfold spread
  split_ifs with h
  · rw [capProfile_discTime hm (by linarith)]
    ring
  · exact div_mul_cancel₀ _ (by linarith)

theorem spread_pos {m : ℝ} (hm : -1 < m) : 0 < spread m := by
  unfold spread
  split_ifs with h
  · exact div_pos (by norm_num) (by linarith)
  · refine div_pos (capProfile_pos ?_) (by linarith)
    rw [one_sub_discTime hm]
    linarith [div_pos (show (0 : ℝ) < m by linarith) (show 0 < 1 + m by linarith)]

theorem contDiffAt_discTime {m : ℝ} (hm : -1 < m) : ContDiffAt ℝ ∞ discTime m :=
  (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
    (show (2 : ℝ) * (1 + m) ≠ 0 by linarith)

theorem contDiffAt_spread {m : ℝ} (hm : -1 < m) : ContDiffAt ℝ ∞ spread m := by
  rcases lt_or_ge m (1 / 19) with h | h
  · refine ((contDiffAt_const (c := (4 : ℝ))).div
      ((contDiffAt_const (c := (1 : ℝ))).add contDiffAt_id)
      (show (1 : ℝ) + m ≠ 0 by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hm h] with u hu
    exact spread_eq_of_lt hu.1 hu.2.le
  · refine (((contDiff_capProfile.contDiffAt.comp m
      ((contDiffAt_const (c := (1 : ℝ))).sub (contDiffAt_discTime hm))).div contDiffAt_id
      (show m ≠ 0 by linarith))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 / 20 < m by linarith)] with u hu
    exact if_neg (not_le.2 hu)

/-- The factor of the chart. -/
def discFactor (m : ℝ) : ℝ := Real.sqrt (spread m)

theorem discFactor_pos {m : ℝ} (hm : -1 < m) : 0 < discFactor m := Real.sqrt_pos.2 (spread_pos hm)

theorem sq_discFactor {m : ℝ} (hm : -1 < m) : discFactor m ^ 2 = spread m :=
  Real.sq_sqrt (spread_pos hm).le

theorem contDiffAt_discFactor {m : ℝ} (hm : -1 < m) : ContDiffAt ℝ ∞ discFactor m :=
  (contDiffAt_spread hm).sqrt (spread_pos hm).ne'

theorem hasDerivAt_discTime {m : ℝ} (hm : -1 < m) :
    HasDerivAt discTime (-(1 / (1 + m) ^ 2)) m := by
  have h : HasDerivAt discTime
      ((-1 * (2 * (1 + m)) - (1 - m) * (2 * 1)) / (2 * (1 + m)) ^ 2) m :=
    (((hasDerivAt_id m).const_sub 1).congr_deriv rfl).div
      (((hasDerivAt_id m).const_add 1).const_mul 2) (show (2 : ℝ) * (1 + m) ≠ 0 by linarith)
  refine h.congr_deriv ?_
  have : 1 + m ≠ 0 := by linarith
  field_simp
  ring

/-- Where the surface is near the apex the factor solves `g g' = -2 / (1 + m)²`. -/
theorem discFactor_mul_deriv {m : ℝ} (hm : -1 < m) (hm' : m < 1 / 19) :
    discFactor m * deriv discFactor m = -(2 / (1 + m) ^ 2) := by
  have h1 := ((contDiffAt_discFactor hm).differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivAt (fun u => discFactor u ^ 2) (-(4 / (1 + m) ^ 2)) m := by
    refine ((((hasDerivAt_id m).const_add 1).inv (show (1 : ℝ) + m ≠ 0 by linarith)).const_mul 4
      |>.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id, div_eq_mul_inv]
      ring
    · filter_upwards [Ioo_mem_nhds hm hm'] with u hu
      rw [sq_discFactor hu.1, spread_eq_of_lt hu.1 hu.2.le, div_eq_mul_inv]
      rfl
  have h3 := (h1.pow 2).unique h2
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h3
  linear_combination h3 / 2

/-- A point of the plane as a point of space of height zero. -/
def planeVec : E2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

theorem planeVec_apply (z : E2) :
    planeVec z 0 = z 0 ∧ planeVec z 1 = z 1 ∧ planeVec z 2 = 0 := by
  simp [planeVec]

/-- **The chart** of the cap seen backwards. -/
def discChart (z : E2) : E3 × ℝ :=
  (discFactor (‖z‖ ^ 2) • planeVec z, discTime (‖z‖ ^ 2))

theorem neg_one_lt_sq (z : E2) : -1 < ‖z‖ ^ 2 := lt_of_lt_of_le neg_one_lt_zero (sq_nonneg _)

theorem norm_sq_two (z : E2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem contDiff_discChart : ContDiff ℝ ∞ discChart := contDiff_iff_contDiffAt.2 fun z =>
  (((contDiffAt_discFactor (neg_one_lt_sq z)).comp z (contDiff_norm_sq ℝ).contDiffAt).smul
    planeVec.contDiff.contDiffAt).prodMk
    ((contDiffAt_discTime (neg_one_lt_sq z)).comp z (contDiff_norm_sq ℝ).contDiffAt)

/-- The chart covers the surface. -/
theorem surface_eq : RoundCircle.cap.reverse.surface = discChart '' closedBall 0 1 := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx2, hx⟩, ht0, ht1⟩
    simp only at hx2 hx ht0 ht1
    have ht : t ≤ 1 / 2 := not_lt.1 fun h => by
      nlinarith [capProfile_neg (show 1 - t < 1 / 2 by linarith), sq_nonneg (x 0), sq_nonneg (x 1)]
    set m := (1 / 2 - t) / (1 / 2 + t) with hm
    have hm0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hm1 : m ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hmt : discTime m = t := by
      rw [hm, discTime]
      have : 1 / 2 + t ≠ 0 := by linarith
      field_simp
      ring
    have hg := discFactor_pos (show -1 < m by linarith)
    let z : E2 := (discFactor m)⁻¹ • !₂[x 0, x 1]
    have hz : ‖z‖ ^ 2 = m := by
      rw [norm_smul, mul_pow, norm_sq_two, norm_inv, Real.norm_eq_abs, abs_of_pos hg, inv_pow,
        sq_discFactor (by linarith)]
      simp [hx, ← hmt, ← spread_mul (show -1 < m by linarith),
        inv_mul_cancel_left₀ (spread_pos (show -1 < m by linarith)).ne']
    refine ⟨z, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · nlinarith [norm_nonneg z]
    · rw [discChart, hz, hmt]
      refine Prod.ext ?_ rfl
      ext i
      fin_cases i <;> simp [hx2, z, hg.ne', planeVec]
  · rintro ⟨z, hz, e⟩
    obtain ⟨h0, h1, h2⟩ := planeVec_apply z
    have hm : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.1 hz]
    have hm0 := neg_one_lt_sq z
    rw [← e]
    refine ⟨⟨by simp [discChart, h2], ?_⟩, ?_,
      show discTime (‖z‖ ^ 2) ≤ 1 by linarith [discTime_le (sq_nonneg ‖z‖)]⟩
    · simp [discChart, h0, h1]
      rw [← spread_mul hm0, ← sq_discFactor hm0, norm_sq_two]
      ring
    · exact div_nonneg (by linarith) (by linarith)

/-- The differential of the chart. -/
theorem hasFDerivAt_discChart (z : E2) :
    HasFDerivAt discChart
      ((discFactor (‖z‖ ^ 2) • planeVec +
          ((2 * deriv discFactor (‖z‖ ^ 2)) • innerSL ℝ z).smulRight (planeVec z)).prod
        ((-(2 / (1 + ‖z‖ ^ 2) ^ 2)) • innerSL ℝ z)) z := by
  have hn := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hg := ((contDiffAt_discFactor (neg_one_lt_sq z)).differentiableAt
    (by simp)).hasDerivAt.comp_hasFDerivAt z hn
  have ht := (hasDerivAt_discTime (neg_one_lt_sq z)).comp_hasFDerivAt z hn
  refine ((hg.smul planeVec.hasFDerivAt).congr_fderiv ?_).prodMk (ht.congr_fderiv ?_)
  · ext v : 1
    simp
    rw [mul_comm (deriv discFactor (‖z‖ ^ 2)), mul_right_comm]
  · ext v : 1
    simp
    ring

/-- **The chart is negative.** -/
theorem wedge_chart_neg (z a b : E2) : ∃ K : ℝ, 0 < K ∧
    Knot.wedge (RoundCircle.cap.reverse.coframe (discChart z))
      (fderiv ℝ discChart z b) (fderiv ℝ discChart z a) = -K * frameDet a b := by
  obtain ⟨h0, h1, -⟩ := planeVec_apply z
  obtain ⟨a0, a1, -⟩ := planeVec_apply a
  obtain ⟨b0, b1, -⟩ := planeVec_apply b
  have hm0 := neg_one_lt_sq z
  have hsum := norm_sq_two z
  set m := ‖z‖ ^ 2 with hm
  set g := discFactor m
  set c := deriv discFactor m
  have hg : 0 < g := discFactor_pos hm0
  rw [(hasFDerivAt_discChart z).fderiv]
  show ∃ K : ℝ, 0 < K ∧ Knot.wedge
    (rescaleCoframe (-1) (capCoframe ((discChart z).1, 1 - (discChart z).2))) _ _ = _
  have hin : ∀ v : E2, inner ℝ z v = z 0 * v 0 + z 1 * v 1 := fun v => by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  by_cases ht : 1 - discTime m ≤ 27 / 50
  · have hms : m < 1 / 19 := by
      by_contra hc
      rw [one_sub_discTime hm0] at ht
      have : m / (1 + m) ≤ 1 / 25 := by linarith
      rw [div_le_iff₀ (by linarith)] at this
      linarith
    refine ⟨4 / (1 + m) ^ 2, by positivity, ?_⟩
    rw [capCoframe, if_pos (by exact ht)]
    have hgc : g * c = -(2 / (1 + m) ^ 2) := discFactor_mul_deriv hm0 hms
    have hgg : g * g = 4 / (1 + m) := by
      rw [← sq, sq_discFactor hm0, spread_eq_of_lt hm0 hms.le]
    have hK : g * g + 2 * (g * c) * m = 4 / (1 + m) ^ 2 := by
      rw [hgg, hgc]
      have : 1 + m ≠ 0 := by linarith
      field_simp
      ring
    rw [← hK]
    simp [Knot.wedge, rescaleCoframe, frameDet, a0, a1, b0, b1, h0, h1, hin, ← hm, g, c]
    rw [hsum]
    ring
  · have hpos : 0 < m := by
      by_contra hc
      refine ht ?_
      rw [show m = 0 from le_antisymm (not_lt.1 hc) (hm ▸ sq_nonneg _)]
      norm_num [discTime]
    refine ⟨2 / (1 + m) ^ 2 * g ^ 2 * m, by positivity, ?_⟩
    rw [capCoframe, if_neg (by exact ht)]
    simp [Knot.wedge, rescaleCoframe, collarCoframe, quarterTurn, discChart, frameDet,
      PiLp.inner_apply, Fin.sum_univ_three, a0, a1, b0, b1, h0, h1,
      (planeVec_apply a).2.2, (planeVec_apply b).2.2, (planeVec_apply z).2.2, hin, ← hm, g]
    rw [hsum]
    ring

/-- The chart in the shell. -/
def discPoint (z : E2) : E4 := radialPoint (discChart z)

/-- The left inverse of the chart in the shell. -/
def discInverse (y : E4) : E2 :=
  (discFactor ((3 - 4 * ‖y‖) / (4 * ‖y‖ - 1)))⁻¹ •
    !₂[stereoProj (‖y‖⁻¹ • y) 0, stereoProj (‖y‖⁻¹ • y) 1]

theorem norm_radialPoint (q : E3 × ℝ) (h : 0 ≤ (1 + q.2) / 2) :
    ‖radialPoint q‖ = (1 + q.2) / 2 := by
  rw [radialPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg h,
    mem_sphere_zero_iff_norm.1 (stereoInv q.1).2, mul_one]

theorem discChart_time (z : E2) : 0 < (1 + (discChart z).2) / 2 := by
  have := discTime_gt (neg_one_lt_sq z)
  show 0 < (1 + discTime _) / 2
  linarith

theorem discInverse_discPoint (z : E2) : discInverse (discPoint z) = z := by
  have hm := neg_one_lt_sq z
  have hr := discChart_time z
  obtain ⟨h0, h1, -⟩ := planeVec_apply z
  rw [discPoint, discInverse]
  have hs : stereoProj (‖radialPoint (discChart z)‖⁻¹ • radialPoint (discChart z)) =
      (discChart z).1 := stereoProj_normalize_smul_stereoInv hr _
  rw [hs, norm_radialPoint _ hr.le]
  have hm' : (3 - 4 * ((1 + (discChart z).2) / 2)) / (4 * ((1 + (discChart z).2) / 2) - 1) =
      ‖z‖ ^ 2 := by
    have : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    simp only [discChart, discTime]
    field_simp
    ring
  rw [hm']
  ext i
  fin_cases i <;> simp [discChart, h0, h1, inv_mul_cancel_left₀ (discFactor_pos hm).ne']

/-- The domain of the left inverse. -/
def shellDomain : Set E4 := {y | 1 / 4 < ‖y‖ ∧ y 3 ≠ ‖y‖}

theorem contDiffOn_discInverse : ContDiffOn ℝ ∞ discInverse shellDomain := by
  rintro y ⟨hy, hy3⟩
  have hy0 : 0 < ‖y‖ := by linarith
  have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  have h3 : (‖y‖⁻¹ • y) 3 ≠ 1 := fun h => hy3 (by
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_one₀ hy0.ne'] at h
    exact h.symm)
  have he : ‖y‖ • (stereoInv (stereoProj (‖y‖⁻¹ • y)) : E4) = y := by
    rw [stereoInv_stereoProj hn h3, smul_inv_smul₀ hy0.ne']
  have hs := contDiffAt_stereoProj_normalize hy0 (stereoProj (‖y‖⁻¹ • y))
  rw [he] at hs
  have hd : 0 < 4 * ‖y‖ - 1 := by linarith
  have hm : -1 < (3 - 4 * ‖y‖) / (4 * ‖y‖ - 1) := by
    rw [lt_div_iff₀ hd]
    linarith
  have hnc : ContDiffAt ℝ ∞ (fun w : E4 => ‖w‖) y :=
    contDiffAt_norm ℝ (norm_pos_iff.1 hy0)
  have hv : ContDiffAt ℝ ∞ (fun w : E4 =>
      (!₂[stereoProj (‖w‖⁻¹ • w) 0, stereoProj (‖w‖⁻¹ • w) 1] : E2)) y :=
    contDiffAt_euclidean.2 fun i => by
      fin_cases i <;> exact contDiffAt_euclidean.1 hs _
  have hq : ContDiffAt ℝ ∞ (fun w : E4 => (3 - 4 * ‖w‖) / (4 * ‖w‖ - 1)) y :=
    (contDiffAt_const.sub (contDiffAt_const.mul hnc)).div
      ((contDiffAt_const.mul hnc).sub contDiffAt_const) hd.ne'
  have hf : ContDiffAt ℝ ∞ (fun w : E4 => discFactor ((3 - 4 * ‖w‖) / (4 * ‖w‖ - 1))) y :=
    ContDiffAt.comp (g := discFactor) y (contDiffAt_discFactor hm) hq
  exact ((hf.inv (discFactor_pos hm).ne').smul hv).contDiffWithinAt

theorem contDiff_discPoint : ContDiff ℝ ∞ discPoint := by
  have h : ContDiff ℝ ∞ radialPoint :=
    ((contDiff_const.add contDiff_snd).div_const 2).smul
      (contDiff_coe_stereoInv.comp contDiff_fst)
  exact h.comp contDiff_discChart

theorem fderiv_discPoint (z a : E2) :
    fderiv ℝ discPoint z a = fderiv ℝ radialPoint (discChart z) (fderiv ℝ discChart z a) := by
  have h : ContDiff ℝ ∞ radialPoint :=
    ((contDiff_const.add contDiff_snd).div_const 2).smul
      (contDiff_coe_stereoInv.comp contDiff_fst)
  rw [show discPoint = radialPoint ∘ discChart from rfl,
    fderiv_comp z (h.differentiable (by simp) _) (contDiff_discChart.differentiable (by simp) z)]
  rfl

/-- The differential into the shell is injective. -/
theorem fderiv_radialPoint_injective {q : E3 × ℝ} (hq : 0 < (1 + q.2) / 2) :
    Injective (fderiv ℝ radialPoint q) := fun u v h => by
  obtain ⟨x, t⟩ := q
  have e : fderiv ℝ radialPoint (x, t) ((u - v).1, (u - v).2) =
      (0 : ℝ) • (stereoInv x : E4) + (0 : ℝ) •
        fderiv ℝ (fun y => (stereoInv y : E4)) x (0 : E3) := by
    rw [Prod.mk.eta, map_sub, h, sub_self, zero_smul, zero_smul, add_zero]
  obtain ⟨h2, h1⟩ := RadialShells.eq_of_fderiv_radialPoint e
  rw [mul_zero] at h2
  rw [zero_smul] at h1
  exact sub_eq_zero.1 (Prod.ext ((smul_eq_zero.1 h1).resolve_left hq.ne') h2)

/-- **A diagram with the shell over the reversed cap as surface is oriented by it.** -/
theorem isOrientedShellOver {K K' : SphereLink} (hK : IsVerticalLink K RoundCircle.target.link)
    {D : Diagram (fun _ : Unit => K) K'} (hD : D.IsShellOver RoundCircle.cap.reverse) :
    IsOrientedShellOver D RoundCircle.cap.reverse := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcar : D.surface.carrier = discPoint '' closedBall 0 1 := by
    rw [hD.2, surface_eq, image_image]
    rfl
  have hU : D.surface.carrier ⊆ shellDomain := by
    rw [hcar]
    rintro _ ⟨z, -, rfl⟩
    have hr := discChart_time z
    have hn := norm_radialPoint (discChart z) hr.le
    refine ⟨?_, fun h => ?_⟩
    · show 1 / 4 < ‖discPoint z‖
      rw [discPoint, hn]
      have := discTime_gt (neg_one_lt_sq z)
      show 1 / 4 < (1 + discTime _) / 2
      linarith
    · rw [discPoint, hn, radialPoint, PiLp.smul_apply, smul_eq_mul] at h
      exact stereoInv_apply_three_ne_one _ (mul_left_cancel₀ hr.ne' (h.trans (mul_one _).symm))
  obtain ⟨ε, -, hfr⟩ := D.surface.exists_sign_frames contDiffOn_discInverse contDiff_discPoint hU
    hcar (convex_closedBall _ _).isPreconnected discInverse_discPoint
  refine ⟨hD, fun q hq u v huv => ?_⟩
  suffices hε : ε < 0 by
    rw [surface_eq] at hq
    obtain ⟨z, -, rfl⟩ := hq
    rw [hfr] at huv
    obtain ⟨y, -, a, b, hab, e⟩ := huv
    have hy : z = y := by
      rw [← discInverse_discPoint z, ← discInverse_discPoint y]
      exact congrArg discInverse (congrArg (fun p : TangentBundle (𝓡 4) E4 ×
        TangentBundle (𝓡 4) E4 => p.1.proj) e)
    subst hy
    have ea : u = fderiv ℝ discChart z a := fderiv_radialPoint_injective (discChart_time z)
      ((congrArg (fun p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => p.1.2) e).trans
        (fderiv_discPoint z a))
    have eb : v = fderiv ℝ discChart z b := fderiv_radialPoint_injective (discChart_time z)
      ((congrArg (fun p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => p.2.2) e).trans
        (fderiv_discPoint z b))
    obtain ⟨c, hc, hw⟩ := wedge_chart_neg z a b
    rw [ea, eb, hw]
    nlinarith [neg_of_mul_pos_right hab hε.le]
  -- the sign at a point of the inner sphere
  let x : E3 := RoundCircle.target.link (0 : Fin 1) 0
  let dx : E3 := deriv (RoundCircle.target.link (0 : Fin 1)) 0
  let v₀ : TangentBundle (𝓡 3) (sphere (0 : E4) 1) := ⟨RoundCircle.target.link.toSphere (0 : Fin 1) 0,
    (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (RoundCircle.target.link.toSphere (0 : Fin 1)) 0 (1 : ℝ)⟩
  have hv₀ : v₀ ∈ K.tangents := by
    rw [hK.1]
    exact ⟨_, _, 1, one_pos, rfl⟩
  obtain ⟨a, ha, hmem⟩ := (D.crosses' ()).2.1 v₀ hv₀
  have hp : ((v₀.proj : sphere (0 : E4) 1) : E4) = (stereoInv x : E4) := rfl
  have hpc : (stereoInv x : E4) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall (stereoInv x).2
  obtain ⟨U, hUo, hKU, hsm, -⟩ := (D.ball ()).exists_open'
  have hdiff : DifferentiableAt ℝ (D.ball ()).toFun (stereoInv x : E4) :=
    ((contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt (hUo.mem_nhds (hKU hpc))).differentiableAt
      (by simp)
  have hφd : fderiv ℝ (D.ball ()).toFun (stereoInv x : E4) =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4 :=
    ((uniqueDiffOn_convex (convex_closedBall (0 : E4) 1)
      ⟨0, by simp [interior_closedBall]⟩) _ hpc).eq hdiff.hasFDerivAt.hasFDerivWithinAt
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4).hasFDerivAt.hasFDerivWithinAt.congr
          (fun p hp => hD.1 p hp) (hD.1 _ hpc))
  have hsecond : mfderiv (𝓡 3) (𝓡 4) (D.ball ()).sphereMap v₀.proj v₀.2 =
      (1 / 2 : ℝ) • fderiv ℝ (fun y => (stereoInv y : E4)) x dx := by
    have hcoe : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v₀.proj :=
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
    have h := ((show DifferentiableAt ℝ (D.ball ()).toFun (v₀.proj : E4) from
      hdiff).hasFDerivAt.hasMFDerivAt.comp v₀.proj hcoe.hasMFDerivAt).mfderiv
    rw [show (D.ball ()).sphereMap = (D.ball ()).toFun ∘ ((↑) : sphere (0 : E4) 1 → E4) from rfl,
      h]
    show fderiv ℝ (D.ball ()).toFun (stereoInv x : E4) (sphereVec v₀) = _
    rw [hφd, show sphereVec v₀ = _ from RadialShells.sphereVec_toSphere _ (0 : Fin 1) 0 1]
    simp [x, dx]
  have hx0 : (x, (0 : ℝ)) ∈ RoundCircle.cap.reverse.surface := by
    obtain ⟨ε', hε', hb⟩ := RoundCircle.cap.reverse.bottom'
    exact ⟨((hb 0 hε').1 x).2 (mem_iUnion.2 ⟨(0 : Fin 1), 0, rfl⟩), le_rfl, zero_le_one⟩
  rw [surface_eq] at hx0
  obtain ⟨z, -, hz⟩ := hx0
  rw [hfr] at hmem
  obtain ⟨y, -, a', b', hab, e⟩ := hmem
  have hzy : z = y := by
    rw [← discInverse_discPoint z, ← discInverse_discPoint y]
    refine congrArg discInverse ?_
    have e1 : (D.ball ()).toFun (stereoInv x : E4) = discPoint y :=
      congrArg (fun p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => p.1.proj) e
    rw [← e1, hD.1 _ hpc, discPoint, hz, radialPoint]
    norm_num
  subst hzy
  have eu : mfderiv (𝓡 4) (𝓡 4) (D.ball ()).toFun (v₀.proj : E4) a = fderiv ℝ discPoint z a' :=
    congrArg (fun p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => p.1.2) e
  have ev : mfderiv (𝓡 3) (𝓡 4) (D.ball ()).sphereMap v₀.proj v₀.2 = fderiv ℝ discPoint z b' :=
    congrArg (fun p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => p.2.2) e
  rw [mfderiv_eq_fderiv, hp] at eu
  rw [hφd, fderiv_discPoint, hz] at eu
  rw [hsecond, fderiv_discPoint, hz] at ev
  rcases hwu : fderiv ℝ discChart z a' with ⟨wu, su⟩
  rcases hwv : fderiv ℝ discChart z b' with ⟨wv, sv⟩
  rw [hwu] at eu
  rw [hwv] at ev
  obtain ⟨rfl, hwv'⟩ : sv = 0 ∧ wv = dx := by
    obtain ⟨h1, h2⟩ := RadialShells.eq_of_fderiv_radialPoint
      (α := 0) (β := 1 / 2) (w := dx) (ev.symm.trans (by rw [zero_smul, zero_add]))
    refine ⟨by simpa using h1, ?_⟩
    rw [add_zero] at h2
    exact smul_right_injective E3 (by norm_num : (1 / 2 : ℝ) ≠ 0) h2
  subst hwv'
  have horth : inner ℝ (stereoInv x : E4) (fderiv ℝ (fun y => (stereoInv y : E4)) x wu) = 0 := by
    have hd := (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
    have e' : HasFDerivAt (fun _ : E3 => (1 : ℝ)) _ x :=
      (hd.inner ℝ hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)
    have e'' := DFunLike.congr_fun (e'.unique (hasFDerivAt_const (1 : ℝ) x)) wu
    simp [fderivInnerCLM_apply, real_inner_comm] at e''
    simpa [real_inner_comm] using e''
  have hsu : 0 < su := by
    have h := congrArg (inner ℝ (stereoInv x : E4))
      (show (1 / 2 : ℝ) • (a : E4) = fderiv ℝ radialPoint (x, 0) (wu, su) from eu)
    rw [RadialShells.fderiv_radialPoint] at h
    simp [inner_add_right, inner_smul_right, horth] at h
    have ha' : 0 < inner ℝ (stereoInv x : E4) a := by rw [real_inner_comm]; exact ha
    linarith
  obtain ⟨c, hc, hw⟩ := wedge_chart_neg z a' b'
  rw [hwu, hwv, hz] at hw
  obtain ⟨ε', hε', hb⟩ := RoundCircle.cap.reverse.bottom'
  rw [show RoundCircle.cap.reverse.coframe (x, 0) = collarCoframe dx from
    (hb 0 hε').2 (0 : Fin 1) 0] at hw
  have hdx : 0 < inner ℝ dx dx :=
    real_inner_self_pos.2 (RoundCircle.target.link.deriv_ne_zero (0 : Fin 1) 0)
  simp [Knot.wedge, collarCoframe] at hw
  rw [real_inner_self_eq_norm_sq] at hdx
  have hdet : frameDet a' b' < 0 := by nlinarith [mul_pos hdx hsu]
  nlinarith

end Lasagna.DeathShell

end
