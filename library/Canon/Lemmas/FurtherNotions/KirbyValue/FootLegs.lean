/-
The radial legs of a coupon in the chart of a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootCoupon
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# The radial legs of a coupon

The chart of a foot (`KirbyValue.FootChart`) carries the legs of the drawing of its coupon
(`KirbyValue.FootCoupon`) to radial segments, framed towards the viewer.

## Main definitions

* `FurtherNotions.RelativeHandlebody.rayFigure`: the figure of a radial segment.

## Main results

* `FurtherNotions.RelativeHandlebody.IsConeProfile.map_rayPoint`: the image of a leg.
* `FurtherNotions.RelativeHandlebody.IsCouponProfile.footCube_square`: the image of the coupon.
-/

open Set RibbonGraphB CategoryTheory FurtherNotions.KirbyStack
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {k l : ℝ → ℝ} {top : Bool} {y : ℝ}

/-- The point at the height `t` of a leg above (`top = true`) or below the coupon, which ends over
the point `y`. -/
def rayPoint (k l : ℝ → ℝ) (top : Bool) (y t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + (y - 1 / 2) * radiusRatio k l top t, t)

/-- The distance of this point from the centre of the foot. -/
def legRadius (k l : ℝ → ℝ) (top : Bool) (y t : ℝ) : ℝ :=
  √((4 * y - 2) ^ 2 + 1) * (outward top * (l t * k t)) / √(((4 * y - 2) * l t) ^ 2 + k t ^ 2)

/-- The chart makes the legs radial. -/
theorem coneChart_rayPoint {t : ℝ} (hk : 0 < k t) : coneChart k l (rayPoint k l top y t) =
    legRadius k l top y t • boxDirection top (1 / 2, y) := by
  set S := √(((4 * y - 2) * l t) ^ 2 + k t ^ 2) with hS
  set M := √((4 * y - 2) ^ 2 + 1) with hM
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hM0 : 0 < M := Real.sqrt_pos.2 (by positivity)
  have ho := outward_mul_self top
  have e1 : boxLength (rayPoint k l top y t) = S / k t := by
    rw [eq_div_iff hk.ne', ← sq_eq_sq₀ (mul_pos (boxLength_pos _) hk).le hS0.le, mul_pow,
      boxLength_sq, hS, Real.sq_sqrt (by positivity)]
    simp only [rayPoint, radiusRatio]
    field_simp
    linear_combination 4 * (4 * y - 2) ^ 2 * l t ^ 2 * ho
  have e2 : √((4 * y - 2) ^ 2 + (2 - 4 * (1 / 2)) ^ 2 + 1) = M := by
    rw [hM]
    norm_num
  have e3 : legRadius k l top y t * M⁻¹ = outward top * (l t * k t) / S := by
    rw [legRadius, ← hS, ← hM]
    field_simp
  rw [boxDirection, e2, smul_smul, e3]
  ext i
  fin_cases i
  · show (boxLength _)⁻¹ * (k t * (4 * (1 / 2 + (y - 1 / 2) * (outward top * l t / k t)) - 2)) =
      outward top * (l t * k t) / S * (4 * y - 2)
    rw [e1]
    field_simp
    ring
  · show (boxLength _)⁻¹ * (k t * (2 - 4 * (1 / 2))) = _ * (2 - 4 * (1 / 2))
    norm_num
  · show (boxLength _)⁻¹ * l t = outward top * (l t * k t) / S * outward top
    rw [e1]
    field_simp
    linear_combination -l t * ho

/-- Along a leg the distance from the centre grows. -/
theorem IsConeProfile.hasDerivAt_legRadius (h : IsConeProfile k l) (top : Bool) (y t : ℝ) :
    ∃ d, 0 < outward top * d ∧ HasDerivAt (legRadius k l top y) d t := by
  set m := 4 * y - 2 with hm
  have hk := h.pos t
  have hS : 0 < (m * l t) ^ 2 + k t ^ 2 := by positivity
  have dk := ((h.contDiff_fst.differentiable (by simp)) t).hasDerivAt
  have dl := ((h.contDiff_snd.differentiable (by simp)) t).hasDerivAt
  set S := √((m * l t) ^ 2 + k t ^ 2) with hS'
  have hS0 : 0 < S := Real.sqrt_pos.2 hS
  have hS1 : S ^ 2 = (m * l t) ^ 2 + k t ^ 2 := Real.sq_sqrt hS.le
  have h0 : HasDerivAt (fun t => (m * l t) ^ 2 + k t ^ 2)
      (2 * (m * l t) * (m * deriv l t) + 2 * k t * deriv k t) t := by
    simpa using ((dl.const_mul m).fun_pow 2).fun_add (dk.fun_pow 2)
  have h1 : HasDerivAt (fun t => √((m * l t) ^ 2 + k t ^ 2))
      ((m * l t * (m * deriv l t) + k t * deriv k t) / S) t := by
    refine (h0.sqrt hS.ne').congr_deriv ?_
    rw [← hS']
    field_simp
  have h2 : HasDerivAt (legRadius k l top y) ((√(m ^ 2 + 1) * (outward top *
      (deriv l t * k t + l t * deriv k t)) * S - √(m ^ 2 + 1) * (outward top * (l t * k t)) *
        ((m * l t * (m * deriv l t) + k t * deriv k t) / S)) / S ^ 2) t :=
    (((dl.fun_mul dk).const_mul (outward top)).const_mul (√(m ^ 2 + 1))).fun_div h1 hS0.ne'
  have h3 : 0 ≤ l t ^ 3 * deriv k t := by
    have := mul_nonneg (sq_nonneg (l t)) (h.deriv_mul_nonneg t)
    linarith
  have h4 : 0 < deriv l t * k t ^ 3 := mul_pos (h.deriv_pos t) (pow_pos hk 3)
  refine ⟨√(m ^ 2 + 1) * (outward top * ((deriv l t * k t ^ 3 + m ^ 2 * (l t ^ 3 * deriv k t)) /
    S ^ 3)), ?_, h2.congr_deriv ?_⟩
  · have h5 : 0 < √(m ^ 2 + 1) * ((deriv l t * k t ^ 3 + m ^ 2 * (l t ^ 3 * deriv k t)) /
        S ^ 3) := by positivity
    refine h5.trans_eq ?_
    linear_combination (-√(m ^ 2 + 1) * ((deriv l t * k t ^ 3 + m ^ 2 * (l t ^ 3 * deriv k t)) /
      S ^ 3)) * outward_mul_self top
  · field_simp
    linear_combination outward top * (deriv l t * k t + l t * deriv k t) * hS1

/-! ### Figures -/

variable {C : Type u₀} [Category.{v₀} C]

/-- The figure of the points at the distances `I` from the point `p`, in units of length `r`, on the
ray in the direction `d`: a ribbon of colour `X` with framing towards the viewer, which leads away
from `p` for `σ > 0` and towards it for `σ < 0`. -/
def rayFigure (h : ℝ) (p : Space) (r : ℝ) (d : Space) (I : Set ℝ) (σ : ℝ) (X : C) : Figure C :=
  ({z | ∃ ρ ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (toCube h (p + (r * ρ) • d), (a * σ) • fderiv ℝ (toCube h) (p + (r * ρ) • d) d,
      b • fderiv ℝ (toCube h) (p + (r * ρ) • d) (EuclideanSpace.single 1 (-1)) +
        e • fderiv ℝ (toCube h) (p + (r * ρ) • d) d, X)}, ∅)

/-- In the plane of the picture the first coordinate of the chart runs towards the viewer. -/
theorem hasDerivAt_coneChart (k l : ℝ → ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun s => coneChart k l (s, q)) ((4 * k q.2 * (boxLength (1 / 2, q))⁻¹) •
      EuclideanSpace.single (1 : Fin 3) (-1 : ℝ)) (1 / 2) := by
  have h1 := hasDerivAt_inv_boxLength (1 / 2, q)
  have h2 : HasDerivAt (fun s : ℝ => (!₂[k q.2 * (4 * q.1 - 2), 2 * k q.2, l q.2] : Space) +
      s • !₂[0, -4 * k q.2, 0]) ((1 : ℝ) • !₂[0, -4 * k q.2, 0]) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).smul_const _).const_add _
  have h3 : (fun s => coneChart k l (s, q)) = fun s => (boxLength (s, q))⁻¹ •
      ((!₂[k q.2 * (4 * q.1 - 2), 2 * k q.2, l q.2] : Space) + s • !₂[0, -4 * k q.2, 0]) := by
    funext s
    rw [coneChart]
    congr 1
    ext i
    fin_cases i
    · show k q.2 * (4 * q.1 - 2) = k q.2 * (4 * q.1 - 2) + s * 0
      ring
    · show k q.2 * (2 - 4 * s) = 2 * k q.2 + s * (-4 * k q.2)
      ring
    · show l q.2 = l q.2 + s * 0
      ring
  rw [h3]
  refine (h1.fun_smul h2).congr_deriv ?_
  rw [show -(4 * (4 * (1 / 2 : ℝ) - 2)) = 0 by norm_num, zero_mul, zero_smul, add_zero, one_smul]
  ext i
  fin_cases i <;> simp
  ring

/-- The points of a leg depend on the height in a differentiable way. -/
theorem IsConeProfile.differentiable_rayPoint (h : IsConeProfile k l) (top : Bool) (y : ℝ) :
    Differentiable ℝ (rayPoint k l top y) := by
  have h1 : ContDiff ℝ ∞ (radiusRatio k l top) :=
    (contDiff_const.mul h.contDiff_snd).div h.contDiff_fst fun t => (h.pos t).ne'
  exact (contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul h1)).prodMk
    contDiff_id)).differentiable (n := ∞) (by simp)

/-- **The legs are radial.** -/
theorem IsConeProfile.map_rayPoint (hkl : IsConeProfile k l) (h : ℝ) (p : Space) {r : ℝ}
    (hr : 0 < r) (I : Set ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn I (rayPoint k l top y) (fun _ => (1, 0, 0)) σ X).map (footCube h p r k l) =
      rayFigure h p r (boxDirection top (1 / 2, y)) (legRadius k l top y '' I)
        (outward top * σ) X := by
  have hγ := hkl.differentiable_rayPoint top y
  have hΦ := (hkl.contDiff_footCube h p r).differentiable (by simp)
  have hT : Differentiable ℝ (toCube h) := (contDiff_toCube h).differentiable (by simp)
  set d := boxDirection top (1 / 2, y)
  have hcomp : footCube h p r k l ∘ rayPoint k l top y =
      fun t => toCube h (p + (r * legRadius k l top y t) • d) := funext fun t => by
    rw [Function.comp_apply, footCube, coneChart_rayPoint (hkl.pos t), smul_smul]
  have hvel : ∀ t, ∃ c, 0 < outward top * c ∧ deriv (footCube h p r k l ∘ rayPoint k l top y) t =
      c • fderiv ℝ (toCube h) (p + (r * legRadius k l top y t) • d) d := fun t => by
    obtain ⟨c, hc, h1⟩ := hkl.hasDerivAt_legRadius top y t
    refine ⟨r * c, by rw [mul_left_comm]; exact mul_pos hr hc, ?_⟩
    have h2 := (hT (p + (r * legRadius k l top y t) • d)).hasFDerivAt.comp_hasDerivAt t
      (((h1.const_mul r).smul_const d).const_add p)
    rw [hcomp]
    exact h2.deriv.trans (map_smul _ _ _)
  have hframe : ∀ t, ∃ c > (0 : ℝ), fderiv ℝ (footCube h p r k l) (rayPoint k l top y t) (1, 0, 0) =
      c • fderiv ℝ (toCube h) (p + (r * legRadius k l top y t) • d)
        (EuclideanSpace.single 1 (-1)) := fun t => by
    have h1 := (hΦ (rayPoint k l top y t)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (s, (rayPoint k l top y t).2)) (1 / 2)
      ((hasDerivAt_id _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
    have h2 := (hT (p + r • coneChart k l (rayPoint k l top y t))).hasFDerivAt.comp_hasDerivAt
      (f := fun s => p + r • coneChart k l (s, (rayPoint k l top y t).2)) (1 / 2)
      (((hasDerivAt_coneChart k l (rayPoint k l top y t).2).const_smul r).const_add p)
    have h3 := h1.unique h2
    rw [map_smul, map_smul, smul_smul, coneChart_rayPoint (hkl.pos t), smul_smul] at h3
    exact ⟨_, mul_pos hr (mul_pos (mul_pos four_pos (hkl.pos t)) (inv_pos.2 (boxLength_pos _))), h3⟩
  rw [curveFigureOn_map hΦ hγ]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
    obtain ⟨c, hc, h1⟩ := hvel t
    obtain ⟨c', hc', h2⟩ := hframe t
    refine ⟨_, mem_image_of_mem _ ht, a * (outward top * c), mul_pos ha hc, b * c', mul_pos hb hc',
      e * c, ?_⟩
    beta_reduce
    rw [h1, h2, smul_smul, smul_smul, smul_smul, hcomp]
    congr 3
    linear_combination (-a * σ * c) * outward_mul_self top
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, e, rfl⟩
    obtain ⟨c, hc, h1⟩ := hvel t
    obtain ⟨c', hc', h2⟩ := hframe t
    have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
    refine ⟨t, ht, a / (outward top * c), div_pos ha hc, b / c', div_pos hb hc', e / c, ?_⟩
    beta_reduce
    rw [h1, h2, smul_smul, smul_smul, smul_smul, hcomp, div_mul_cancel₀ _ hc'.ne',
      div_mul_cancel₀ _ hc0]
    congr 3
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hc.ne']
    linear_combination (a * σ * c) * outward_mul_self top

/-- The distance from the centre where the leg is vertical in the chart. -/
theorem legRadius_eq {t : ℝ} (hk : 0 < k t) (hy : y = 1 / 2 ∨ radiusRatio k l top t = 1) :
    legRadius k l top y t = outward top * l t := by
  have ho := outward_mul_self top
  rcases hy with rfl | hy
  · have h1 : √(((4 * (1 / 2) - 2) * l t) ^ 2 + k t ^ 2) = k t := by
      norm_num
      exact Real.sqrt_sq hk.le
    rw [legRadius, h1]
    norm_num
    field_simp
  · have h0 : outward top * l t = k t := (div_eq_one_iff_eq hk.ne').1 hy
    have h1 : √(((4 * y - 2) * l t) ^ 2 + k t ^ 2) = √((4 * y - 2) ^ 2 + 1) * k t := by
      nth_rw 2 [← Real.sqrt_sq hk.le]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      rw [← h0]
      linear_combination -(4 * y - 2) ^ 2 * l t ^ 2 * ho
    have h2 := Real.sqrt_pos.2 (show 0 < (4 * y - 2) ^ 2 + 1 by positivity)
    rw [legRadius, h1]
    field_simp

/-- The leg above or below the coupon begins at the coupon, and ends at the radius that belongs to
the top or the bottom of the cube if it is vertical there. -/
theorem IsCouponProfile.image_legRadius {c u v : ℝ} (h : IsCouponProfile c u v k l)
    (hy : y = 1 / 2 ∨ radiusRatio k l top (level top) = 1) :
    legRadius k l top y '' Icc (if top then v else 0) (if top then 1 else u) =
      Icc c (outward top * l (level top)) := by
  have h1 : ContinuousOn (legRadius k l top y) univ := fun t _ => by
    obtain ⟨d, -, h2⟩ := h.hasDerivAt_legRadius top y t
    exact h2.continuousAt.continuousWithinAt
  have h2 : ∀ t, 0 < outward top * deriv (legRadius k l top y) t := fun t => by
    obtain ⟨d, h2, h3⟩ := h.hasDerivAt_legRadius top y t
    rwa [h3.deriv]
  have h3 := legRadius_eq (h.pos _) hy
  have h4 := legRadius_eq (y := y) (h.pos _) (Or.inr (h.radiusRatio_base top))
  cases top
  · have h5 : StrictAnti (legRadius k l false y) := strictAnti_of_deriv_neg fun t => by
      simpa [outward] using h2 t
    simp only [Bool.false_eq_true, if_false, outward, level] at h3 h4 ⊢
    rw [ContinuousOn.image_Icc_of_antitoneOn h.zero_lt.le (h1.mono (subset_univ _))
      (h5.antitone.antitoneOn _), h3, h4, h.snd_eq_left]
    norm_num
  · have h5 : StrictMono (legRadius k l true y) := strictMono_of_deriv_pos fun t => by
      simpa [outward] using h2 t
    simp only [if_true, outward, level] at h3 h4 ⊢
    rw [ContinuousOn.image_Icc_of_monotoneOn h.lt_one.le (h1.mono (subset_univ _))
      (h5.monotone.monotoneOn _), h3, h4, h.snd_eq_right]
    norm_num

omit [Category.{v₀} C] in
/-- The image of the coupon. -/
theorem IsCouponProfile.footCube_square {c u v : ℝ} (h : IsCouponProfile c u v k l) (H : ℝ)
    (p : Space) (r : ℝ) {X Y : FreeMonoidalCategory (C × Bool)} (z : RibbonDiagramB.Leg X Y → ℝ)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    footCube H p r k l ((footStage k l u v z 0).square q) =
      toCube H (p + r • couponSquare c false q) := by
  have h0 := h.lt
  have hcos : 0 < Real.cos (angle q.1) := cos_angle_pos hq.1
  set x := (footStage k l u v z 0).square q with hx
  have e1 : x = (1 / 2, 1 / 2 + Real.tan (angle q.1) / 4, u + q.2 * (v - u)) := by
    rw [hx, PlaneCoupon.square]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [footStage, slope_eq (sq_lt_of_mem hq.1).le]
      ring
    · simp only [footStage]
      ring
  have e2 : (boxLength x)⁻¹ = Real.cos (angle q.1) := by
    rw [← Real.inv_sqrt_one_add_tan_sq hcos, boxLength, e1]
    congr 2
    ring
  have hmem : u + q.2 * (v - u) ∈ Icc u v := by
    obtain ⟨h1, h2⟩ := hq.2
    constructor <;> nlinarith
  have e3 : k x.2.2 = c := by
    rw [e1]
    exact h.fst_eq _ hmem
  have e4 : l x.2.2 = c * (2 * q.2 - 1) := by
    rw [e1]
    refine mul_right_cancel₀ (sub_pos.2 h0).ne' ((h.snd_eq _ hmem).trans ?_)
    ring
  rw [footCube]
  congr 3
  ext i
  fin_cases i
  · show (boxLength x)⁻¹ * (k x.2.2 * (4 * x.2.1 - 2)) = c * Real.sin (angle q.1)
    rw [e2, e3, e1, ← Real.tan_mul_cos hcos.ne']
    ring
  · show (boxLength x)⁻¹ * (k x.2.2 * (2 - 4 * x.1)) = 0
    rw [e1]
    norm_num
  · show (boxLength x)⁻¹ * l x.2.2 = (2 * q.2 - 1) * (c * Real.cos (angle q.1))
    rw [e2, e4]
    ring

end FurtherNotions.RelativeHandlebody

end
