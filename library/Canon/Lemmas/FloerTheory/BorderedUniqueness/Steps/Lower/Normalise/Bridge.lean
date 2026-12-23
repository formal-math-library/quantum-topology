/-
The path of the plane model of a slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.SlidePlane
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Squeeze
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The bridge between the two curves of a slide

Near the crossing `r₁` of `Y ^ 2 = a X` with the axis the curves `Y ^ 2 = a (X - c y)` are
translates of it, and near the nearest point of the circle the circles of squared radius
`r ^ 2 + κ * arctan t` are its levels.  In coordinates `(x, y)` with `Y = - K y * sin x` and `X` a
mean of the abscissae of the two kinds of level through the height `Y ^ 2`, the first kind is read
at `y` and the second at `1 - y`, so that one rectangle runs from the one to the other.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.IsBridge`: the constants of a bridge.
* `FloerTheory.BorderedUniqueness.Lower.bridge`: the map of the rectangle.
* `FloerTheory.BorderedUniqueness.Lower.planeSumSet`: the band sum along it.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsSlidePlane.eventually_exists_isBridge`: bridges exist.
* `FloerTheory.BorderedUniqueness.Lower.IsBridge.signedArea_pos`: the map is positive.
-/

open Set Filter Complex
open scoped ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The radius of the level `1 - y` about the circle. -/
def bridgeRadius (r κ y : ℝ) : ℝ :=
  √(r ^ 2 + κ * Real.arctan (1 - y))

/-- The blend from the first end to the second. -/
def bridgeBlend (y : ℝ) : ℝ :=
  Real.smoothTransition (3 * y - 1)

/-- The abscissa at the height `√Z`. -/
def bridgeX (F : ℝ → ℝ) (c m r κ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - bridgeBlend p.2) * (F p.1 + c * p.2) +
    bridgeBlend p.2 * (m - √(r ^ 2 + κ * Real.arctan (1 - p.2) - p.1))

/-- The half width of the levels. -/
def bridgeScale (k r κ y : ℝ) : ℝ :=
  (1 - bridgeBlend y) * k + bridgeBlend y * bridgeRadius r κ y

/-- The map of the rectangle. -/
def bridge (F : ℝ → ℝ) (c m r κ k : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (bridgeX F c m r κ ((bridgeScale k r κ p.2 * Real.sin p.1) ^ 2, p.2),
    -(bridgeScale k r κ p.2 * Real.sin p.1))

/-- The band sum of width `ε` and height `η` along the bridge: the slid curve outside the
rectangle, the level `η` outside it and the two strands `x = ± g y`. -/
def planeSumSet (a F g : ℝ → ℝ) (c m r κ k ε η : ℝ) : Set ℂ :=
  ({z | z.im ^ 2 = a z.re} \ bridge F c m r κ k '' (Ioo (-ε) ε ×ˢ {0})) ∪
    (range (fun u => roundLevel m r κ (u, η)) \ bridge F c m r κ k '' (Ioo (-ε) ε ×ˢ {1 - η})) ∪
    ((fun y => bridge F c m r κ k (g y, y)) '' Icc 0 (1 - η) ∪
      (fun y => bridge F c m r κ k (-g y, y)) '' Icc 0 (1 - η))

/-- **The constants of a bridge**: `F` inverts the slid curve near its crossing, and the gap is
wide against the translates and the levels. -/
structure IsBridge (a F : ℝ → ℝ) (m r r₁ k κ c γ ζ : ℝ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The speed at the start is positive. -/
  speed_pos : 0 < k
  /-- The levels are apart. -/
  spread_pos : 0 < κ
  /-- They stay near the circle. -/
  spread_le : 2 * κ ≤ r ^ 2 / 4
  /-- They stay in the last eighth of the gap. -/
  ceiling : √(r ^ 2 + 2 * κ) ≤ r + c
  /-- The translation is an eighth of the gap. -/
  shift_pos : 0 < c
  /-- It is an eighth of the gap. -/
  gap : r₁ + 8 * c = m - r
  /-- The window at the crossing is open. -/
  window_pos : 0 < γ
  /-- It is narrow. -/
  window_le : γ ≤ c / 12
  /-- The range of heights is open. -/
  height_pos : 0 < ζ
  /-- It is low. -/
  height_le : ζ ≤ r ^ 2 / 4
  /-- The slid curve is smooth. -/
  contDiff_left : ContDiff ℝ ∞ a
  /-- It crosses at `r₁`. -/
  left_root : a r₁ = 0
  /-- It has no point further right. -/
  left_neg : ∀ X, r₁ < X → a X < 0
  /-- It crosses squarely in the window. -/
  left_deriv : ∀ X ∈ Ioo (r₁ - γ) (r₁ + γ), deriv a X < 0
  /-- The inverse is smooth. -/
  contDiffOn_inv : ContDiffOn ℝ ∞ F (Ioo (-ζ) ζ)
  /-- It is in the window. -/
  inv_mem : ∀ Z ∈ Ioo (-ζ) ζ, F Z ∈ Ioo (r₁ - γ) (r₁ + γ)
  /-- It inverts the curve. -/
  apply_inv : ∀ Z ∈ Ioo (-ζ) ζ, a (F Z) = Z

variable {a q F : ℝ → ℝ} {m r r₁ k κ c γ ζ : ℝ}

/-- The arctangent is above minus two and below two. -/
theorem abs_arctan_lt_two (t : ℝ) : |Real.arctan t| < 2 := by
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  rw [abs_lt]
  constructor <;> linarith [Real.pi_le_four]

/-- **Bridges exist** for every speed and every small spread of the levels. -/
theorem IsSlidePlane.eventually_exists_isBridge {O C : Set ℂ} (h : IsSlidePlane a q m r r₁ O C)
    (hk : 0 < k) : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ F c γ ζ, IsBridge a F m r r₁ k κ c γ ζ := by
  have hr := h.pos
  set c := (m - r - r₁) / 8 with hc_def
  have hc : 0 < c := by
    have := h.lt
    positivity
  have hda : Continuous (deriv a) := h.contDiff_left.continuous_deriv (by simp)
  obtain ⟨γ₀, hγ₀, hγd⟩ := Metric.mem_nhds_iff.1
    (hda.continuousAt.preimage_mem_nhds (Iio_mem_nhds h.left_deriv))
  set γ := min γ₀ (c / 12)
  have hγ : 0 < γ := lt_min hγ₀ (by positivity)
  have hdeq : HasDerivAt a (deriv a r₁) r₁ :=
    (h.contDiff_left.differentiable (by simp) r₁).hasDerivAt
  set e := (h.contDiff_left.contDiffAt (x := r₁)).toOpenPartialHomeomorph a
    (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv a r₁) h.left_deriv.ne))
    (by
      refine hdeq.hasFDerivAt.congr_fderiv ?_
      ext
      simp) (by simp) with he_def
  have hcoe : ⇑e = a := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have hsrc : r₁ ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have h0 : (0 : ℝ) ∈ e.target := by
    have h1 := e.map_source hsrc
    rwa [hcoe, h.left_root] at h1
  have hF0 : e.symm 0 = r₁ := by
    have h1 := e.left_inv hsrc
    rwa [hcoe, h.left_root] at h1
  have hW : e.target ∩ e.symm ⁻¹' Ioo (r₁ - γ) (r₁ + γ) ∈ 𝓝 (0 : ℝ) :=
    inter_mem (e.open_target.mem_nhds h0) ((e.continuousAt_symm h0).preimage_mem_nhds
      (by rw [hF0]; exact Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨ζ₀, hζ₀, hζW⟩ := Metric.mem_nhds_iff.1 hW
  have hW' : ∀ Z ∈ Ioo (-(min ζ₀ (r ^ 2 / 4))) (min ζ₀ (r ^ 2 / 4)),
      Z ∈ e.target ∧ e.symm Z ∈ Ioo (r₁ - γ) (r₁ + γ) := fun Z hZ => hζW (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
    constructor <;> linarith [hZ.1, hZ.2, min_le_left ζ₀ (r ^ 2 / 4)])
  have hd : ∀ X ∈ Ioo (r₁ - γ) (r₁ + γ), deriv a X < 0 := fun X hX => hγd (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hX.1, hX.2, min_le_left γ₀ (c / 12)])
  have hsm : ContDiffOn ℝ ∞ e.symm (Ioo (-(min ζ₀ (r ^ 2 / 4))) (min ζ₀ (r ^ 2 / 4))) := fun Z hZ =>
    (e.contDiffAt_symm (hW' Z hZ).1
      (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv a (e.symm Z)) (hd _ (hW' Z hZ).2).ne))
      (by
        rw [hcoe]
        refine (h.contDiff_left.differentiable (by simp) _).hasDerivAt.hasFDerivAt.congr_fderiv ?_
        ext
        simp)
      (by rw [hcoe]; exact h.contDiff_left.contDiffAt)).contDiffWithinAt
  have hceil : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 2 * κ ≤ r ^ 2 / 4 ∧ √(r ^ 2 + 2 * κ) ≤ r + c := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).and
      (eventually_nhdsWithin_of_eventually_nhds ?_)
    · exact ((by fun_prop : Continuous fun κ : ℝ => 2 * κ).tendsto 0).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity))
    · exact ((by fun_prop : Continuous fun κ : ℝ => √(r ^ 2 + 2 * κ)).tendsto 0).eventually
        (eventually_le_nhds (by rw [mul_zero, add_zero, Real.sqrt_sq hr.le]; linarith))
  filter_upwards [hceil, self_mem_nhdsWithin] with κ hκ hκ0
  exact ⟨e.symm, c, γ, min ζ₀ (r ^ 2 / 4), hr, hk, hκ0, hκ.1, hκ.2, hc, by ring, hγ,
    min_le_right _ _, lt_min hζ₀ (by positivity), min_le_right _ _, h.contDiff_left, h.left_root,
    h.left_neg, hd, hsm, fun Z hZ => (hW' Z hZ).2, fun Z hZ => by
      have h1 := e.right_inv (hW' Z hZ).1
      rwa [hcoe] at h1⟩

namespace IsBridge

variable (h : IsBridge a F m r r₁ k κ c γ ζ)
include h

/-- The slid curve decreases in the window. -/
theorem strictAntiOn : StrictAntiOn a (Ioo (r₁ - γ) (r₁ + γ)) :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _) h.contDiff_left.continuous.continuousOn
    (by rw [interior_Ioo]; exact h.left_deriv)

/-- In the window the inverse gives the abscissa back. -/
theorem inv_apply {X : ℝ} (hX : X ∈ Ioo (r₁ - γ) (r₁ + γ)) (hZ : a X ∈ Ioo (-ζ) ζ) :
    F (a X) = X :=
  h.strictAntiOn.injOn (h.inv_mem _ hZ) hX (h.apply_inv _ hZ)

/-- The inverse at zero is the crossing. -/
theorem inv_zero : F 0 = r₁ := by
  have := h.inv_apply (X := r₁) ⟨by linarith [h.window_pos], by linarith [h.window_pos]⟩
    (by simp [h.left_root, h.height_pos])
  rwa [h.left_root] at this

/-- The levels are near the circle. -/
theorem radius_sq (t : ℝ) :
    r ^ 2 + κ * Real.arctan t ∈ Icc (3 * r ^ 2 / 4) (r ^ 2 + 2 * κ) := by
  have h1 := abs_lt.1 (abs_arctan_lt_two t)
  have := h.spread_le
  have := h.spread_pos
  constructor <;> nlinarith

/-- The radius of a level. -/
theorem bridgeRadius_mem (y : ℝ) : bridgeRadius r κ y ∈ Icc (r / 2) (r + c) := by
  have hy := h.radius_sq (1 - y)
  refine ⟨(Real.le_sqrt (by linarith [h.radius_pos]) (by nlinarith [hy.1])).2
    (by nlinarith [hy.1, sq_nonneg r]), ?_⟩
  exact (Real.sqrt_le_sqrt hy.2).trans h.ceiling

/-- The half width is bounded on both sides. -/
theorem bridgeScale_mem (y : ℝ) :
    bridgeScale k r κ y ∈ Icc (min k (r / 2)) (max k (r + c)) := by
  have hy := h.bridgeRadius_mem y
  have h0 : 0 ≤ bridgeBlend y := Real.smoothTransition.nonneg _
  have h1 : bridgeBlend y ≤ 1 := Real.smoothTransition.le_one _
  rw [bridgeScale]
  constructor
  · nlinarith [min_le_left k (r / 2), min_le_right k (r / 2), hy.1]
  · nlinarith [le_max_left k (r + c), le_max_right k (r + c), hy.2]

/-- The half width is positive. -/
theorem bridgeScale_pos (y : ℝ) : 0 < bridgeScale k r κ y :=
  lt_of_lt_of_le (lt_min h.speed_pos (half_pos h.radius_pos)) (h.bridgeScale_mem y).1

omit h in
/-- Up to one third the blend is the first end. -/
theorem blend_eq_zero {y : ℝ} (hy : y ≤ 1 / 3) : bridgeBlend y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

omit h in
/-- From two thirds on it is the second end. -/
theorem blend_eq_one {y : ℝ} (hy : 2 / 3 ≤ y) : bridgeBlend y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The abscissa is smooth. -/
theorem contDiffOn_bridgeX : ContDiffOn ℝ ∞ (bridgeX F c m r κ) (Ioo (-ζ) ζ ×ˢ univ) := by
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => bridgeBlend p.2 :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  refine ((contDiff_const.sub hb).contDiffOn.mul ((h.contDiffOn_inv.comp contDiff_fst.contDiffOn
    fun p hp => hp.1).add (contDiff_const.mul contDiff_snd).contDiffOn)).add
    (hb.contDiffOn.mul (contDiffOn_const.sub (ContDiffOn.sqrt ?_ fun p hp => ?_)))
  · exact ((contDiff_const.add (contDiff_const.mul
      (Real.contDiff_arctan.comp (contDiff_const.sub contDiff_snd)))).sub contDiff_fst).contDiffOn
  · have h1 := (h.radius_sq (1 - p.2)).1
    have h2 := hp.1.2
    have h3 := h.height_le
    have h4 := sq_pos_of_pos h.radius_pos
    exact (ne_of_gt (by linarith))

omit h in
/-- The half width is smooth. -/
theorem contDiff_bridgeScale (hr : ∀ t, 0 < r ^ 2 + κ * Real.arctan t) :
    ContDiff ℝ ∞ (bridgeScale k r κ) := by
  have hb : ContDiff ℝ ∞ bridgeBlend :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub hb).mul contDiff_const).add (hb.mul
    ((contDiff_const.add (contDiff_const.mul
      (Real.contDiff_arctan.comp (contDiff_const.sub contDiff_id)))).sqrt fun y => (hr _).ne'))

/-- **The abscissa increases along the rectangle.** -/
theorem exists_hasDerivAt_bridgeX {Z : ℝ} (hZ : Z ∈ Ico 0 ζ) (y : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun y => bridgeX F c m r κ (Z, y)) d y := by
  have hZ' : Z ∈ Ioo (-ζ) ζ := ⟨lt_of_lt_of_le (neg_lt_zero.2 h.height_pos) hZ.1, hZ.2⟩
  have hpos : 0 < r ^ 2 + κ * Real.arctan (1 - y) - Z := by
    linarith [(h.radius_sq (1 - y)).1, hZ.2, h.height_le, sq_pos_of_pos h.radius_pos]
  have hB := (((((hasDerivAt_id y).const_sub 1).arctan).const_mul κ).const_add
    (r ^ 2)).sub_const Z
  have hB' := (hB.sqrt hpos.ne').const_sub m
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hb : HasDerivAt bridgeBlend (deriv Real.smoothTransition (3 * y - 1) * 3) y := by
    exact (((hσ.differentiable (by simp) (3 * y - 1)).hasDerivAt).comp y
      (((hasDerivAt_id y).const_mul 3).sub_const 1)).congr_deriv (by simp)
  have hmain := ((hb.const_sub 1).mul (((hasDerivAt_id y).const_mul c).const_add (F Z))).add
    (hb.mul hB')
  refine ⟨_, ?_, hmain⟩
  set B := κ * (1 / (1 + (1 - y) ^ 2) * -1) / (2 * √(r ^ 2 + κ * Real.arctan (1 - y) - Z))
  have hBneg : B < 0 := by
    refine div_neg_of_neg_of_pos ?_ (mul_pos two_pos (Real.sqrt_pos.2 hpos))
    have hsq : 0 < 1 / (1 + (1 - y) ^ 2) := by positivity
    nlinarith [h.spread_pos]
  have h0 : 0 ≤ bridgeBlend y := Real.smoothTransition.nonneg _
  have h1 : bridgeBlend y ≤ 1 := Real.smoothTransition.le_one _
  have hd0 : 0 ≤ deriv Real.smoothTransition (3 * y - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  -- where the blend moves the second abscissa is the greater
  have hmove : 0 ≤ deriv Real.smoothTransition (3 * y - 1) * 3 *
      (m - √(r ^ 2 + κ * Real.arctan (1 - y) - Z) - (F Z + c * y)) := by
    rcases eq_or_lt_of_le hd0 with hz | hz
    · simp [← hz]
    · have hy : 0 < 3 * y - 1 ∧ 3 * y - 1 < 1 := by
        by_contra hc
        rw [not_and_or, not_lt, not_lt] at hc
        exact hz.ne' (deriv_smoothTransition_eq_zero hc)
      refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
      have h2 : √(r ^ 2 + κ * Real.arctan (1 - y) - Z) ≤ r + c :=
        (Real.sqrt_le_sqrt (by linarith [(h.radius_sq (1 - y)).2, hZ.1])).trans h.ceiling
      nlinarith [(h.inv_mem Z hZ').2, h.window_le, h.shift_pos, h.gap]
  have hA : 0 < (1 - bridgeBlend y) * c + bridgeBlend y * -B := by
    rcases h1.eq_or_lt with h1' | h1'
    · rw [h1']; linarith
    · nlinarith [h.shift_pos]
  simp only [id_eq]
  linarith

/-- The abscissa is strictly increasing along the rectangle. -/
theorem strictMono_bridgeX {Z : ℝ} (hZ : Z ∈ Ico 0 ζ) :
    StrictMono fun y => bridgeX F c m r κ (Z, y) := by
  refine strictMono_of_deriv_pos fun y => ?_
  obtain ⟨d, hd, hD⟩ := h.exists_hasDerivAt_bridgeX hZ y
  rwa [hD.deriv]

omit h in
/-- At the start the abscissa is a translate of the slid curve. -/
theorem bridgeX_of_le (Z : ℝ) {y : ℝ} (hy : y ≤ 1 / 3) :
    bridgeX F c m r κ (Z, y) = F Z + c * y := by
  simp [bridgeX, blend_eq_zero hy]

omit h in
/-- At the end it is on a level about the circle. -/
theorem bridgeX_of_ge (Z : ℝ) {y : ℝ} (hy : 2 / 3 ≤ y) :
    bridgeX F c m r κ (Z, y) = m - √(r ^ 2 + κ * Real.arctan (1 - y) - Z) := by
  simp [bridgeX, blend_eq_one hy]

/-- A positive half width of the rectangle keeps the heights in range. -/
theorem exists_width : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x y : ℝ, |x| ≤ δ →
    (bridgeScale k r κ y * Real.sin x) ^ 2 < ζ := by
  set K := max k (r + c)
  have hK : 0 < K := lt_of_lt_of_le h.speed_pos (le_max_left _ _)
  refine ⟨min (1 / 2) (√ζ / (2 * K)), lt_min (by norm_num)
    (div_pos (Real.sqrt_pos.2 h.height_pos) (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num), fun x y hx => ?_⟩
  have h1 : |bridgeScale k r κ y * Real.sin x| ≤ √ζ / 2 := by
    rw [abs_mul, abs_of_pos (h.bridgeScale_pos y)]
    calc bridgeScale k r κ y * |Real.sin x| ≤ K * (√ζ / (2 * K)) :=
          mul_le_mul (h.bridgeScale_mem y).2
            (Real.abs_sin_le_abs.trans (hx.trans (min_le_right _ _))) (abs_nonneg _) hK.le
      _ = √ζ / 2 := by field_simp
  nlinarith [sq_abs (bridgeScale k r κ y * Real.sin x), Real.sq_sqrt h.height_pos.le,
    abs_nonneg (bridgeScale k r κ y * Real.sin x), h.height_pos, Real.sqrt_pos.2 h.height_pos]

variable {δ : ℝ} (hδ : δ < 1)
  (hwidth : ∀ x y : ℝ, |x| ≤ δ → (bridgeScale k r κ y * Real.sin x) ^ 2 < ζ)
include hδ hwidth

omit h hδ in
/-- The heights of the rectangle are in range. -/
theorem height_mem {p : ℝ × ℝ} (hp : |p.1| ≤ δ) :
    (bridgeScale k r κ p.2 * Real.sin p.1) ^ 2 ∈ Ico 0 ζ :=
  ⟨sq_nonneg _, hwidth _ _ hp⟩

omit hδ in
/-- The map is smooth on the strip. -/
theorem contDiffAt_bridge {p : ℝ × ℝ} (hp : |p.1| ≤ δ) :
    ContDiffAt ℝ ∞ (bridge F c m r κ k) p := by
  have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => bridgeScale k r κ p.2 * Real.sin p.1 :=
    ((contDiff_bridgeScale fun t => lt_of_lt_of_le
      (by linarith [sq_pos_of_pos h.radius_pos]) (h.radius_sq t).1).comp contDiff_snd).mul
      (Real.contDiff_sin.comp contDiff_fst)
  have hX := (h.contDiffOn_bridgeX.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show ((bridgeScale k r κ p.2 * Real.sin p.1) ^ 2, p.2) ∈ Ioo (-ζ) ζ ×ˢ univ from
      ⟨⟨lt_of_lt_of_le (neg_lt_zero.2 h.height_pos) (sq_nonneg _), hwidth _ _ hp⟩, trivial⟩))).comp
    (f := fun q : ℝ × ℝ => ((bridgeScale k r κ q.2 * Real.sin q.1) ^ 2, q.2)) p
    ((hY.pow 2).prodMk contDiff_snd).contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p (hX.prodMk hY.contDiffAt.neg)

/-- The map is injective on the strip. -/
theorem injOn_bridge : InjOn (bridge F c m r κ k) {p | |p.1| ≤ δ} := by
  intro p hp q hq he
  have he' := Complex.equivRealProdCLM.symm.injective he
  simp only [Prod.mk.injEq, neg_inj] at he'
  have hy : p.2 = q.2 := by
    refine (h.strictMono_bridgeX (height_mem hwidth hp)).injective ?_
    simpa only [← he'.2] using he'.1
  have hs : Real.sin p.1 = Real.sin q.1 := by
    have h2 := he'.2
    rw [hy] at h2
    exact mul_left_cancel₀ (h.bridgeScale_pos q.2).ne' h2
  have hI : ∀ {x : ℝ}, |x| ≤ δ → x ∈ Icc (-(π / 2)) (π / 2) := fun hx => by
    have := abs_le.1 hx
    constructor <;> linarith [Real.two_le_pi]
  exact Prod.ext (Real.injOn_sin (hI hp) (hI hq) hs) hy

/-- **The map is positive.** -/
theorem signedArea_pos {p : ℝ × ℝ} (hp : |p.1| ≤ δ) :
    0 < (fderiv ℝ (bridge F c m r κ k) p (1, 0)).re * (fderiv ℝ (bridge F c m r κ k) p (0, 1)).im -
      (fderiv ℝ (bridge F c m r κ k) p (1, 0)).im * (fderiv ℝ (bridge F c m r κ k) p (0, 1)).re := by
  have hK : ContDiff ℝ ∞ (bridgeScale k r κ) := contDiff_bridgeScale fun t => lt_of_lt_of_le
      (by linarith [sq_pos_of_pos h.radius_pos]) (h.radius_sq t).1
  set Y := bridgeScale k r κ p.2 * Real.sin p.1
  have hY2 : ((Y ^ 2, p.2) : ℝ × ℝ) ∈ Ioo (-ζ) ζ ×ˢ univ :=
    ⟨⟨lt_of_lt_of_le (neg_lt_zero.2 h.height_pos) (sq_nonneg _), hwidth _ _ hp⟩, trivial⟩
  set L := fderiv ℝ (bridgeX F c m r κ) (Y ^ 2, p.2)
  have hL : HasFDerivAt (bridgeX F c m r κ) L (Y ^ 2, p.2) :=
    ((h.contDiffOn_bridgeX.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hY2)).differentiableAt
      (by simp)).hasFDerivAt
  -- the slice along the rectangle
  obtain ⟨d, hd, hD⟩ := h.exists_hasDerivAt_bridgeX (height_mem hwidth hp) p.2
  have hL01 : L (0, 1) = d :=
    (hL.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 (Y ^ 2)) (hasDerivAt_id p.2))).unique hD
  have hKd := (hK.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hS := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hYd := hKd.mul hS
  have hX := hL.comp (f := fun q : ℝ × ℝ =>
    ((bridgeScale k r κ q.2 * Real.sin q.1) ^ 2, q.2)) p
    ((hYd.pow 2).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  have hb := Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hX.prodMk hYd.neg)
  have hb' : fderiv ℝ (bridge F c m r κ k) p = _ := hb.fderiv
  rw [hb']
  have hcos : 0 < Real.cos p.1 := Real.cos_pos_of_mem_Ioo (by
    have := abs_le.1 hp
    constructor <;> linarith [Real.two_le_pi])
  obtain ⟨l, hl⟩ : ∃ l, ∀ s t : ℝ, L (s, t) = s * l + t * d := ⟨L (1, 0), fun s t => by
    rw [show ((s, t) : ℝ × ℝ) = s • (1, 0) + t • (0, 1) from Prod.ext (by simp) (by simp), map_add,
      map_smul, map_smul, hL01, smul_eq_mul, smul_eq_mul]⟩
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.prod_apply, Complex.equivRealProdCLM_symm_apply_re,
    Complex.equivRealProdCLM_symm_apply_im, _root_.neg_apply,
    _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, hl]
  have hKpos := h.bridgeScale_pos p.2
  nlinarith [mul_pos (mul_pos hKpos hcos) hd]

end IsBridge

end FloerTheory.BorderedUniqueness.Lower

end
