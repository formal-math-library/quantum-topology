/-
The band sum of the plane model as a level curve.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Bridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The band sum as a level curve

The band sum along a bridge is the zero set of `Y ^ 2 - f X` for a smooth function `f`: the slid
curve up to the end of the rectangle, a low constant across the gap and the level of the circle
from the other end on.  The strands are the graphs over the two halves, and the height along the
bridge determines the abscissa.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBridge.eventually_exists_bandSum`: the function.
-/

open Set Filter Function Complex
open scoped ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- A function with compact graph over a set is continuous on it. -/
theorem continuousOn_of_isCompact_graph {g : ℝ → ℝ} {s : Set ℝ}
    (h : IsCompact ((fun x => (x, g x)) '' s)) : ContinuousOn g s := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  refine ⟨Prod.fst '' ((fun x => (x, g x)) '' s ∩ univ ×ˢ t),
    ((h.inter_right (isClosed_univ.prod ht)).image continuous_fst).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨⟨(x, g x), ⟨⟨x, hs, rfl⟩, trivial, hx⟩, rfl⟩, hs⟩
  · rintro ⟨⟨_, ⟨⟨u, hu, rfl⟩, -, hut⟩, rfl⟩, hs⟩
    exact ⟨hut, hs⟩

/-- The point set of a level about the circle. -/
theorem mem_range_roundLevel {m r κ η : ℝ} (hpos : 0 < r ^ 2 + κ * Real.arctan η) {z : ℂ} :
    z ∈ range (fun u => roundLevel m r κ (u, η)) ↔
      z.im ^ 2 = r ^ 2 + κ * Real.arctan η - (z.re - m) ^ 2 := by
  set ρ := √(r ^ 2 + κ * Real.arctan η)
  have hρ : 0 < ρ := Real.sqrt_pos.2 hpos
  have hsq : ρ ^ 2 = r ^ 2 + κ * Real.arctan η := Real.sq_sqrt hpos.le
  have hpt : ∀ u,
      roundLevel m r κ (u, η) = ⟨m + ρ * Real.cos u, -(ρ * Real.sin u)⟩ := fun u => by
    apply Complex.ext <;>
      simp [roundLevel, ρ, Complex.exp_re, Complex.exp_im]
  constructor
  · rintro ⟨u, rfl⟩
    simp only [hpt]
    rw [← hsq]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq u
  · intro hz
    set u := Complex.arg ⟨(z.re - m) / ρ, -z.im / ρ⟩
    have hn : ‖(⟨(z.re - m) / ρ, -z.im / ρ⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      field_simp
      linarith
    refine ⟨u, ?_⟩
    have h1 := Complex.norm_mul_cos_arg (⟨(z.re - m) / ρ, -z.im / ρ⟩ : ℂ)
    have h2 := Complex.norm_mul_sin_arg (⟨(z.re - m) / ρ, -z.im / ρ⟩ : ℂ)
    rw [hn, one_mul] at h1 h2
    show roundLevel m r κ (u, η) = z
    rw [hpt]
    apply Complex.ext
    · simp only [u, h1]
      field_simp
      ring
    · simp only [u, h2]
      field_simp

/-- The sizes of a band sum: small width and height against the bridge, a lower plateau and room
for the squeezing. -/
structure IsSumSize (F : ℝ → ℝ) (m r r₁ k κ c γ ζ ε η D e : ℝ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < ε
  /-- It is below one. -/
  width_lt : ε < 1
  /-- The height is positive. -/
  height_pos : 0 < η
  /-- It is below a quarter. -/
  height_lt : η < 1 / 4
  /-- The plateau is positive. -/
  plateau_pos : 0 < e
  /-- It is below both ends. -/
  plateau_lt : e < (min k (r / 2) * Real.sin ε) ^ 2
  /-- The heights at the ends are in range. -/
  top_lt : (max k (r + c) * Real.sin ε) ^ 2 < ζ
  /-- The squeezing room is positive. -/
  room_pos : 0 < D
  /-- It is within a twelfth of the gap. -/
  room_le : D ≤ c / 12
  /-- It is within the room before the level. -/
  room_level : √(r ^ 2 + κ * Real.arctan η) + D ≤
    √(r ^ 2 + κ * Real.arctan (1 / 4) - (max k (r + c) * Real.sin ε) ^ 2)
  /-- The left squeezing has small derivative. -/
  squeeze_left : ∀ X, F ((k * Real.sin ε) ^ 2) < X →
    deriv (squeeze (F ((k * Real.sin ε) ^ 2)) (F e - F ((k * Real.sin ε) ^ 2)) D) X < 1
  /-- The right squeezing has small derivative. -/
  squeeze_right : ∀ X, √(r ^ 2 + κ * Real.arctan η) * Real.cos ε - m < X →
    deriv (squeeze (√(r ^ 2 + κ * Real.arctan η) * Real.cos ε - m)
      (√(r ^ 2 + κ * Real.arctan η - e) - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) D) X < 1

/-- The squeezed abscissa on the side of the slid curve. -/
def sumLeft (F : ℝ → ℝ) (k ε D e X : ℝ) : ℝ :=
  squeeze (F ((k * Real.sin ε) ^ 2)) (F e - F ((k * Real.sin ε) ^ 2)) D X

/-- The squeezed abscissa on the side of the circle. -/
def sumRight (m r κ ε η D e X : ℝ) : ℝ :=
  -squeeze (√(r ^ 2 + κ * Real.arctan η) * Real.cos ε - m)
    (√(r ^ 2 + κ * Real.arctan η - e) - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) D (-X)

/-- The function of the band sum. -/
def sumLevel (a F : ℝ → ℝ) (m r r₁ k κ c ε η D e X : ℝ) : ℝ :=
  if X ≤ r₁ + 4 * c then a (sumLeft F k ε D e X)
  else r ^ 2 + κ * Real.arctan η - (sumRight m r κ ε η D e X - m) ^ 2

/-- The squeezed abscissa on the side of the slid curve is smooth. -/
theorem contDiff_sumLeft {F : ℝ → ℝ} {k ε D e : ℝ} : ContDiff ℝ ∞ (sumLeft F k ε D e) :=
  contDiff_squeeze

/-- The squeezed abscissa on the side of the circle is smooth. -/
theorem contDiff_sumRight {m r κ ε η D e : ℝ} : ContDiff ℝ ∞ (sumRight m r κ ε η D e) :=
  (contDiff_squeeze.comp contDiff_neg).neg

namespace IsSumSize

variable {F : ℝ → ℝ} {m r r₁ k κ c γ ζ ε η D e : ℝ}
  (hs : IsSumSize F m r r₁ k κ c γ ζ ε η D e)
include hs

/-- The sine of the width is positive. -/
theorem sin_pos : 0 < Real.sin ε :=
  Real.sin_pos_of_pos_of_lt_pi hs.width_pos (by linarith [hs.width_lt, Real.two_le_pi])

/-- The cosine of the width is positive. -/
theorem cos_pos : 0 < Real.cos ε :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.width_pos, Real.two_le_pi],
    by linarith [hs.width_lt, Real.two_le_pi]⟩

/-- At the slid curve the lag grows. -/
theorem strictMonoOn_lag : StrictMonoOn (fun X => X - sumLeft F k ε D e X)
    (Ici (F ((k * Real.sin ε) ^ 2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_id.sub contDiff_squeeze.continuous).continuousOn fun X hX => ?_
  rw [interior_Ici] at hX
  have hd := ((contDiff_squeeze (x₀ := F ((k * Real.sin ε) ^ 2))
    (w := F e - F ((k * Real.sin ε) ^ 2)) (D := D)).differentiable (by simp) X).hasDerivAt
  have hd' : HasDerivAt (fun X => X - sumLeft F k ε D e X) _ X := (hasDerivAt_id X).sub hd
  rw [hd'.deriv]
  linarith [hs.squeeze_left X hX]

end IsSumSize

namespace IsBridge

variable {a F : ℝ → ℝ} {m r r₁ k κ c γ ζ ε η D e : ℝ} (h : IsBridge a F m r r₁ k κ c γ ζ)
include h

/-- A lower height is met further right. -/
theorem inv_lt {Z Z' : ℝ} (hZ : Z ∈ Ioo (-ζ) ζ) (hZ' : Z' ∈ Ioo (-ζ) ζ) (hlt : Z < Z') :
    F Z' < F Z := by
  rw [← h.strictAntiOn.lt_iff_gt (h.inv_mem Z hZ) (h.inv_mem Z' hZ'), h.apply_inv Z hZ,
    h.apply_inv Z' hZ']
  exact hlt

variable (hs : IsSumSize F m r r₁ k κ c γ ζ ε η D e)
include hs

/-- The height of a width along the bridge is in range and above the plateau. -/
theorem scale_sq_mem (y : ℝ) :
    (bridgeScale k r κ y * Real.sin ε) ^ 2 ∈ Ioc e ((max k (r + c) * Real.sin ε) ^ 2) := by
  have hy := h.bridgeScale_mem y
  have hsin := (hs.sin_pos).le
  have h0 : 0 ≤ min k (r / 2) * Real.sin ε :=
    mul_nonneg (le_min h.speed_pos.le (by linarith [h.radius_pos])) hsin
  exact ⟨hs.plateau_lt.trans_le (pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right hy.1 hsin) 2),
    pow_le_pow_left₀ (mul_nonneg (h.bridgeScale_pos y).le hsin)
      (mul_le_mul_of_nonneg_right hy.2 hsin) 2⟩

/-- The height at the start is above the plateau and in range. -/
theorem left_mem : (k * Real.sin ε) ^ 2 ∈ Ioo e ζ := by
  have := h.scale_sq_mem hs 0
  rw [bridgeScale, IsBridge.blend_eq_zero (by norm_num)] at this
  simp only [sub_zero, one_mul, zero_mul, add_zero] at this
  exact ⟨this.1, this.2.trans_lt hs.top_lt⟩

/-- The two ends of the squeezing at the slid curve are in the window and in order. -/
theorem left_order : r₁ - γ < F ((k * Real.sin ε) ^ 2) ∧ F ((k * Real.sin ε) ^ 2) < F e ∧
    F e < r₁ := by
  have hl := h.left_mem hs
  have he : e ∈ Ioo (-ζ) ζ :=
    ⟨by linarith [h.height_pos, hs.plateau_pos], hl.1.trans hl.2⟩
  have hl' : (k * Real.sin ε) ^ 2 ∈ Ioo (-ζ) ζ :=
    ⟨by linarith [he.1, hl.1], hl.2⟩
  exact ⟨(h.inv_mem _ hl').1, h.inv_lt he hl' hl.1,
    h.inv_zero ▸ h.inv_lt ⟨by linarith [h.height_pos], h.height_pos⟩ he hs.plateau_pos⟩

/-- The level of height `η`: its radius, the end of the rectangle and the end of the squeezing. -/
theorem right_order : r ≤ √(r ^ 2 + κ * Real.arctan η) ∧ √(r ^ 2 + κ * Real.arctan η) ≤ r + c ∧
    √(r ^ 2 + κ * Real.arctan η) * Real.cos ε < √(r ^ 2 + κ * Real.arctan η - e) ∧
    √(r ^ 2 + κ * Real.arctan η - e) ≤ √(r ^ 2 + κ * Real.arctan η) ∧
    r / 2 * Real.sin ε ≤ √(r ^ 2 + κ * Real.arctan η) * Real.sin ε := by
  have hη : 0 ≤ Real.arctan η := Real.arctan_nonneg.2 hs.height_pos.le
  have hρ0 : r ≤ √(r ^ 2 + κ * Real.arctan η) :=
    (Real.le_sqrt h.radius_pos.le (by nlinarith [h.spread_pos])).2 (by nlinarith [h.spread_pos])
  have hsin := hs.sin_pos
  refine ⟨hρ0, (Real.sqrt_le_sqrt (h.radius_sq η).2).trans h.ceiling, ?_,
    Real.sqrt_le_sqrt (by linarith [hs.plateau_pos]),
    mul_le_mul_of_nonneg_right (by linarith [h.radius_pos]) hsin.le⟩
  refine Real.lt_sqrt_of_sq_lt ?_
  have h1 : e < (r / 2 * Real.sin ε) ^ 2 := hs.plateau_lt.trans_le (pow_le_pow_left₀
    (mul_nonneg (le_min h.speed_pos.le (by linarith [h.radius_pos])) hsin.le)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hsin.le) 2)
  have h2 : (r / 2 * Real.sin ε) ^ 2 ≤ (√(r ^ 2 + κ * Real.arctan η) * Real.sin ε) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith [h.radius_pos]) hsin.le)
      (mul_le_mul_of_nonneg_right (by linarith [h.radius_pos]) hsin.le) 2
  have h3 : (√(r ^ 2 + κ * Real.arctan η)) ^ 2 = r ^ 2 + κ * Real.arctan η :=
    Real.sq_sqrt (by linarith [(h.radius_sq η).1, sq_nonneg r])
  nlinarith [Real.sin_sq_add_cos_sq ε]

/-- The end of the rectangle at the circle. -/
theorem right_end_mem :
    m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε ∈ Ioo (r₁ + 7 * c - 1 / 2 * c) m := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.right_order hs
  have := h.gap
  have := h.shift_pos
  constructor
  · linarith
  · nlinarith [hs.cos_pos, h.radius_pos]

/-- Before the gap's middle the squeezed abscissa is in the window. -/
theorem sumLeft_mem {X : ℝ} (hX : F ((k * Real.sin ε) ^ 2) ≤ X) :
    sumLeft F k ε D e X ∈ Icc (F ((k * Real.sin ε) ^ 2)) (min X (F e)) := by
  obtain ⟨-, h2, -⟩ := h.left_order hs
  have := squeeze_mem (x₀ := F ((k * Real.sin ε) ^ 2)) (w := F e - F ((k * Real.sin ε) ^ 2))
    (sub_pos.2 h2) hs.room_pos hX
  rwa [add_sub_cancel] at this

/-- From the middle on the squeezed abscissa is between the point and the ends. -/
theorem sumRight_mem {X : ℝ} (hX : X ≤ m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) :
    sumRight m r κ ε η D e X ∈ Icc (max X (m - √(r ^ 2 + κ * Real.arctan η - e)))
      (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) := by
  obtain ⟨-, -, h3, -⟩ := h.right_order hs
  obtain ⟨ha, hb⟩ := squeeze_mem (x₀ := √(r ^ 2 + κ * Real.arctan η) * Real.cos ε - m)
    (sub_pos.2 h3) hs.room_pos (show _ ≤ -X by linarith)
  refine ⟨max_le ?_ ?_, ?_⟩ <;> unfold sumRight
  · linarith [hb.trans (min_le_left _ _)]
  · linarith [hb.trans (min_le_right _ _)]
  · linarith

/-- The function at the left end of the rectangle and before is the slid curve. -/
theorem sumLevel_of_le {X : ℝ} (hX : X ≤ F ((k * Real.sin ε) ^ 2)) :
    sumLevel a F m r r₁ k κ c ε η D e X = a X := by
  obtain ⟨-, h2, h3⟩ := h.left_order hs
  rw [sumLevel, if_pos (by linarith [h.shift_pos]), sumLeft,
    squeeze_of_le (sub_pos.2 h2) hs.room_pos hX]

/-- From the right end on it is the level. -/
theorem sumLevel_of_ge {X : ℝ} (hX : m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε ≤ X) :
    sumLevel a F m r r₁ k κ c ε η D e X = r ^ 2 + κ * Real.arctan η - (X - m) ^ 2 := by
  obtain ⟨-, -, h3, -⟩ := h.right_order hs
  rw [sumLevel, if_neg (by linarith [h.shift_pos, (h.right_end_mem hs).1]), sumRight,
    squeeze_of_le (sub_pos.2 h3) hs.room_pos (by linarith), neg_neg]

/-- In between it is the plateau. -/
theorem sumLevel_of_mem {X : ℝ} (h₁ : F e + D ≤ X)
    (h₂ : X ≤ m - √(r ^ 2 + κ * Real.arctan η - e) - D) :
    sumLevel a F m r r₁ k κ c ε η D e X = e := by
  obtain ⟨-, hl2, hl3⟩ := h.left_order hs
  obtain ⟨-, -, hr3, hr4, -⟩ := h.right_order hs
  have he : e ∈ Ioo (-ζ) ζ := ⟨by linarith [hs.plateau_pos, h.height_pos],
    (h.left_mem hs).1.trans (h.left_mem hs).2⟩
  unfold sumLevel
  split_ifs
  · rw [sumLeft, squeeze_of_ge (sub_pos.2 hl2) hs.room_pos (by linarith), add_sub_cancel,
      h.apply_inv e he]
  · have hpos : 0 ≤ r ^ 2 + κ * Real.arctan η - e := by
      linarith [(h.radius_sq η).1, he.2, h.height_le, sq_nonneg r]
    rw [sumRight, squeeze_of_ge (sub_pos.2 hr3) hs.room_pos (by linarith)]
    linear_combination Real.sq_sqrt hpos * (-1)

/-- The plateau reaches across the gap's middle. -/
theorem middle_mem : F e + D < r₁ + 4 * c ∧
    r₁ + 4 * c < m - √(r ^ 2 + κ * Real.arctan η - e) - D := by
  obtain ⟨-, -, h3⟩ := h.left_order hs
  obtain ⟨-, h2, -, h4, -⟩ := h.right_order hs
  have := h.gap
  have := h.shift_pos
  have := hs.room_le
  constructor <;> linarith

/-- The function is smooth. -/
theorem contDiff_sumLevel : ContDiff ℝ ∞ (sumLevel a F m r r₁ k κ c ε η D e) := by
  obtain ⟨hM₁, hM₂⟩ := h.middle_mem hs
  refine contDiff_iff_contDiffAt.2 fun X => ?_
  rcases lt_trichotomy X (r₁ + 4 * c) with hX | rfl | hX
  · refine ((h.contDiff_left.comp (contDiff_sumLeft (F := F) (k := k) (ε := ε) (D := D)
      (e := e))).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hX] with u hu
    rw [sumLevel, if_pos hu.le]
    rfl
  · refine (contDiff_const (c := e)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hM₁ hM₂] with u hu using h.sumLevel_of_mem hs hu.1.le hu.2.le
  · refine ((contDiff_const (c := r ^ 2 + κ * Real.arctan η)).sub (((contDiff_sumRight (m := m)
      (r := r) (κ := κ) (ε := ε) (η := η) (D := D) (e := e)).sub
        (contDiff_const (c := m))).pow 2)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hX] with u hu
    rw [sumLevel, if_neg (not_le.2 hu)]

/-- On the rectangle the function is between the plateau and the top, and above the curves. -/
theorem sumLevel_mem {X : ℝ} (hX : X ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) :
    sumLevel a F m r r₁ k κ c ε η D e X ∈ Icc e ((max k (r + c) * Real.sin ε) ^ 2) ∧
      a X ≤ sumLevel a F m r r₁ k κ c ε η D e X ∧
      r ^ 2 - (X - m) ^ 2 < sumLevel a F m r r₁ k κ c ε η D e X := by
  obtain ⟨hl1, hl2, hl3⟩ := h.left_order hs
  obtain ⟨hr1, hr2, hr3, hr4, -⟩ := h.right_order hs
  have hl := h.left_mem hs
  have he : e ∈ Ioo (-ζ) ζ := ⟨by linarith [hs.plateau_pos, h.height_pos], hl.1.trans hl.2⟩
  have hl' : (k * Real.sin ε) ^ 2 ∈ Ioo (-ζ) ζ := ⟨by linarith [he.1, hl.1], hl.2⟩
  have hk : (k * Real.sin ε) ^ 2 ≤ (max k (r + c) * Real.sin ε) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h.speed_pos.le (hs.sin_pos).le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs.sin_pos).le) 2
  have hgap := h.gap
  have hc := h.shift_pos
  have hcase : X ≤ r₁ + 4 * c ∨ r₁ + 4 * c < X := le_or_gt _ _
  rcases hcase with hXM | hXM
  · rw [sumLevel, if_pos hXM]
    obtain ⟨hτ1, hτ2⟩ := h.sumLeft_mem hs hX.1
    have hτe := hτ2.trans (min_le_right _ _)
    have hW : sumLeft F k ε D e X ∈ Ioo (r₁ - γ) (r₁ + γ) :=
      ⟨by linarith, by linarith [h.window_pos]⟩
    have hlo : e ≤ a (sumLeft F k ε D e X) := by
      have := h.strictAntiOn.antitoneOn hW (h.inv_mem e he) hτe
      rwa [h.apply_inv e he] at this
    refine ⟨⟨hlo, ?_⟩, ?_, ?_⟩
    · have := h.strictAntiOn.antitoneOn (h.inv_mem _ hl') hW hτ1
      rw [h.apply_inv _ hl'] at this
      linarith
    · rcases le_or_gt X r₁ with hXr | hXr
      · exact h.strictAntiOn.antitoneOn hW ⟨by linarith [hX.1], by linarith [h.window_pos]⟩
          (hτ2.trans (min_le_left _ _))
      · linarith [h.left_neg X hXr, hs.plateau_pos]
    · nlinarith [hs.plateau_pos, h.radius_pos]
  · rw [sumLevel, if_neg (not_le.2 hXM)]
    obtain ⟨hτ1, hτ2⟩ := h.sumRight_mem hs hX.2
    have hτa := (le_max_left _ _).trans hτ1
    have hτe := (le_max_right _ _).trans hτ1
    set ρ := √(r ^ 2 + κ * Real.arctan η)
    have hρ : ρ ^ 2 = r ^ 2 + κ * Real.arctan η :=
      Real.sq_sqrt (by linarith [(h.radius_sq η).1, sq_nonneg r])
    have hσ : √(r ^ 2 + κ * Real.arctan η - e) ^ 2 = r ^ 2 + κ * Real.arctan η - e :=
      Real.sq_sqrt (by linarith [(h.radius_sq η).1, he.2, h.height_le, sq_nonneg r])
    set τ := sumRight m r κ ε η D e X
    have hτm : 0 ≤ m - τ := by nlinarith [hs.cos_pos, h.radius_pos]
    have h1 : (m - τ) ^ 2 ≤ r ^ 2 + κ * Real.arctan η - e :=
      hσ ▸ pow_le_pow_left₀ hτm (by linarith) 2
    have h2 : (ρ * Real.cos ε) ^ 2 ≤ (m - τ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hs.cos_pos).le) (by linarith) 2
    have h3 : (ρ * Real.sin ε) ^ 2 ≤ (max k (r + c) * Real.sin ε) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hs.sin_pos).le)
        (mul_le_mul_of_nonneg_right (hr2.trans (le_max_right _ _)) (hs.sin_pos).le) 2
    have hsq : (τ - m) ^ 2 = (m - τ) ^ 2 := by ring
    refine ⟨⟨by linarith, by nlinarith [Real.sin_sq_add_cos_sq ε]⟩, ?_, ?_⟩
    · linarith [h.left_neg X (by linarith), hs.plateau_pos]
    · have hη : 0 < κ * Real.arctan η :=
        mul_pos h.spread_pos (Real.arctan_pos.2 hs.height_pos)
      have := pow_le_pow_left₀ hτm (show m - τ ≤ m - X by linarith) 2
      nlinarith

/-- A point of the function seen along the bridge at `y`. -/
theorem level_mem {X : ℝ} (hX : X ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) :
    sumLevel a F m r r₁ k κ c ε η D e X ∈ Ioo 0 ζ := by
  obtain ⟨hv, -, -⟩ := h.sumLevel_mem hs hX
  exact ⟨hs.plateau_pos.trans_le hv.1, hv.2.trans_lt hs.top_lt⟩

/-- Across the gap the height is the plateau. -/
theorem sumLevel_eq_plateau {X y : ℝ} (hX : X ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) (hy : 1 / 4 ≤ y) (hy' : y ≤ 3 / 4)
    (he : bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X, y) = X) :
    sumLevel a F m r r₁ k κ c ε η D e X = e := by
  obtain ⟨hv, -, -⟩ := h.sumLevel_mem hs hX
  obtain ⟨hZ0, hZ1⟩ := h.level_mem hs hX
  have hI : sumLevel a F m r r₁ k κ c ε η D e X ∈ Ico 0 ζ := ⟨hZ0.le, hZ1⟩
  have hlo := (h.strictMono_bridgeX hI).monotone hy
  have hhi := (h.strictMono_bridgeX hI).monotone hy'
  simp only [he] at hlo hhi
  rw [IsBridge.bridgeX_of_le _ (by norm_num)] at hlo
  rw [IsBridge.bridgeX_of_ge _ (by norm_num)] at hhi
  refine h.sumLevel_of_mem hs ?_ ?_
  · linarith [(h.inv_mem _ ⟨by linarith [h.height_pos], hZ1⟩).1, (h.left_order hs).2.2, h.window_le,
      hs.room_le, h.shift_pos]
  · obtain ⟨-, -, -, h4, -⟩ := h.right_order hs
    have hsqrt : √(r ^ 2 + κ * Real.arctan (1 / 4) - (max k (r + c) * Real.sin ε) ^ 2) ≤
        √(r ^ 2 + κ * Real.arctan (1 - 3 / 4) - sumLevel a F m r r₁ k κ c ε η D e X) := by
      refine Real.sqrt_le_sqrt ?_
      norm_num
      linarith [hv.2]
    linarith [hs.room_level]

/-- At the slid curve the squeezed abscissa lags behind by the translation. -/
theorem lag_eq {X y : ℝ} (hX : X ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) (hy : y ≤ 1 / 3)
    (he : bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X, y) = X) :
    X < r₁ + 4 * c ∧ X - sumLeft F k ε D e X = c * y := by
  obtain ⟨hZ0, hZ1⟩ := h.level_mem hs hX
  have hZ : sumLevel a F m r r₁ k κ c ε η D e X ∈ Ioo (-ζ) ζ :=
    ⟨by linarith [h.height_pos], hZ1⟩
  rw [IsBridge.bridgeX_of_le _ hy] at he
  have hXM : X < r₁ + 4 * c := by
    nlinarith [(h.inv_mem _ hZ).2, h.window_le, h.shift_pos]
  obtain ⟨hl1, -, hl3⟩ := h.left_order hs
  obtain ⟨hτ1, hτ2⟩ := h.sumLeft_mem hs hX.1
  have hW : sumLeft F k ε D e X ∈ Ioo (r₁ - γ) (r₁ + γ) :=
    ⟨by linarith, by linarith [hτ2.trans (min_le_right _ _), h.window_pos]⟩
  have heq : sumLevel a F m r r₁ k κ c ε η D e X = a (sumLeft F k ε D e X) := by
    rw [sumLevel, if_pos hXM.le]
  rw [heq] at hZ he
  rw [h.inv_apply hW hZ] at he
  exact ⟨hXM, by linarith⟩

/-- At the circle the squared radius is that of the level through the parameter. -/
theorem radius_eq {X y : ℝ} (hX : X ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) (hy : 2 / 3 ≤ y)
    (he : bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X, y) = X) :
    r₁ + 4 * c < X ∧ (m - X) ^ 2 + (r ^ 2 + κ * Real.arctan η -
      (sumRight m r κ ε η D e X - m) ^ 2) = r ^ 2 + κ * Real.arctan (1 - y) := by
  obtain ⟨hZ0, hZ1⟩ := h.level_mem hs hX
  rw [IsBridge.bridgeX_of_ge _ hy] at he
  have hrad := h.radius_sq (1 - y)
  have hXM : r₁ + 4 * c < X := by
    have : √(r ^ 2 + κ * Real.arctan (1 - y) - sumLevel a F m r r₁ k κ c ε η D e X) ≤ r + c :=
      (Real.sqrt_le_sqrt (by linarith [hrad.2])).trans h.ceiling
    linarith [h.gap, h.shift_pos]
  refine ⟨hXM, ?_⟩
  have hpos : 0 ≤ r ^ 2 + κ * Real.arctan (1 - y) - sumLevel a F m r r₁ k κ c ε η D e X := by
    linarith [hrad.1, h.height_le, sq_nonneg r]
  have heq : sumLevel a F m r r₁ k κ c ε η D e X =
      r ^ 2 + κ * Real.arctan η - (sumRight m r κ ε η D e X - m) ^ 2 := by
    rw [sumLevel, if_neg (not_le.2 hXM)]
  rw [show m - X = √(r ^ 2 + κ * Real.arctan (1 - y) - sumLevel a F m r r₁ k κ c ε η D e X) by
    linarith, Real.sq_sqrt hpos, heq]
  ring

/-- At the circle the squared radius has a negative derivative. -/
theorem exists_hasDerivAt_radius {X : ℝ}
    (hX : X < m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) :
    ∃ d < 0, HasDerivAt (fun X => (m - X) ^ 2 + (r ^ 2 + κ * Real.arctan η -
      (sumRight m r κ ε η D e X - m) ^ 2)) d X := by
  have hd := ((contDiff_squeeze (x₀ := √(r ^ 2 + κ * Real.arctan η) * Real.cos ε - m)
    (w := √(r ^ 2 + κ * Real.arctan η - e) - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)
    (D := D)).differentiable (by simp) (-X)).hasDerivAt.comp X (hasDerivAt_neg X)
  have hτ : HasDerivAt (sumRight m r κ ε η D e) _ X := hd.neg
  have hmain := (((hasDerivAt_id X).const_sub m).pow 2).add
    (((hτ.sub_const m).pow 2).const_sub (r ^ 2 + κ * Real.arctan η))
  refine ⟨_, ?_, hmain⟩
  have hlt := hs.squeeze_right (-X) (by linarith)
  obtain ⟨hτ1, hτ2⟩ := h.sumRight_mem hs hX.le
  have hτa := (le_max_left _ _).trans hτ1
  have hρ := h.right_order hs
  have hτm : 0 < m - sumRight m r κ ε η D e X := by
    nlinarith [hs.cos_pos, h.radius_pos, hρ.1]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq, mul_neg, mul_one, neg_neg]
  set d := deriv (squeeze (√(r ^ 2 + κ * Real.arctan η) * Real.cos ε - m)
    (√(r ^ 2 + κ * Real.arctan η - e) - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) D) (-X)
  rcases le_or_gt d 0 with hd0 | hd0
  · nlinarith [mul_nonneg hτm.le (neg_nonneg.2 hd0)]
  · nlinarith [mul_nonneg hd0.le (sub_nonneg.2 hτa), mul_pos hτm (sub_pos.2 hlt)]

/-- **The abscissa is determined by the parameter along the bridge.** -/
theorem abscissa_unique {y X₁ X₂ : ℝ}
    (h₁ : X₁ ∈ Icc (F ((k * Real.sin ε) ^ 2)) (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε))
    (h₂ : X₂ ∈ Icc (F ((k * Real.sin ε) ^ 2)) (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε))
    (e₁ : bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X₁, y) = X₁)
    (e₂ : bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X₂, y) = X₂) : X₁ = X₂ := by
  rcases le_or_gt y (1 / 4) with hy4 | hy4
  · exact hs.strictMonoOn_lag.injOn h₁.1 h₂.1
      ((h.lag_eq hs h₁ (by linarith) e₁).2.trans (h.lag_eq hs h₂ (by linarith) e₂).2.symm)
  rcases le_or_gt y (3 / 4) with hy34 | hy34
  · have r₁' := h.sumLevel_eq_plateau hs h₁ hy4.le hy34 e₁
    have r₂' := h.sumLevel_eq_plateau hs h₂ hy4.le hy34 e₂
    rw [r₁'] at e₁
    rw [r₂'] at e₂
    exact e₁.symm.trans e₂
  · have hanti : StrictAntiOn (fun X => (m - X) ^ 2 + (r ^ 2 + κ * Real.arctan η -
        (sumRight m r κ ε η D e X - m) ^ 2))
        (Iic (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) := by
      refine strictAntiOn_of_deriv_neg (convex_Iic _) ?_ fun X hX => ?_
      · exact (((continuous_const.sub continuous_id).pow 2).add (continuous_const.sub
          ((contDiff_sumRight.continuous.sub continuous_const).pow 2))).continuousOn
      · rw [interior_Iic] at hX
        obtain ⟨d, hd, hD⟩ := h.exists_hasDerivAt_radius hs hX
        rwa [hD.deriv]
    exact hanti.injOn h₁.2 h₂.2
      ((h.radius_eq hs h₁ (by linarith) e₁).2.trans (h.radius_eq hs h₂ (by linarith) e₂).2.symm)

/-- Up to the left end nothing is in the cut out part of the slid curve. -/
theorem notMem_image_start {z : ℂ} (hz : z.re ≤ F ((k * Real.sin ε) ^ 2)) :
    z ∉ bridge F c m r κ k '' (Ioo (-ε) ε ×ˢ {0}) := by
  rintro ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩
  have hl := h.left_mem hs
  have hlt : (k * Real.sin x) ^ 2 < (k * Real.sin ε) ^ 2 := by
    refine sq_lt_sq.2 ?_
    rw [abs_mul, abs_mul, abs_of_pos h.speed_pos, abs_of_pos (hs.sin_pos)]
    refine mul_lt_mul_of_pos_left (abs_lt.2 ?_) h.speed_pos
    have hI : ∀ u, |u| ≤ ε → u ∈ Icc (-(π / 2)) (π / 2) := fun u hu => by
      have := abs_le.1 hu
      constructor <;> linarith [hs.width_lt, Real.two_le_pi]
    have hεε : |ε| ≤ ε := (abs_of_pos hs.width_pos).le
    exact ⟨by
        rw [← Real.sin_neg]
        exact Real.strictMonoOn_sin (hI _ (by rwa [abs_neg])) (hI _ (abs_lt.2 hx).le) hx.1,
      Real.strictMonoOn_sin (hI _ (abs_lt.2 hx).le) (hI _ hεε) hx.2⟩
  have := h.inv_lt (Z := (k * Real.sin x) ^ 2) (Z' := (k * Real.sin ε) ^ 2)
    ⟨by nlinarith [h.height_pos, sq_nonneg (k * Real.sin x)], hlt.trans hl.2⟩
    ⟨by linarith [hl.1, hs.plateau_pos, h.height_pos], hl.2⟩ hlt
  simp [bridge, bridgeScale, IsBridge.blend_eq_zero, IsBridge.bridgeX_of_le] at hz
  linarith

/-- From the right end on nothing is in the cut out part of the level. -/
theorem notMem_image_end {z : ℂ}
    (hz : m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε ≤ z.re) :
    z ∉ bridge F c m r κ k '' (Ioo (-ε) ε ×ˢ {1 - η}) := by
  rintro ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩
  set ρ := √(r ^ 2 + κ * Real.arctan η)
  have hρ : ρ ^ 2 = r ^ 2 + κ * Real.arctan η :=
    Real.sq_sqrt (by linarith [(h.radius_sq η).1, sq_nonneg r])
  have hρ0 : 0 < ρ := lt_of_lt_of_le h.radius_pos (h.right_order hs).1
  have hcos : Real.cos ε < Real.cos x := by
    rw [← Real.cos_abs x]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x)
      (by linarith [hs.width_lt, Real.two_le_pi]) (abs_lt.2 hx)
  have hre : (bridge F c m r κ k (x, 1 - η)).re = m - ρ * Real.cos x := by
    simp only [bridge, Complex.equivRealProdCLM_symm_apply_re]
    rw [IsBridge.bridgeX_of_ge _ (by linarith [hs.height_lt]), bridgeScale,
      IsBridge.blend_eq_one (by linarith [hs.height_lt]), sub_self, zero_mul, zero_add, one_mul,
      bridgeRadius, sub_sub_cancel]
    rw [show r ^ 2 + κ * Real.arctan η - (ρ * Real.sin x) ^ 2 = (ρ * Real.cos x) ^ 2 by
      rw [← hρ]; linear_combination (-ρ ^ 2) * Real.sin_sq_add_cos_sq x,
      Real.sqrt_sq (mul_nonneg hρ0.le ((hs.cos_pos).trans hcos).le)]
  rw [hre] at hz
  nlinarith

/-- The rest of the slid curve is up to the left end. -/
theorem le_left_end {z : ℂ} (hz : z.im ^ 2 = a z.re)
    (hni : z ∉ bridge F c m r κ k '' (Ioo (-ε) ε ×ˢ {0})) :
    z.re ≤ F ((k * Real.sin ε) ^ 2) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hl1, hl2, hl3⟩ := h.left_order hs
  have hl := h.left_mem hs
  have hl' : (k * Real.sin ε) ^ 2 ∈ Ioo (-ζ) ζ :=
    ⟨by linarith [hl.1, hs.plateau_pos, h.height_pos], hl.2⟩
  have hr : z.re ≤ r₁ := by
    by_contra hr
    nlinarith [h.left_neg z.re (not_le.1 hr)]
  have hW : z.re ∈ Ioo (r₁ - γ) (r₁ + γ) := ⟨by linarith, by linarith [h.window_pos]⟩
  have hlt' : z.im ^ 2 < (k * Real.sin ε) ^ 2 := by
    have := h.strictAntiOn (h.inv_mem _ hl') hW hlt
    rw [h.apply_inv _ hl'] at this
    linarith
  have habs : |z.im| < k * Real.sin ε := by
    have := sq_lt_sq.1 hlt'
    rwa [abs_of_pos (mul_pos h.speed_pos (hs.sin_pos))] at this
  have hq : -Real.sin ε < -z.im / k ∧ -z.im / k < Real.sin ε := by
    obtain ⟨ha, hb⟩ := abs_lt.1 habs
    rw [lt_div_iff₀ h.speed_pos, div_lt_iff₀ h.speed_pos]
    constructor <;> linarith
  have h1 := Real.sin_le_one ε
  have hεI : ε ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hs.width_pos, Real.two_le_pi], by linarith [hs.width_lt, Real.two_le_pi]⟩
  refine hni ⟨(Real.arcsin (-z.im / k), 0), ⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rw [← Real.arcsin_sin hεI.1 hεI.2, ← Real.arcsin_neg]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith [hs.sin_pos]⟩
      ⟨by linarith, by linarith⟩ hq.1
  · conv_rhs => rw [← Real.arcsin_sin hεI.1 hεI.2]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith [hs.sin_pos], h1⟩ hq.2
  · have hsin : k * Real.sin (Real.arcsin (-z.im / k)) = -z.im := by
      rw [Real.sin_arcsin (by linarith) (by linarith), mul_div_cancel₀ _ h.speed_pos.ne']
    have hF : F (z.im ^ 2) = z.re := by
      rw [hz, h.inv_apply hW ⟨by nlinarith [h.height_pos, sq_nonneg z.im],
        by linarith [hl.2]⟩]
    apply Complex.ext <;>
      simp [bridge, bridgeScale, IsBridge.blend_eq_zero, IsBridge.bridgeX_of_le, hsin, hF]

/-- The rest of the level is from the right end on. -/
theorem right_end_le {z : ℂ} (hz : z.im ^ 2 = r ^ 2 + κ * Real.arctan η - (z.re - m) ^ 2)
    (hni : z ∉ bridge F c m r κ k '' (Ioo (-ε) ε ×ˢ {1 - η})) :
    m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε ≤ z.re := by
  by_contra hlt
  rw [not_le] at hlt
  set ρ := √(r ^ 2 + κ * Real.arctan η)
  have hρ : ρ ^ 2 = r ^ 2 + κ * Real.arctan η :=
    Real.sq_sqrt (by linarith [(h.radius_sq η).1, sq_nonneg r])
  have hρ0 : 0 < ρ := lt_of_lt_of_le h.radius_pos (h.right_order hs).1
  have hlt' : z.im ^ 2 < (ρ * Real.sin ε) ^ 2 := by
    have := pow_lt_pow_left₀ (show ρ * Real.cos ε < m - z.re by linarith)
      (mul_nonneg hρ0.le (hs.cos_pos).le) two_ne_zero
    nlinarith [Real.sin_sq_add_cos_sq ε]
  have habs : |z.im| < ρ * Real.sin ε := by
    have := sq_lt_sq.1 hlt'
    rwa [abs_of_pos (mul_pos hρ0 (hs.sin_pos))] at this
  have hq : -Real.sin ε < -z.im / ρ ∧ -z.im / ρ < Real.sin ε := by
    obtain ⟨ha, hb⟩ := abs_lt.1 habs
    rw [lt_div_iff₀ hρ0, div_lt_iff₀ hρ0]
    constructor <;> linarith
  have h1 := Real.sin_le_one ε
  have hεI : ε ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hs.width_pos, Real.two_le_pi], by linarith [hs.width_lt, Real.two_le_pi]⟩
  refine hni ⟨(Real.arcsin (-z.im / ρ), 1 - η), ⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rw [← Real.arcsin_sin hεI.1 hεI.2, ← Real.arcsin_neg]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith [hs.sin_pos]⟩
      ⟨by linarith, by linarith⟩ hq.1
  · conv_rhs => rw [← Real.arcsin_sin hεI.1 hεI.2]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith [hs.sin_pos], h1⟩ hq.2
  · have hsin : ρ * Real.sin (Real.arcsin (-z.im / ρ)) = -z.im := by
      rw [Real.sin_arcsin (by linarith) (by linarith), mul_div_cancel₀ _ hρ0.ne']
    have hη := hs.height_lt
    simp only [bridge]
    rw [IsBridge.bridgeX_of_ge _ (by linarith), bridgeScale, IsBridge.blend_eq_one (by linarith),
      sub_self, zero_mul, zero_add, one_mul, bridgeRadius, sub_sub_cancel, hsin, neg_neg, neg_sq]
    have hroot : √(r ^ 2 + κ * Real.arctan η - z.im ^ 2) = m - z.re := by
      rw [hz, sub_sub_cancel, sub_sq_comm, Real.sqrt_sq]
      nlinarith [hs.cos_pos]
    apply Complex.ext <;> simp [hroot]

/-- The point at the start of the rectangle. -/
theorem left_end_mem : F ((k * Real.sin ε) ^ 2) ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) :=
  left_mem_Icc.2 (by linarith [(h.left_order hs).2.1, (h.left_order hs).2.2,
    (h.right_end_mem hs).1, h.shift_pos])

/-- The point at the end of the rectangle. -/
theorem right_end_mem_Icc : m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε ∈
    Icc (F ((k * Real.sin ε) ^ 2)) (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) :=
  right_mem_Icc.2 (h.left_end_mem hs).2

/-- Every abscissa of the rectangle is met along the bridge. -/
theorem exists_param {X : ℝ} (hX : X ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) :
    ∃ y ∈ Icc 0 (1 - η),
      bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X, y) = X := by
  obtain ⟨hv, -, -⟩ := h.sumLevel_mem hs hX
  obtain ⟨hZ0, hZ1⟩ := h.level_mem hs hX
  set Z := sumLevel a F m r r₁ k κ c ε η D e X with hZdef
  have hI : Z ∈ Ico 0 ζ := ⟨hZ0.le, hZ1⟩
  have hcont : Continuous fun y => bridgeX F c m r κ (Z, y) :=
    continuous_iff_continuousAt.2 fun y =>
      (h.exists_hasDerivAt_bridgeX hI y).choose_spec.2.continuousAt
  have hη := hs.height_lt
  have hfst : bridgeX F c m r κ (Z, 0) ≤ X := by
    rw [IsBridge.bridgeX_of_le _ (by norm_num), mul_zero, add_zero]
    rcases le_or_gt X (r₁ + 4 * c) with hXM | hXM
    · obtain ⟨hl1, -, hl3⟩ := h.left_order hs
      obtain ⟨hτ1, hτ2⟩ := h.sumLeft_mem hs hX.1
      have hW : sumLeft F k ε D e X ∈ Ioo (r₁ - γ) (r₁ + γ) :=
        ⟨by linarith, by linarith [hτ2.trans (min_le_right _ _), h.window_pos]⟩
      have heq : Z = a (sumLeft F k ε D e X) := by rw [hZdef, sumLevel, if_pos hXM]
      rw [heq, h.inv_apply hW (heq ▸ ⟨by linarith [h.height_pos], hZ1⟩)]
      exact hτ2.trans (min_le_left _ _)
    · linarith [(h.inv_mem Z ⟨by linarith [h.height_pos], hZ1⟩).2, h.window_le, h.shift_pos]
  have hlast : X ≤ bridgeX F c m r κ (Z, 1 - η) := by
    rw [IsBridge.bridgeX_of_ge _ (by linarith), sub_sub_cancel]
    rcases le_or_gt X (r₁ + 4 * c) with hXM | hXM
    · have : √(r ^ 2 + κ * Real.arctan η - Z) ≤ r + c :=
        (Real.sqrt_le_sqrt (by linarith [(h.radius_sq η).2])).trans h.ceiling
      linarith [h.gap, h.shift_pos]
    · obtain ⟨hτ1, hτ2⟩ := h.sumRight_mem hs hX.2
      have hτa := (le_max_left _ _).trans hτ1
      have heq : r ^ 2 + κ * Real.arctan η - Z = (m - sumRight m r κ ε η D e X) ^ 2 := by
        rw [hZdef, sumLevel, if_neg (not_le.2 hXM)]
        ring
      have h0 := mul_nonneg (Real.sqrt_nonneg (r ^ 2 + κ * Real.arctan η)) (hs.cos_pos).le
      rw [heq, Real.sqrt_sq (by linarith)]
      linarith
  exact intermediate_value_Icc (by linarith) hcont.continuousOn ⟨hfst, hlast⟩

/-- Along the bridge the heights stay within the width. -/
theorem sumLevel_le_scale {X y : ℝ} (hX : X ∈ Icc (F ((k * Real.sin ε) ^ 2))
    (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)) (hy : y ≤ 1 - η)
    (he : bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X, y) = X) :
    sumLevel a F m r r₁ k κ c ε η D e X ≤ (bridgeScale k r κ y * Real.sin ε) ^ 2 := by
  rcases le_or_gt y (1 / 3) with hy3 | hy3
  · rw [bridgeScale, IsBridge.blend_eq_zero hy3, sub_zero, one_mul, zero_mul, add_zero]
    have hXM := (h.lag_eq hs hX hy3 he).1
    obtain ⟨hl1, -, hl3⟩ := h.left_order hs
    have hl := h.left_mem hs
    have hl' : (k * Real.sin ε) ^ 2 ∈ Ioo (-ζ) ζ :=
      ⟨by linarith [hl.1, hs.plateau_pos, h.height_pos], hl.2⟩
    obtain ⟨hτ1, hτ2⟩ := h.sumLeft_mem hs hX.1
    have hW : sumLeft F k ε D e X ∈ Ioo (r₁ - γ) (r₁ + γ) :=
      ⟨by linarith, by linarith [hτ2.trans (min_le_right _ _), h.window_pos]⟩
    rw [sumLevel, if_pos hXM.le]
    have := h.strictAntiOn.antitoneOn (h.inv_mem _ hl') hW hτ1
    rwa [h.apply_inv _ hl'] at this
  rcases le_or_gt y (3 / 4) with hy34 | hy34
  · rw [h.sumLevel_eq_plateau hs hX (by linarith) hy34 he]
    exact (h.scale_sq_mem hs y).1.le
  · rw [bridgeScale, IsBridge.blend_eq_one (by linarith), sub_self, zero_mul, zero_add, one_mul]
    obtain ⟨hXM, -⟩ := h.radius_eq hs hX (by linarith) he
    obtain ⟨hτ1, hτ2⟩ := h.sumRight_mem hs hX.2
    set ρ := √(r ^ 2 + κ * Real.arctan η)
    have hρ : ρ ^ 2 = r ^ 2 + κ * Real.arctan η :=
      Real.sq_sqrt (by linarith [(h.radius_sq η).1, sq_nonneg r])
    have hmono : ρ ≤ bridgeRadius r κ y := Real.sqrt_le_sqrt (by
      have := Real.arctan_mono (show η ≤ 1 - y by linarith)
      nlinarith [h.spread_pos])
    rw [sumLevel, if_neg (not_le.2 hXM)]
    have h2 : (ρ * Real.cos ε) ^ 2 ≤ (m - sumRight m r κ ε η D e X) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hs.cos_pos).le) (by linarith) 2
    have h3 : (ρ * Real.sin ε) ^ 2 ≤ (bridgeRadius r κ y * Real.sin ε) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hs.sin_pos).le)
        (mul_le_mul_of_nonneg_right hmono (hs.sin_pos).le) 2
    nlinarith [Real.sin_sq_add_cos_sq ε]

/-- **The abscissa along the bridge**: a continuous function with the two ends at the two ends. -/
theorem exists_abscissa : ∃ ξ : ℝ → ℝ, ContinuousOn ξ (Icc 0 (1 - η)) ∧
    ξ 0 = F ((k * Real.sin ε) ^ 2) ∧
    ξ (1 - η) = m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε ∧
    ∀ y ∈ Icc 0 (1 - η), ∀ X ∈ Icc (F ((k * Real.sin ε) ^ 2))
      (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε),
      (bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e X, y) = X ↔ ξ y = X) ∧
      ξ y ∈ Icc (F ((k * Real.sin ε) ^ 2))
        (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) := by
  classical
  set I := Icc (F ((k * Real.sin ε) ^ 2)) (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) with hI
  set Z := sumLevel a F m r r₁ k κ c ε η D e
  set E : ℝ × ℝ → ℝ := fun p => bridgeX F c m r κ (Z p.1, p.2) - p.1
  set T : Set (ℝ × ℝ) := (I ×ˢ Icc 0 (1 - η)) ∩ E ⁻¹' {0}
  have hE : ContinuousOn E (I ×ˢ Icc 0 (1 - η)) := by
    refine (h.contDiffOn_bridgeX.continuousOn.comp (((h.contDiff_sumLevel hs).continuous.comp
      continuous_fst).prodMk continuous_snd).continuousOn fun p hp => ?_).sub continuousOn_fst
    obtain ⟨h0, h1⟩ := h.level_mem hs hp.1
    exact ⟨⟨by simp only [comp_apply]; linarith [h.height_pos], h1⟩, trivial⟩
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hE.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton)
      inter_subset_left
  -- the parameter as a function of the abscissa
  choose! Y hY hYX using fun X (hX : X ∈ I) => h.exists_param hs hX
  have hYu : ∀ X ∈ I, ∀ y ∈ Icc (0 : ℝ) (1 - η), bridgeX F c m r κ (Z X, y) = X → Y X = y :=
    fun X hX y hy he => (h.strictMono_bridgeX ⟨(h.level_mem hs hX).1.le,
      (h.level_mem hs hX).2⟩).injective ((hYX X hX).trans he.symm)
  have hgr : (fun X => (X, Y X)) '' I = T := by
    ext p
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨⟨hX, hY X hX⟩, sub_eq_zero.2 (hYX X hX)⟩
    · rintro ⟨⟨hX, hy⟩, he⟩
      exact ⟨p.1, hX, Prod.ext rfl (hYu _ hX _ hy (sub_eq_zero.1 he))⟩
  have hYc : ContinuousOn Y I := continuousOn_of_isCompact_graph (hgr ▸ hT)
  have hl := h.left_end_mem hs
  have hr := h.right_end_mem_Icc hs
  have hη := hs.height_lt
  have hY0 : Y (F ((k * Real.sin ε) ^ 2)) = 0 := by
    refine hYu _ hl 0 ⟨le_rfl, by linarith⟩ ?_
    rw [IsBridge.bridgeX_of_le _ (by norm_num), mul_zero, add_zero]
    show F (sumLevel a F m r r₁ k κ c ε η D e _) = _
    rw [h.sumLevel_of_le hs le_rfl, h.apply_inv]
    exact ⟨by linarith [(h.left_mem hs).1, hs.plateau_pos, h.height_pos], (h.left_mem hs).2⟩
  have hY1 : Y (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) = 1 - η := by
    refine hYu _ hr _ ⟨by linarith, le_rfl⟩ ?_
    rw [IsBridge.bridgeX_of_ge _ (by linarith), sub_sub_cancel]
    show m - √(_ - sumLevel a F m r r₁ k κ c ε η D e _) = _
    rw [h.sumLevel_of_ge hs le_rfl, sub_sub_cancel, sub_sub_cancel_left, neg_sq,
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (hs.cos_pos).le)]
  have hsurj : ∀ y ∈ Icc (0 : ℝ) (1 - η), ∃ X ∈ I, Y X = y := fun y hy =>
    intermediate_value_Icc hl.2 hYc ⟨hY0.le.trans hy.1, hy.2.trans hY1.ge⟩
  choose! ξ hξ hξY using hsurj
  have hξu : ∀ y ∈ Icc (0 : ℝ) (1 - η), ∀ X ∈ I, bridgeX F c m r κ (Z X, y) = X → ξ y = X :=
    fun y hy X hX he =>
      h.abscissa_unique hs (hξ y hy) hX (by simpa only [hξY y hy] using hYX _ (hξ y hy)) he
  refine ⟨ξ, ?_, ?_, ?_, fun y hy X hX => ⟨⟨hξu y hy X hX, ?_⟩, hξ y hy⟩⟩
  · refine continuousOn_of_isCompact_graph ?_
    have : (fun y => (y, ξ y)) '' Icc 0 (1 - η) = Prod.swap '' T := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(ξ y, y), ⟨⟨hξ y hy, hy⟩, sub_eq_zero.2
          (by simpa only [hξY y hy] using hYX _ (hξ y hy))⟩, rfl⟩
      · rintro ⟨⟨X, y⟩, ⟨⟨hX, hy⟩, he⟩, rfl⟩
        exact ⟨y, hy, Prod.ext rfl (hξu y hy X hX (sub_eq_zero.1 he))⟩
    exact this ▸ hT.image continuous_swap
  · exact hξu 0 ⟨le_rfl, by linarith⟩ _ hl (by simpa only [hY0] using hYX _ hl)
  · exact hξu _ ⟨by linarith, le_rfl⟩ _ hr (by simpa only [hY1] using hYX _ hr)
  · rintro rfl
    simpa only [hξY y hy] using hYX _ (hξ y hy)

/-- The height along the bridge is differentiable inside. -/
theorem differentiableAt_height {ξ : ℝ → ℝ} (hξ : ContinuousOn ξ (Icc 0 (1 - η)))
    (hspec : ∀ y ∈ Icc 0 (1 - η), ξ y ∈ Icc (F ((k * Real.sin ε) ^ 2))
      (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) ∧
      bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e (ξ y), y) = ξ y)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 (1 - η)) :
    DifferentiableAt ℝ (fun y => sumLevel a F m r r₁ k κ c ε η D e (ξ y)) y₀ := by
  have hη := hs.height_lt
  have hnhds : ∀ᶠ y in 𝓝 y₀, y ∈ Icc 0 (1 - η) :=
    Filter.mem_of_superset (Ioo_mem_nhds hy₀.1 hy₀.2) Ioo_subset_Icc_self
  have hcont : ContinuousAt ξ y₀ := hξ.continuousAt hnhds
  obtain ⟨hI₀, he₀⟩ := hspec y₀ (Ioo_subset_Icc_self hy₀)
  have hsm : Differentiable ℝ (sumLevel a F m r r₁ k κ c ε η D e) :=
    (h.contDiff_sumLevel hs).differentiable (by simp)
  rcases lt_or_ge y₀ (1 / 3) with hy3 | hy3
  · -- the inverse of the lag
    have hne : F ((k * Real.sin ε) ^ 2) < ξ y₀ := by
      refine lt_of_le_of_ne hI₀.1 fun hc => ?_
      have h2 := (h.lag_eq hs hI₀ hy3.le he₀).2
      obtain ⟨ha, hb⟩ := h.sumLeft_mem hs (X := ξ y₀) hI₀.1
      nlinarith [h.shift_pos, hy₀.1, hc ▸ ha]
    have hd : HasDerivAt (fun X => (X - sumLeft F k ε D e X) / c)
        ((1 - deriv (sumLeft F k ε D e) (ξ y₀)) / c) (ξ y₀) :=
      ((hasDerivAt_id _).sub
        ((contDiff_sumLeft.differentiable (by simp)) _).hasDerivAt).div_const c
    have hξd : HasDerivAt ξ _ y₀ := hd.of_local_left_inverse hcont
      (div_ne_zero (sub_ne_zero.2 (hs.squeeze_left _ hne).ne') h.shift_pos.ne') (by
        filter_upwards [hnhds, eventually_lt_nhds hy3] with y hy hy'
        obtain ⟨hI, he⟩ := hspec y hy
        rw [(h.lag_eq hs hI hy'.le he).2]
        exact mul_div_cancel_left₀ y h.shift_pos.ne')
    exact (hsm _).comp y₀ hξd.differentiableAt
  rcases le_or_gt y₀ (2 / 3) with hy23 | hy23
  · -- the plateau
    refine (differentiableAt_const e).congr_of_eventuallyEq ?_
    filter_upwards [hnhds, Ioo_mem_nhds (show (1 : ℝ) / 4 < y₀ by linarith)
      (show y₀ < 3 / 4 by linarith)] with y hy hy'
    obtain ⟨hI, he⟩ := hspec y hy
    exact h.sumLevel_eq_plateau hs hI hy'.1.le hy'.2.le he
  · -- the inverse of the squared radius
    obtain ⟨hXM₀, hrad₀⟩ := h.radius_eq hs hI₀ hy23.le he₀
    have hne : ξ y₀ < m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε := by
      refine lt_of_le_of_ne hI₀.2 fun hc => ?_
      rw [hc] at hrad₀
      obtain ⟨ha, hb⟩ := h.sumRight_mem hs (X := m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε)
        le_rfl
      have heq := le_antisymm hb ((le_max_left _ _).trans ha)
      rw [heq] at hrad₀
      have hat : Real.arctan (1 - y₀) = Real.arctan η :=
        mul_left_cancel₀ h.spread_pos.ne' (by linear_combination (-1) * hrad₀)
      linarith [hy₀.2, Real.arctan_injective hat]
    obtain ⟨d, hd, hD⟩ := h.exists_hasDerivAt_radius hs hne
    have hcos : Real.cos (((ξ y₀ - m) ^ 2 + (r ^ 2 + κ * Real.arctan η -
        (sumRight m r κ ε η D e (ξ y₀) - m) ^ 2) - r ^ 2) / κ) ≠ 0 := by
      have : ((ξ y₀ - m) ^ 2 + (r ^ 2 + κ * Real.arctan η -
          (sumRight m r κ ε η D e (ξ y₀) - m) ^ 2) - r ^ 2) / κ = Real.arctan (1 - y₀) := by
        rw [div_eq_iff h.spread_pos.ne']
        linear_combination hrad₀
      rw [this]
      exact (Real.cos_arctan_pos _).ne'
    have hD' : HasDerivAt (fun X => ((X - m) ^ 2 + (r ^ 2 + κ * Real.arctan η -
        (sumRight m r κ ε η D e X - m) ^ 2) - r ^ 2) / κ) (d / κ) (ξ y₀) := by
      refine ((hD.congr_of_eventuallyEq (Eventually.of_forall fun X => ?_)).sub_const
        (r ^ 2)).div_const κ
      ring
    have hψ := ((Real.hasDerivAt_tan hcos).comp_of_eq (ξ y₀) hD' rfl).const_sub 1
    have hξd : HasDerivAt ξ _ y₀ := hψ.of_local_left_inverse hcont (neg_ne_zero.2 (mul_ne_zero
      (one_div_ne_zero (pow_ne_zero 2 hcos)) (div_ne_zero hd.ne h.spread_pos.ne'))) (by
        filter_upwards [hnhds, eventually_gt_nhds hy23] with y hy hy'
        obtain ⟨hI, he⟩ := hspec y hy
        have hrad := (h.radius_eq hs hI hy'.le he).2
        show 1 - Real.tan _ = y
        beta_reduce
        rw [show ((ξ y - m) ^ 2 + (r ^ 2 + κ * Real.arctan η -
          (sumRight m r κ ε η D e (ξ y) - m) ^ 2) - r ^ 2) / κ = Real.arctan (1 - y) by
            rw [div_eq_iff h.spread_pos.ne']; linear_combination hrad, Real.tan_arctan]
        ring)
    exact (hsm _).comp y₀ hξd.differentiableAt

/-- A half width along the bridge with a given height. -/
theorem exists_strand : ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (1 - η)) ∧ g 0 = ε ∧ g (1 - η) = ε ∧
    (∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε) ∧
    (∀ y ∈ Ioo 0 (1 - η), DifferentiableAt ℝ g y) ∧
    ∀ z : ℂ, z.im ^ 2 = sumLevel a F m r r₁ k κ c ε η D e z.re ↔
      z ∈ planeSumSet a F g c m r κ k ε η := by
  obtain ⟨ξ, hξ, hξ0, hξ1, hξspec⟩ := h.exists_abscissa hs
  have hspec : ∀ y ∈ Icc 0 (1 - η), ξ y ∈ Icc (F ((k * Real.sin ε) ^ 2))
      (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) ∧
      bridgeX F c m r κ (sumLevel a F m r r₁ k κ c ε η D e (ξ y), y) = ξ y := fun y hy => by
    obtain ⟨-, hm'⟩ := hξspec y hy _ (h.left_end_mem hs)
    exact ⟨hm', (hξspec y hy _ hm').1.2 rfl⟩
  set Z := sumLevel a F m r r₁ k κ c ε η D e
  set g : ℝ → ℝ := fun y => Real.arcsin (√(Z (ξ y)) / bridgeScale k r κ y)
  have hK := h.bridgeScale_pos
  have hsin := hs.sin_pos
  have hratio : ∀ y ∈ Icc 0 (1 - η), 0 < √(Z (ξ y)) / bridgeScale k r κ y ∧
      √(Z (ξ y)) / bridgeScale k r κ y ≤ Real.sin ε := fun y hy => by
    obtain ⟨hI, he⟩ := hspec y hy
    refine ⟨div_pos (Real.sqrt_pos.2 (h.level_mem hs hI).1) (hK y), (div_le_iff₀ (hK y)).2 ?_⟩
    rw [mul_comm]
    exact (Real.sqrt_le_iff).2 ⟨(mul_pos (hK y) hsin).le, h.sumLevel_le_scale hs hI hy.2 he⟩
  have hεI : ε ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hs.width_pos, Real.two_le_pi], by linarith [hs.width_lt, Real.two_le_pi]⟩
  have hg : ∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε := fun y hy => by
    obtain ⟨h0, h1⟩ := hratio y hy
    refine ⟨Real.arcsin_pos.2 h0, ?_⟩
    exact (Real.monotone_arcsin h1).trans_eq (Real.arcsin_sin hεI.1 hεI.2)
  have hgsin : ∀ y ∈ Icc 0 (1 - η), bridgeScale k r κ y * Real.sin (g y) = √(Z (ξ y)) :=
    fun y hy => by
      obtain ⟨h0, h1⟩ := hratio y hy
      rw [Real.sin_arcsin (by linarith) (h1.trans (Real.sin_le_one ε))]
      exact mul_div_cancel₀ _ (hK y).ne'
  have hη := hs.height_lt
  have hKc : ContDiff ℝ ∞ (bridgeScale k r κ) := contDiff_bridgeScale fun t =>
    lt_of_lt_of_le (by linarith [sq_pos_of_pos h.radius_pos]) (h.radius_sq t).1
  -- a point of the strand
  have hpt : ∀ y ∈ Icc 0 (1 - η), ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      bridge F c m r κ k (σ * g y, y) = ⟨ξ y, -(σ * √(Z (ξ y)))⟩ := fun y hy σ hσ => by
    obtain ⟨hI, he⟩ := hspec y hy
    have hsσ : bridgeScale k r κ y * Real.sin (σ * g y) = σ * √(Z (ξ y)) := by
      rcases hσ with rfl | rfl <;> simp [hgsin y hy, Real.sin_neg]
    have hsq : (σ * √(Z (ξ y))) ^ 2 = Z (ξ y) := by
      rw [mul_pow, Real.sq_sqrt (h.level_mem hs hI).1.le]
      rcases hσ with rfl | rfl <;> norm_num [Z]
    unfold bridge
    simp only [hsσ, hsq]
    apply Complex.ext <;> simp [he]
  refine ⟨g, ?_, ?_, ?_, hg, fun y hy => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · refine Real.continuous_arcsin.comp_continuousOn (ContinuousOn.div
      (Real.continuous_sqrt.comp_continuousOn
        ((h.contDiff_sumLevel hs).continuous.comp_continuousOn hξ))
      hKc.continuous.continuousOn fun y _ => (hK y).ne')
  · show Real.arcsin (√(Z (ξ 0)) / _) = ε
    rw [hξ0, show Z _ = _ from h.sumLevel_of_le hs le_rfl, h.apply_inv _ ⟨by
      linarith [(h.left_mem hs).1,
      hs.plateau_pos, h.height_pos], (h.left_mem hs).2⟩,
      Real.sqrt_sq (mul_nonneg h.speed_pos.le hsin.le), bridgeScale,
      IsBridge.blend_eq_zero (by norm_num), sub_zero, one_mul, zero_mul, add_zero,
      mul_div_cancel_left₀ _ h.speed_pos.ne', Real.arcsin_sin hεI.1 hεI.2]
  · show Real.arcsin (√(Z (ξ (1 - η))) / _) = ε
    rw [hξ1, show Z _ = _ from h.sumLevel_of_ge hs le_rfl, bridgeScale,
      IsBridge.blend_eq_one (by linarith), sub_self, zero_mul, zero_add, one_mul, bridgeRadius,
      sub_sub_cancel]
    set ρ := √(r ^ 2 + κ * Real.arctan η)
    have hρ : ρ ^ 2 = r ^ 2 + κ * Real.arctan η :=
      Real.sq_sqrt (by linarith [(h.radius_sq η).1, sq_nonneg r])
    have hρ0 : 0 < ρ := lt_of_lt_of_le h.radius_pos (h.right_order hs).1
    rw [show r ^ 2 + κ * Real.arctan η - (m - ρ * Real.cos ε - m) ^ 2 = (ρ * Real.sin ε) ^ 2 by
      rw [← hρ]; linear_combination (-ρ ^ 2) * Real.sin_sq_add_cos_sq ε,
      Real.sqrt_sq (mul_nonneg hρ0.le hsin.le), mul_div_cancel_left₀ _ hρ0.ne',
      Real.arcsin_sin hεI.1 hεI.2]
  · obtain ⟨h0, h1⟩ := hratio y (Ioo_subset_Icc_self hy)
    have hlt : √(Z (ξ y)) / bridgeScale k r κ y < 1 := by
      refine h1.trans_lt ?_
      nlinarith [Real.sin_sq_add_cos_sq ε, sq_pos_of_pos (hs.cos_pos)]
    exact DifferentiableAt.comp (g := Real.arcsin) y
      (Real.differentiableAt_arcsin.2 ⟨by linarith, hlt.ne⟩) (
      ((h.differentiableAt_height hs hξ hspec hy).sqrt
        (h.level_mem hs (hspec y (Ioo_subset_Icc_self hy)).1).1.ne').div
        (hKc.differentiable (by simp) y) (hK y).ne')
  · -- the level curve is in the band sum
    rcases lt_or_ge z.re (F ((k * Real.sin ε) ^ 2)) with hlt | hge
    · rw [show Z z.re = _ from h.sumLevel_of_le hs hlt.le] at hz
      exact Or.inl (Or.inl ⟨hz, h.notMem_image_start hs hlt.le⟩)
    rcases lt_or_ge (m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε) z.re with hlt' | hle
    · rw [show Z z.re = _ from h.sumLevel_of_ge hs hlt'.le] at hz
      exact Or.inl (Or.inr ⟨(mem_range_roundLevel (lt_of_lt_of_le
        (by linarith [sq_pos_of_pos h.radius_pos]) (h.radius_sq η).1)).2 hz,
        h.notMem_image_end hs hlt'.le⟩)
    obtain ⟨y, hy, he⟩ := h.exists_param hs ⟨hge, hle⟩
    have hX : ξ y = z.re := ((hξspec y hy _ ⟨hge, hle⟩).1).1 he
    have hY : |z.im| = √(Z (ξ y)) := by rw [hX, ← hz, Real.sqrt_sq_eq_abs]
    rcases le_total z.im 0 with him | him
    · refine Or.inr (Or.inl ⟨y, hy, ?_⟩)
      show bridge F c m r κ k (g y, y) = z
      rw [← one_mul (g y), hpt y hy 1 (Or.inl rfl)]
      refine Complex.ext hX ?_
      show -(1 * √(Z (ξ y))) = z.im
      rw [← hY, abs_of_nonpos him]
      ring
    · refine Or.inr (Or.inr ⟨y, hy, ?_⟩)
      show bridge F c m r κ k (-g y, y) = z
      rw [← neg_one_mul, hpt y hy (-1) (Or.inr rfl)]
      refine Complex.ext hX ?_
      show -(-1 * √(Z (ξ y))) = z.im
      rw [← hY, abs_of_nonneg him]
      ring
  · rintro ((⟨hz, hni⟩ | ⟨hz, hni⟩) | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hz.trans (h.sumLevel_of_le hs (h.le_left_end hs hz hni)).symm
    · rw [mem_range_roundLevel (lt_of_lt_of_le
        (by linarith [sq_pos_of_pos h.radius_pos]) (h.radius_sq η).1)] at hz
      exact hz.trans (h.sumLevel_of_ge hs (h.right_end_le hs hz hni)).symm
    · show (bridge F c m r κ k (g y, y)).im ^ 2 = Z (bridge F c m r κ k (g y, y)).re
      rw [← one_mul (g y), hpt y hy 1 (Or.inl rfl)]
      simp [Real.sq_sqrt (h.level_mem hs (hspec y hy).1).1.le, Z]
    · show (bridge F c m r κ k (-g y, y)).im ^ 2 = Z (bridge F c m r κ k (-g y, y)).re
      rw [← neg_one_mul, hpt y hy (-1) (Or.inr rfl)]
      simp [Real.sq_sqrt (h.level_mem hs (hspec y hy).1).1.le, Z]

omit hs in
/-- **The band sum as a level curve.** -/
theorem eventually_exists_bandSum {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (f g : ℝ → ℝ) (Xl Xr : ℝ),
      ContDiff ℝ ∞ f ∧ ContinuousOn g (Icc 0 (1 - η)) ∧ g 0 = ε ∧ g (1 - η) = ε ∧
      (∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε) ∧
      (∀ y ∈ Ioo 0 (1 - η), DifferentiableAt ℝ g y) ∧
      (r₁ - ν < Xl ∧ Xl < r₁) ∧ (m - r - c < Xr ∧ Xr < m) ∧ (∀ X ≤ Xl, f X = a X) ∧
      (∀ X, Xr ≤ X → f X = r ^ 2 + κ * Real.arctan η - (X - m) ^ 2) ∧
      (∀ X ∈ Icc Xl Xr, 0 < f X ∧ f X < ν ∧ a X ≤ f X ∧ r ^ 2 - (X - m) ^ 2 < f X) ∧
      ∀ z : ℂ, z.im ^ 2 = f z.re ↔ z ∈ planeSumSet a F g c m r κ k ε η := by
  obtain ⟨M, hM, hMb⟩ := exists_squeeze_bound
  set p := √(r ^ 2 + κ * Real.arctan (1 / 4)) - r
  have hr0 := h.radius_pos
  have hp : 0 < p := sub_pos.2 (Real.lt_sqrt_of_sq_lt
    (by nlinarith [mul_pos h.spread_pos (Real.arctan_pos.2 (show (0 : ℝ) < 1 / 4 by norm_num))]))
  have hpc : p ≤ c := by
    have := (Real.sqrt_le_sqrt (h.radius_sq (1 / 4)).2).trans h.ceiling
    linarith
  set D := min (c / 12) (p / 4)
  have hD : 0 < D := lt_min (by linarith [h.shift_pos]) (by linarith)
  set K := max k (r + c)
  set μ := min k (r / 2) / 2
  have hμ : 0 < μ := half_pos (lt_min h.speed_pos (half_pos hr0))
  have hnear : Ioo (-ζ) ζ ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [h.height_pos]) h.height_pos
  have hFc : ContinuousAt F 0 := h.contDiffOn_inv.continuousOn.continuousAt hnear
  have hsq : ∀ C : ℝ, Tendsto (fun ε => (C * Real.sin ε) ^ 2) (𝓝[>] 0) (𝓝 0) := fun C => by
    have := ((by fun_prop : Continuous fun ε : ℝ => (C * Real.sin ε) ^ 2).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hF : ∀ C : ℝ, Tendsto (fun ε => F ((C * Real.sin ε) ^ 2)) (𝓝[>] 0) (𝓝 r₁) := fun C =>
    h.inv_zero ▸ hFc.tendsto.comp (hsq C)
  have hroot : Tendsto (fun ε => √(r ^ 2 + κ * Real.arctan (1 / 4) - (K * Real.sin ε) ^ 2))
      (𝓝[>] 0) (𝓝 (r + p)) := by
    have := (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds (x := r ^ 2 + κ * Real.arctan (1 / 4))).sub (hsq K))
    simpa [p, Function.comp_def] using this
  have hcos : Tendsto (fun ε => (r + c) * (1 - Real.cos ε) * M) (𝓝[>] 0) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun ε : ℝ => (r + c) * (1 - Real.cos ε) * M).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hw : Tendsto (fun ε => (F ((μ * Real.sin ε) ^ 2) - F ((k * Real.sin ε) ^ 2)) * M)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hF μ).sub (hF k)).mul_const M
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
    (hsq K).eventually (eventually_lt_nhds (lt_min h.height_pos hν)),
    hroot.eventually (eventually_gt_nhds (show r + p / 2 < r + p by linarith)),
    (hF k).eventually (eventually_gt_nhds (show r₁ - ν < r₁ by linarith)),
    hw.eventually (eventually_lt_nhds hD), hcos.eventually (eventually_lt_nhds hD)] with ε hε0 hε1
    htop hrootε hFν hwε hcosε
  have hρ : ∀ᶠ η in 𝓝[>] (0 : ℝ), √(r ^ 2 + κ * Real.arctan η) ≤ r + p / 4 := by
    refine nhdsWithin_le_nhds (((by fun_prop : Continuous fun η : ℝ =>
      √(r ^ 2 + κ * Real.arctan η)).tendsto 0).eventually (eventually_le_nhds ?_))
    simp only [Real.arctan_zero, mul_zero, add_zero, Real.sqrt_sq hr0.le]
    linarith
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)), hρ] with η hη0 hη1
    hρη
  have hsin : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.two_le_pi])
  have hs : IsSumSize F m r r₁ k κ c γ ζ ε η D ((μ * Real.sin ε) ^ 2) := by
    refine ⟨hε0, hε1, hη0, hη1, by positivity, ?_, htop.trans_le (min_le_left _ _), hD,
      min_le_left _ _, ?_, fun X hX => ?_, fun X hX => ?_⟩
    · exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (half_lt_self (lt_min h.speed_pos
        (half_pos hr0))) hsin) (mul_pos hμ hsin).le two_ne_zero
    · linarith [min_le_right (c / 12) (p / 4)]
    · refine hMb _ _ _ _ (sub_pos.2 ?_) hwε hX
      have hlt : (μ * Real.sin ε) ^ 2 < (k * Real.sin ε) ^ 2 :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (lt_of_lt_of_le (half_lt_self
          (lt_min h.speed_pos (half_pos hr0))) (min_le_left _ _)) hsin)
          (mul_pos hμ hsin).le two_ne_zero
      have hk' : (k * Real.sin ε) ^ 2 < ζ := (pow_le_pow_left₀
        (mul_nonneg h.speed_pos.le hsin.le) (mul_le_mul_of_nonneg_right (le_max_left _ _)
          hsin.le) 2).trans_lt (htop.trans_le (min_le_left _ _))
      exact h.inv_lt ⟨by nlinarith [h.height_pos], hlt.trans hk'⟩
        ⟨by nlinarith [h.height_pos], hk'⟩ hlt
    · set ρ := √(r ^ 2 + κ * Real.arctan η)
      have hρ2 : ρ ^ 2 = r ^ 2 + κ * Real.arctan η :=
        Real.sq_sqrt (by linarith [(h.radius_sq η).1, sq_nonneg r])
      have hρr : r / 2 ≤ ρ := (h.bridgeRadius_mem (1 - η)).1.trans_eq (by
        rw [bridgeRadius, sub_sub_cancel])
      have hlt : (μ * Real.sin ε) ^ 2 < (ρ * Real.sin ε) ^ 2 :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (lt_of_lt_of_le (half_lt_self
          (lt_min h.speed_pos (half_pos hr0))) ((min_le_right _ _).trans hρr)) hsin)
          (mul_pos hμ hsin).le two_ne_zero
      have hc0 : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [show (0 : ℝ) < ε from hε0, Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      refine hMb _ _ _ _ (sub_pos.2 (Real.lt_sqrt_of_sq_lt ?_)) ?_ hX
      · nlinarith [Real.sin_sq_add_cos_sq ε]
      · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hM.le) hcosε
        have h1 : √(r ^ 2 + κ * Real.arctan η - (μ * Real.sin ε) ^ 2) ≤ ρ :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (μ * Real.sin ε)])
        nlinarith [Real.cos_le_one ε, mul_nonneg (sub_nonneg.2 (show ρ ≤ r + c by linarith))
          (sub_nonneg.2 (Real.cos_le_one ε))]
  obtain ⟨g, hg, hg0, hg1, hgε, hgd, hset⟩ := h.exists_strand hs
  refine ⟨_, g, F ((k * Real.sin ε) ^ 2), m - √(r ^ 2 + κ * Real.arctan η) * Real.cos ε,
    h.contDiff_sumLevel hs, hg, hg0, hg1, hgε, hgd,
    ⟨hFν, (h.left_order hs).2.1.trans (h.left_order hs).2.2⟩,
    ⟨?_, (h.right_end_mem hs).2⟩, fun X => h.sumLevel_of_le hs, fun X => h.sumLevel_of_ge hs,
    fun X hX => ?_, hset⟩
  · have := mul_le_of_le_one_right (Real.sqrt_nonneg (r ^ 2 + κ * Real.arctan η))
      (Real.cos_le_one ε)
    linarith
  · obtain ⟨hv, ha, hb⟩ := h.sumLevel_mem hs hX
    exact ⟨(h.level_mem hs hX).1, hv.2.trans_lt (htop.trans_le (min_le_right _ _)), ha, hb⟩

end IsBridge

end FloerTheory.BorderedUniqueness.Lower

end
