/-
The rounding of the corner of a 2-handle attached to a half-space, in the coordinates of the
handle.
-/
import Canon.Lemmas.Analysis.CornerRounding
import Canon.Lemmas.Manifold.RegularSublevelChart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The rounded handle

Let `x = ‖a‖` and `y = ‖b‖` for a point `(a, b)` of `ℂ × ℂ`.  A ball with the handle `y ≤ 1`
attached along `x = 1` looks near the handle like the region `1 ≤ x ∨ y ≤ 1` of the slab
`x < 5/4`; its corner is the torus `x = y = 1`.  Scaling `a` and `b` so that
`(x + y, x - y)` becomes `(x + y, L)`, with `L` the rounded coordinate of `CornerRounding`, is a
homeomorphism of `ℂ × ℂ`, smooth with bijective differential off the torus, equal to the identity
away from it, which carries that region onto a smooth domain, the rounded region.

## Main definitions

* `Kirby.HandleRounding.roundCorner`: the homeomorphism.
* `Kirby.HandleRounding.region`: the rounded region.

## Main results

* `Kirby.HandleRounding.roundCorner_mem_region_iff`, `Kirby.HandleRounding.injective_roundCorner`,
  `Kirby.HandleRounding.surjective_roundCorner`.
* `Kirby.HandleRounding.contDiffAt_roundCorner`,
  `Kirby.HandleRounding.bijective_fderiv_roundCorner`.
* `Kirby.HandleRounding.exists_domainChart`: the rounded region is a smooth domain.
-/

open Set Metric Filter CornerRounding Module
open scoped ContDiff Topology Manifold

noncomputable section

namespace Kirby.HandleRounding

/-- The sum of the two radii, less `2`. -/
def uCoord (q : ℂ × ℂ) : ℝ := ‖q.1‖ + ‖q.2‖ - 2

/-- The difference of the two radii. -/
def wCoord (q : ℂ × ℂ) : ℝ := ‖q.1‖ - ‖q.2‖

/-- The displacement of the two radii. -/
def push (q : ℂ × ℂ) : ℝ := shift (uCoord q) (wCoord q) / 2

/-- The rounding map. -/
def roundCorner (q : ℂ × ℂ) : ℂ × ℂ :=
  ((1 + push q * (max ‖q.1‖ (1 / 2))⁻¹) • q.1, (1 - push q * (max ‖q.2‖ (1 / 2))⁻¹) • q.2)

/-- The rounded region. -/
def region : Set (ℂ × ℂ) := {q | ‖q.1‖ < 5 / 4 ∧ 0 ≤ wCoord q + profile (uCoord q)}

/-- The displacement is nonnegative. -/
theorem push_nonneg (q : ℂ × ℂ) : 0 ≤ push q := div_nonneg (shift_nonneg _ _) two_pos.le

/-- The displacement is at most `3/2000`. -/
theorem push_le (q : ℂ × ℂ) : push q ≤ 3 / 2000 := by
  unfold push; linarith [shift_le_const (uCoord q) (wCoord q)]

/-- Where the displacement is nonzero both radii are within about `1/10` of `1`. -/
theorem near_of_push_ne_zero {q : ℂ × ℂ} (h : push q ≠ 0) :
    9 / 10 < ‖q.1‖ ∧ ‖q.1‖ < 109 / 100 ∧ 9 / 10 < ‖q.2‖ ∧ ‖q.2‖ < 109 / 100 := by
  have h1 : |uCoord q| < 3 / 2000 := lt_of_not_ge fun h1 => h (by
    rw [push, shift_eq_zero_of_horizontal h1, zero_div])
  have h2 : |wCoord q| < 3 / 20 := lt_of_not_ge fun h2 => h (by
    rw [push, shift_eq_zero_of_vertical h2, zero_div])
  rw [abs_lt] at h1 h2
  unfold uCoord at h1
  unfold wCoord at h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The displacement vanishes when either radius is away from `1`. -/
theorem push_eq_zero {q : ℂ × ℂ}
    (h : ‖q.1‖ ≤ 9 / 10 ∨ 109 / 100 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 9 / 10 ∨ 109 / 100 ≤ ‖q.2‖) : push q = 0 := by
  by_contra h0
  obtain ⟨h1, h2, h3, h4⟩ := near_of_push_ne_zero h0
  rcases h with h | h | h | h <;> linarith

/-- The rounding map fixes the points of zero displacement. -/
theorem roundCorner_eq_self {q : ℂ × ℂ} (h : push q = 0) : roundCorner q = q := by
  simp [roundCorner, h]

/-- Rounding increases the first radius by the displacement. -/
theorem norm_roundCorner_fst (q : ℂ × ℂ) : ‖(roundCorner q).1‖ = ‖q.1‖ + push q := by
  rcases eq_or_ne (push q) 0 with h | h
  · rw [roundCorner_eq_self h, h, add_zero]
  obtain ⟨h1, -, -, -⟩ := near_of_push_ne_zero h
  have h0 : (0 : ℝ) < ‖q.1‖ := lt_trans (by norm_num) h1
  rw [roundCorner, max_eq_left (le_trans (by norm_num) h1.le), norm_smul,
    Real.norm_of_nonneg (add_nonneg zero_le_one (mul_nonneg (push_nonneg q) (by positivity)))]
  field_simp

/-- Rounding decreases the second radius by the displacement. -/
theorem norm_roundCorner_snd (q : ℂ × ℂ) : ‖(roundCorner q).2‖ = ‖q.2‖ - push q := by
  rcases eq_or_ne (push q) 0 with h | h
  · rw [roundCorner_eq_self h, h, sub_zero]
  obtain ⟨-, -, h1, -⟩ := near_of_push_ne_zero h
  have h0 : (0 : ℝ) < ‖q.2‖ := lt_trans (by norm_num) h1
  have h2 : push q * ‖q.2‖⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h0]; linarith [push_le q]
  rw [roundCorner, max_eq_left (le_trans (by norm_num) h1.le), norm_smul,
    Real.norm_of_nonneg (sub_nonneg.2 h2)]
  field_simp

/-- Rounding keeps the sum of the radii. -/
theorem uCoord_roundCorner (q : ℂ × ℂ) : uCoord (roundCorner q) = uCoord q := by
  rw [uCoord, norm_roundCorner_fst, norm_roundCorner_snd, uCoord]; ring

/-- Rounding lifts the difference of the radii to the rounded coordinate. -/
theorem wCoord_roundCorner (q : ℂ × ℂ) : wCoord (roundCorner q) = lift (uCoord q) (wCoord q) := by
  rw [wCoord, norm_roundCorner_fst, norm_roundCorner_snd, lift, push, wCoord]; ring

/-- The corner region in the coordinates `u`, `w`. -/
theorem zero_le_wCoord_add_abs_iff (q : ℂ × ℂ) :
    0 ≤ wCoord q + |uCoord q| ↔ 1 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 1 := by
  unfold wCoord uCoord
  constructor
  · intro h
    by_contra h'
    push Not at h'
    rcases abs_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [h'.1, h'.2]
  · rintro (h | h) <;>
      linarith [le_abs_self (‖q.1‖ + ‖q.2‖ - 2), neg_le_abs (‖q.1‖ + ‖q.2‖ - 2)]

/-- Rounding keeps the slab where the first radius is below `5/4`. -/
theorem norm_roundCorner_fst_lt_iff (q : ℂ × ℂ) : ‖(roundCorner q).1‖ < 5 / 4 ↔ ‖q.1‖ < 5 / 4 := by
  rw [norm_roundCorner_fst]
  rcases eq_or_ne (push q) 0 with h | h
  · rw [h, add_zero]
  · obtain ⟨-, h2, -, -⟩ := near_of_push_ne_zero h
    exact iff_of_true (by linarith [push_le q]) (h2.trans_le (by norm_num))

/-- The rounded region is the image of the region with the corner. -/
theorem roundCorner_mem_region_iff (q : ℂ × ℂ) :
    roundCorner q ∈ region ↔ ‖q.1‖ < 5 / 4 ∧ (1 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 1) := by
  rw [region, mem_ofPred_eq, norm_roundCorner_fst_lt_iff, wCoord_roundCorner, uCoord_roundCorner,
    zero_le_lift_add_profile_iff, zero_le_wCoord_add_abs_iff]

/-- Away from the support of the displacement the rounded region is the cornered one. -/
theorem mem_region_iff_of_push_eq_zero {q : ℂ × ℂ} (h : push q = 0) :
    q ∈ region ↔ ‖q.1‖ < 5 / 4 ∧ (1 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 1) := by
  rw [← roundCorner_mem_region_iff, roundCorner_eq_self h]

/-- The rounding map is injective. -/
theorem injective_roundCorner : Function.Injective roundCorner := by
  intro q q' h
  have hu : uCoord q = uCoord q' := by rw [← uCoord_roundCorner q, h, uCoord_roundCorner]
  have hw : wCoord q = wCoord q' :=
    (strictMono_lift (uCoord q)).injective
      (by rw [← wCoord_roundCorner q, h, wCoord_roundCorner, hu])
  have hk : push q = push q' := by rw [push, push, hu, hw]
  have hx : ‖q.1‖ = ‖q'.1‖ := by
    unfold uCoord at hu; unfold wCoord at hw; linarith
  have hy : ‖q.2‖ = ‖q'.2‖ := by
    unfold uCoord at hu; unfold wCoord at hw; linarith
  rcases eq_or_ne (push q) 0 with h0 | h0
  · rwa [roundCorner_eq_self h0, roundCorner_eq_self (hk ▸ h0)] at h
  obtain ⟨h1, -, h3, -⟩ := near_of_push_ne_zero h0
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [roundCorner, ← hk, ← hx, ← hy] at e1 e2
  refine Prod.ext (smul_right_injective ℂ (ne_of_gt ?_) e1)
    (smul_right_injective ℂ (ne_of_gt ?_) e2)
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (push_nonneg q) (by positivity))
  · rw [max_eq_left (le_trans (by norm_num) h3.le), sub_pos, ← div_eq_mul_inv,
      div_lt_one (lt_of_le_of_lt (by norm_num) h3)]
    linarith [push_le q]

/-- The rounding map is surjective. -/
theorem surjective_roundCorner : Function.Surjective roundCorner := by
  intro p
  obtain ⟨w, hw⟩ := surjective_lift (uCoord p) (wCoord p)
  rcases eq_or_ne (shift (uCoord p) w) 0 with h0 | h0
  · rw [lift, h0, add_zero] at hw
    exact ⟨p, roundCorner_eq_self (by rw [push, ← hw, h0, zero_div])⟩
  have hu : |uCoord p| < 3 / 2000 := lt_of_not_ge fun h => h0 (shift_eq_zero_of_horizontal h w)
  have hw' : |w| < 3 / 20 := lt_of_not_ge fun h => h0 (shift_eq_zero_of_vertical h _)
  rw [abs_lt] at hu hw'
  set k := shift (uCoord p) w / 2 with hk
  have hk0 : 0 ≤ k := div_nonneg (shift_nonneg _ _) two_pos.le
  have hk1 : k ≤ 3 / 2000 := by rw [hk]; linarith [shift_le_const (uCoord p) w]
  set x := (uCoord p + 2 + w) / 2 with hx
  set y := (uCoord p + 2 - w) / 2 with hy
  have hx0 : 9 / 10 < x := by rw [hx]; linarith
  have hy0 : 9 / 10 < y := by rw [hy]; linarith
  have hpx : ‖p.1‖ = x + k := by
    rw [hx, hk]; rw [lift] at hw; simp only [uCoord, wCoord] at hw ⊢; linarith
  have hpy : ‖p.2‖ = y - k := by
    rw [hy, hk]; rw [lift] at hw; simp only [uCoord, wCoord] at hw ⊢; linarith
  have e1 : ‖(x / (x + k)) • p.1‖ = x := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_trans (by norm_num) hx0.le)
        (add_nonneg (le_trans (by norm_num) hx0.le) hk0)), hpx,
      div_mul_cancel₀ _ (by linarith)]
  have e2 : ‖(y / (y - k)) • p.2‖ = y := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), hpy,
      div_mul_cancel₀ _ (by linarith)]
  refine ⟨((x / (x + k)) • p.1, (y / (y - k)) • p.2), ?_⟩
  have hu' : uCoord ((x / (x + k)) • p.1, (y / (y - k)) • p.2) = uCoord p := by
    rw [uCoord, e1, e2, hx, hy]; ring
  have hw'' : wCoord ((x / (x + k)) • p.1, (y / (y - k)) • p.2) = w := by
    rw [wCoord, e1, e2, hx, hy]; ring
  rw [roundCorner, push, hu', hw'', ← hk, e1, e2, max_eq_left (le_trans (by norm_num) hx0.le),
    max_eq_left (by linarith),
    smul_smul, smul_smul]
  have hxk : x + k ≠ 0 := by linarith
  have hyk : y - k ≠ 0 := by linarith
  have f1 : (1 + k * x⁻¹) * (x / (x + k)) = 1 := by
    field_simp
  have f2 : (1 - k * y⁻¹) * (y / (y - k)) = 1 := by
    field_simp
  rw [f1, f2, one_smul, one_smul]

/-- The displacement is continuous. -/
theorem continuous_push : Continuous push :=
  (continuous_shift.comp (((continuous_fst.norm.add continuous_snd.norm).sub
    continuous_const).prodMk
    (continuous_fst.norm.sub continuous_snd.norm))).div_const 2

/-- The rounding map is continuous. -/
theorem continuous_roundCorner : Continuous roundCorner := by
  have h : ∀ {f : ℂ × ℂ → ℂ}, Continuous f →
      Continuous fun q => push q * (max ‖f q‖ (1 / 2))⁻¹ := fun hf =>
    continuous_push.mul ((hf.norm.max continuous_const).inv₀ fun q =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne')
  exact ((continuous_const.add (h continuous_fst)).smul continuous_fst).prodMk
    ((continuous_const.sub (h continuous_snd)).smul continuous_snd)

/-- Near a point with a small radius the rounding map is the identity. -/
theorem roundCorner_eventuallyEq_id {q : ℂ × ℂ} (h : ‖q.1‖ < 9 / 10 ∨ ‖q.2‖ < 9 / 10) :
    roundCorner =ᶠ[𝓝 q] id := by
  rcases h with h | h
  · filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds h] with p hp
    exact roundCorner_eq_self (push_eq_zero (Or.inl (le_of_lt hp)))
  · filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h] with p hp
    exact roundCorner_eq_self (push_eq_zero (Or.inr (Or.inr (Or.inl (le_of_lt hp)))))

/-- The first radius is smooth away from its zero. -/
theorem contDiffAt_norm_fst {q : ℂ × ℂ} (h : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q :=
  (contDiffAt_norm ℝ h).comp q contDiffAt_fst

/-- The second radius is smooth away from its zero. -/
theorem contDiffAt_norm_snd {q : ℂ × ℂ} (h : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.2‖) q :=
  (contDiffAt_norm ℝ h).comp q contDiffAt_snd

/-- The coordinates `u`, `w` vanish together only on the torus. -/
theorem coord_ne_zero {q : ℂ × ℂ} (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    uCoord q ≠ 0 ∨ wCoord q ≠ 0 := by
  by_contra h'
  push Not at h'
  obtain ⟨h1, h2⟩ := h'
  unfold uCoord at h1
  unfold wCoord at h2
  exact h ⟨by linarith, by linarith⟩

/-- Off the torus, where both radii are large, the rounding map has the formula with the radii
and no cut-off. -/
theorem roundCorner_eventuallyEq {q : ℂ × ℂ} (h1 : 1 / 2 < ‖q.1‖) (h2 : 1 / 2 < ‖q.2‖) :
    roundCorner =ᶠ[𝓝 q] fun p =>
      ((1 + push p * ‖p.1‖⁻¹) • p.1, (1 - push p * ‖p.2‖⁻¹) • p.2) := by
  filter_upwards [((isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_const continuous_snd.norm)).mem_nhds ⟨h1, h2⟩] with p hp
  rw [roundCorner, max_eq_left (le_of_lt hp.1), max_eq_left (le_of_lt hp.2)]

/-- The displacement is smooth off the torus and the two axes. -/
theorem contDiffAt_push {q : ℂ × ℂ} (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0)
    (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) : ContDiffAt ℝ ∞ push q := by
  have hu : ContDiffAt ℝ ∞ (fun p => (uCoord p, wCoord p)) q :=
    (((contDiffAt_norm_fst h1).add (contDiffAt_norm_snd h2)).sub contDiffAt_const).prodMk
      ((contDiffAt_norm_fst h1).sub (contDiffAt_norm_snd h2))
  exact ((contDiffAt_shift (coord_ne_zero h)).comp q hu).div_const 2

/-- A complex number of modulus above `1/2` is not zero. -/
theorem ne_zero_of_lt_norm {a : ℂ} (h : 1 / 2 < ‖a‖) : a ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  norm_num at h

/-- The rounding map is smooth off the torus. -/
theorem contDiffAt_roundCorner {q : ℂ × ℂ} (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    ContDiffAt ℝ ∞ roundCorner q := by
  by_cases hs : ‖q.1‖ < 9 / 10 ∨ ‖q.2‖ < 9 / 10
  · exact contDiffAt_id.congr_of_eventuallyEq (roundCorner_eventuallyEq_id hs)
  push Not at hs
  have h1 : 1 / 2 < ‖q.1‖ := by linarith [hs.1]
  have h2 : 1 / 2 < ‖q.2‖ := lt_of_lt_of_le (by norm_num) hs.2
  have n1 := ne_zero_of_lt_norm h1
  have n2 := ne_zero_of_lt_norm h2
  have hk := contDiffAt_push n1 n2 h
  refine ContDiffAt.congr_of_eventuallyEq ?_ (roundCorner_eventuallyEq h1 h2)
  exact ((contDiffAt_const.add (hk.mul ((contDiffAt_norm_fst n1).inv
    (norm_ne_zero_iff.2 n1)))).smul contDiffAt_fst).prodMk
    ((contDiffAt_const.sub (hk.mul ((contDiffAt_norm_snd n2).inv
      (norm_ne_zero_iff.2 n2)))).smul contDiffAt_snd)

/-- The differential of the rounding map is bijective off the torus. -/
theorem bijective_fderiv_roundCorner {q : ℂ × ℂ} (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    Function.Bijective (fderiv ℝ roundCorner q) := by
  suffices hinj : Function.Injective (fderiv ℝ roundCorner q) from
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ roundCorner q).toLinearMap)).1 hinj⟩
  by_cases hs : ‖q.1‖ < 9 / 10 ∨ ‖q.2‖ < 9 / 10
  · rw [(roundCorner_eventuallyEq_id hs).fderiv_eq, fderiv_id]
    exact fun v w e => e
  push Not at hs
  have h1 : 1 / 2 < ‖q.1‖ := by linarith [hs.1]
  have h2 : 1 / 2 < ‖q.2‖ := by linarith [hs.2]
  have n1 := ne_zero_of_lt_norm h1
  have n2 := ne_zero_of_lt_norm h2
  set x := ‖q.1‖ with hx
  set y := ‖q.2‖ with hy
  -- the differentials of the radii
  have hX : HasFDerivAt (fun p : ℂ × ℂ => ‖p.1‖) (fderiv ℝ (fun p : ℂ × ℂ => ‖p.1‖) q) q :=
    ((contDiffAt_norm_fst n1).differentiableAt (by simp)).hasFDerivAt
  have hY : HasFDerivAt (fun p : ℂ × ℂ => ‖p.2‖) (fderiv ℝ (fun p : ℂ × ℂ => ‖p.2‖) q) q :=
    ((contDiffAt_norm_snd n2).differentiableAt (by simp)).hasFDerivAt
  set DX := fderiv ℝ (fun p : ℂ × ℂ => ‖p.1‖) q
  set DY := fderiv ℝ (fun p : ℂ × ℂ => ‖p.2‖) q
  set S := fderiv ℝ (fun p : ℝ × ℝ => shift p.1 p.2) (uCoord q, wCoord q) with hSdef
  have hS : HasFDerivAt (fun p : ℝ × ℝ => shift p.1 p.2) S (uCoord q, wCoord q) :=
    ((contDiffAt_shift (coord_ne_zero h)).differentiableAt (by simp)).hasFDerivAt
  have hK : HasFDerivAt push ((2 : ℝ)⁻¹ • S.comp ((DX + DY).prod (DX - DY))) q := by
    have hu : HasFDerivAt uCoord (DX + DY) q := (hX.add hY).sub_const 2
    have hw : HasFDerivAt wCoord (DX - DY) q := hX.sub hY
    exact ((hS.comp q (hu.prodMk hw)).const_smul (2 : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun p => by simp [push, div_eq_inv_mul])
  set DK := (2 : ℝ)⁻¹ • S.comp ((DX + DY).prod (DX - DY)) with hDK
  -- the slope of the rounded coordinate
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_lift_pos (coord_ne_zero h)
  have hd1 : HasDerivAt (fun w => shift (uCoord q) w) (S (0, 1)) (wCoord q) := by
    have hp : HasDerivAt (fun w : ℝ => (uCoord q, w)) ((0 : ℝ), (1 : ℝ)) (wCoord q) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact hS.comp_hasDerivAt (wCoord q) hp
  have hd2 : d = 1 + S (0, 1) := hd'.unique ((hasDerivAt_id _).add hd1)
  have hF := ((hasFDerivAt_const (1 : ℝ) q).add
    (hK.mul ((hasDerivAt_inv (norm_ne_zero_iff.2 n1)).comp_hasFDerivAt q hX))).smul
      (hasFDerivAt_fst (𝕜 := ℝ))
  have hG := ((hasFDerivAt_const (1 : ℝ) q).sub
    (hK.mul ((hasDerivAt_inv (norm_ne_zero_iff.2 n2)).comp_hasFDerivAt q hY))).smul
      (hasFDerivAt_snd (𝕜 := ℝ))
  have hR := (hF.prodMk hG).congr_of_eventuallyEq (roundCorner_eventuallyEq h1 h2)
  rw [injective_iff_map_eq_zero]
  intro v hv
  -- the radii of the image
  have hRd : HasFDerivAt roundCorner (fderiv ℝ roundCorner q) q :=
    ((contDiffAt_roundCorner h).differentiableAt (by simp)).hasFDerivAt
  have m1 : (DX + DK) v = 0 := by
    have hne : (roundCorner q).1 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_roundCorner_fst]; linarith [push_nonneg q, (show 1 / 2 < x from h1)])
    have hn := (((contDiffAt_norm ℝ hne (n := ∞)).differentiableAt (by simp)).hasFDerivAt.comp q
      hRd.fst).congr_of_eventuallyEq (f₁ := fun p => ‖p.1‖ + push p)
      (Eventually.of_forall fun p => (norm_roundCorner_fst p).symm)
    rw [(hX.add hK).unique hn]
    simp [hv]
  have m2 : (DY - DK) v = 0 := by
    have hne : (roundCorner q).2 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_roundCorner_snd]; linarith [push_le q, (show 1 / 2 < y from h2)])
    have hn := (((contDiffAt_norm ℝ hne (n := ∞)).differentiableAt (by simp)).hasFDerivAt.comp q
      hRd.snd).congr_of_eventuallyEq (f₁ := fun p => ‖p.2‖ - push p)
      (Eventually.of_forall fun p => (norm_roundCorner_snd p).symm)
    rw [(hY.sub hK).unique hn]
    simp [hv]
  simp only [add_apply, sub_apply] at m1 m2
  have hu0 : DX v + DY v = 0 := by linarith
  have hKv : DK v = 2⁻¹ * ((DX v - DY v) * S (0, 1)) := by
    have e : (DX v + DY v, DX v - DY v) = (DX v - DY v) • ((0 : ℝ), (1 : ℝ)) := by
      rw [hu0]; simp
    simp only [hDK, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, smul_eq_mul]
    rw [e, map_smul, smul_eq_mul]
  have hw0 : (DX v - DY v) * d = 0 := by rw [hd2]; linarith
  have hX0 : DX v = 0 := by
    have := (mul_eq_zero.1 hw0).resolve_right hd.ne'
    linarith
  have hY0 : DY v = 0 := by linarith
  have hK0 : DK v = 0 := by linarith
  rw [hR.fderiv] at hv
  have hc1 : (1 : ℝ) + push q * ‖q.1‖⁻¹ ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (push_nonneg q) (by positivity))).ne'
  have hc2 : (1 : ℝ) - push q * ‖q.2‖⁻¹ ≠ 0 := by
    refine (sub_pos.2 ?_).ne'
    rw [← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 n2)]
    linarith [push_le q, (show 1 / 2 < y from h2)]
  have e1 := congrArg Prod.fst hv
  have e2 := congrArg Prod.snd hv
  simp [hX0, hY0, hK0] at e1 e2
  exact Prod.ext (e1.resolve_left (mod_cast hc1)) (e2.resolve_left (mod_cast hc2))

/-- The defining function of the rounded region is continuous. -/
theorem continuous_regionFun : Continuous fun q => wCoord q + profile (uCoord q) :=
  (continuous_fst.norm.sub continuous_snd.norm).add (contDiff_profile.continuous.comp
    ((continuous_fst.norm.add continuous_snd.norm).sub continuous_const))

/-- The derivative of the modulus along the ray through `a` is `‖a‖`. -/
theorem hasDerivAt_norm_smul (a : ℂ) :
    HasDerivAt (fun t : ℝ => ‖(1 + t) • a‖) ‖a‖ 0 := by
  have h : (fun t : ℝ => ‖(1 + t) • a‖) =ᶠ[𝓝 0] fun t => (1 + t) * ‖a‖ := by
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    rw [norm_smul, Real.norm_of_nonneg (neg_le_iff_add_nonneg'.1 ht.le)]
  have := (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖a‖).congr_of_eventuallyEq h
  simpa using this

/-- The rounded region is a smooth domain of `ℂ × ℂ`. -/
theorem exists_domainChart (q : region) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) region, (q : ℂ × ℂ) ∈ c.source := by
  obtain ⟨⟨a, b⟩, hq1, hq2⟩ := q
  have hV : finrank ℝ (ℂ × ℂ) = 4 := by rw [finrank_prod, Complex.finrank_real_complex]
  rcases eq_or_lt_of_le hq2 with h0 | h0
  swap
  · refine Manifold.DomainChart.exists_of_mem_interior hV (mem_interior.2
      ⟨{p | ‖p.1‖ < 5 / 4 ∧ 0 < wCoord p + profile (uCoord p)}, fun p hp => ⟨hp.1, hp.2.le⟩,
        (isOpen_lt continuous_fst.norm continuous_const).inter
          (isOpen_lt continuous_const continuous_regionFun), hq1, h0⟩)
  dsimp only at hq1 hq2
  have h0' : wCoord (a, b) + profile (uCoord (a, b)) = 0 := h0.symm
  have hS : 0 ≤ wCoord (a, b) + |uCoord (a, b)| := by
    linarith [profile_le_abs (uCoord (a, b))]
  have hb9 : 9 / 10 < ‖b‖ := by
    by_contra hb
    push Not at hb
    rcases lt_or_ge |uCoord (a, b)| (3 / 2000) with hu | hu
    · have hw : |wCoord (a, b)| ≤ 3 / 2000 := by
        rw [abs_le]
        rw [abs_lt] at hu
        have := profile_le_abs (uCoord (a, b))
        have h5 : 0 ≤ profile (uCoord (a, b)) :=
          mul_nonneg (sub_nonneg.2 (window_le_one _)) (abs_nonneg _)
        constructor <;> linarith [abs_le.2 (⟨hu.1.le, hu.2.le⟩ :
          -(3 / 2000) ≤ uCoord (a, b) ∧ uCoord (a, b) ≤ 3 / 2000)]
      simp only [uCoord, wCoord] at hu hw
      rw [abs_lt] at hu
      rw [abs_le] at hw
      linarith [hu.1, hw.2]
    · rw [profile_eq_abs hu] at h0'
      simp only [wCoord, uCoord] at h0'
      linarith [neg_le_abs (‖a‖ + ‖b‖ - 2), norm_nonneg a]
  by_cases ha : ‖a‖ < 9 / 10
  · -- near the free side of the handle
    have hb : ‖b‖ = 1 := by
      rcases lt_or_ge |uCoord (a, b)| (3 / 2000) with hu | hu
      · exfalso
        have h5 : 0 ≤ profile (uCoord (a, b)) :=
          mul_nonneg (sub_nonneg.2 (window_le_one _)) (abs_nonneg _)
        have := profile_le_abs (uCoord (a, b))
        simp only [wCoord, uCoord] at hu h0' h5 this
        rw [abs_lt] at hu
        linarith [abs_le.2 (⟨hu.1.le, hu.2.le⟩ :
          -(3 / 2000) ≤ ‖a‖ + ‖b‖ - 2 ∧ ‖a‖ + ‖b‖ - 2 ≤ 3 / 2000)]
      · rw [profile_eq_abs hu] at h0'
        simp only [wCoord, uCoord] at h0'
        rcases abs_cases (‖a‖ + ‖b‖ - 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
    set O : Set (ℂ × ℂ) := {p | ‖p.1‖ < 9 / 10 ∧ 1 / 2 < ‖p.2‖ ∧ ‖p.2‖ < 105 / 100}
    refine Manifold.DomainChart.exists_of_regular hV (O := O) ?_
      ⟨ha, by rw [hb]; norm_num, by rw [hb]; norm_num⟩ (F := fun p => 1 - ‖p.2‖) ?_ ?_ ?_
    · exact (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd.norm).inter
          (isOpen_lt continuous_snd.norm continuous_const))
    · exact fun p hp => (contDiffAt_const.sub
        (contDiffAt_norm_snd (ne_zero_of_lt_norm hp.2.1))).contDiffWithinAt
    · intro h
      have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; norm_num)
      have hd : HasDerivAt (fun t : ℝ => (a, (1 + t) • b)) ((0 : ℂ), b) 0 := by
        refine (hasDerivAt_const _ _).prodMk ?_
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const b
      have h1 := ((contDiffAt_const.sub (contDiffAt_norm_snd (q := (a, b)) hb0)).differentiableAt
        (n := ∞) (by simp)).hasFDerivAt (f := fun p : ℂ × ℂ => 1 - ‖p.2‖)
      have h2 := (h ▸ h1).comp_hasDerivAt_of_eq (0 : ℝ) hd (by simp)
      have h3 := ((hasDerivAt_norm_smul b).const_sub 1).unique
        (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl))
      rw [hb] at h3
      norm_num at h3
    · intro p hp
      rw [mem_region_iff_of_push_eq_zero (push_eq_zero (Or.inl hp.1.le))]
      constructor
      · rintro ⟨-, h | h⟩ <;> linarith [hp.1]
      · intro h; exact ⟨by linarith [hp.1], Or.inr (sub_nonneg.1 h)⟩
  · -- both radii are large
    push Not at ha
    set O : Set (ℂ × ℂ) := {p | ‖p.1‖ < 5 / 4 ∧ 1 / 2 < ‖p.1‖ ∧ 1 / 2 < ‖p.2‖}
    have hF : ∀ p : ℂ × ℂ, 1 / 2 < ‖p.1‖ → 1 / 2 < ‖p.2‖ →
        ContDiffAt ℝ ∞ (fun p => wCoord p + profile (uCoord p)) p := fun p h1 h2 =>
      ((contDiffAt_norm_fst (ne_zero_of_lt_norm h1)).sub
        (contDiffAt_norm_snd (ne_zero_of_lt_norm h2))).add (contDiff_profile.contDiffAt.comp p
          (((contDiffAt_norm_fst (ne_zero_of_lt_norm h1)).add
            (contDiffAt_norm_snd (ne_zero_of_lt_norm h2))).sub contDiffAt_const))
    refine Manifold.DomainChart.exists_of_regular hV (O := O) ?_
      ⟨hq1, lt_of_lt_of_le (by norm_num) ha, lt_of_le_of_lt (by norm_num) hb9⟩
          (F := fun p => wCoord p + profile (uCoord p)) ?_ ?_ ?_
    · exact (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt continuous_const continuous_fst.norm).inter
          (isOpen_lt continuous_const continuous_snd.norm))
    · exact fun p hp => (hF p hp.2.1 hp.2.2).contDiffWithinAt
    · intro h
      have ha0 : a ≠ 0 := ne_zero_of_lt_norm (by linarith)
      have hb0 : b ≠ 0 := ne_zero_of_lt_norm (lt_of_le_of_lt (by norm_num) hb9)
      have h1 := ((hF (a, b) (lt_of_lt_of_le (by norm_num) ha)
          (lt_of_le_of_lt (by norm_num) hb9)).differentiableAt
          (by simp)).hasFDerivAt
      have hP : HasDerivAt profile (deriv profile (uCoord (a, b))) (uCoord (a, b)) :=
        (contDiff_profile.differentiable (by simp) _).hasDerivAt
      have da : HasDerivAt (fun t : ℝ => ((1 + t) • a, b)) (a, (0 : ℂ)) 0 := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const a
      have db : HasDerivAt (fun t : ℝ => (a, (1 + t) • b)) ((0 : ℂ), b) 0 := by
        refine (hasDerivAt_const _ _).prodMk ?_
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const b
      have ea := ((hasDerivAt_norm_smul a).sub_const ‖b‖).add
        (hP.comp_of_eq (0 : ℝ) (((hasDerivAt_norm_smul a).add_const ‖b‖).sub_const 2)
          (by simp [uCoord]))
      have eb := ((hasDerivAt_norm_smul b).const_sub ‖a‖).add
        (hP.comp_of_eq (0 : ℝ) (((hasDerivAt_norm_smul b).const_add ‖a‖).sub_const 2)
          (by simp [uCoord]))
      have za := (h ▸ h1).comp_hasDerivAt_of_eq (0 : ℝ) da (by simp)
      have zb := (h ▸ h1).comp_hasDerivAt_of_eq (0 : ℝ) db (by simp)
      have i1 := ea.unique (za.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl))
      have i2 := eb.unique (zb.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl))
      simp at i1 i2
      have a1 : (1 + deriv profile (uCoord (a, b))) * ‖a‖ = 0 := by linarith
      have b1 : (deriv profile (uCoord (a, b)) - 1) * ‖b‖ = 0 := by linarith
      have a2 := (mul_eq_zero.1 a1).resolve_right (norm_ne_zero_iff.2 ha0)
      have b2 := (mul_eq_zero.1 b1).resolve_right (norm_ne_zero_iff.2 hb0)
      linarith
    · exact fun p hp => ⟨fun h => h.2, fun h => ⟨hp.1, h⟩⟩

end Kirby.HandleRounding

end
