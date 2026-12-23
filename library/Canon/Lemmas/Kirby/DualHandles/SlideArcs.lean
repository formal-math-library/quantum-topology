/-
The arcs along which the strands of a slide are rounded.
-/
import Canon.Lemmas.Kirby.DualHandles.SlideBlend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The arcs of a slide

A straight strand is rounded to the smooth strand; the slid strand is flattened, then straightened
to the rising polygon.  Each combination along these three steps is a family of disjoint rising
arcs in the box.  At one height the slid strands and the polygons have their offsets in the same
order along the direction that turns twice.

## Main definitions

* `Kirby.DualHandles.helixHoriz`, `Kirby.DualHandles.handR3`, `Kirby.DualHandles.Strand.smoothArc`,
  `Kirby.DualHandles.Strand.slidArc`, `Kirby.DualHandles.Strand.flatArc`,
  `Kirby.DualHandles.Strand.polyArc`.

## Main results

* `Kirby.DualHandles.IsNormal.strandArcs_round`, `Kirby.DualHandles.IsNormal.strandArcs_flatten`,
  `Kirby.DualHandles.IsNormal.strandArcs_straighten`.
-/

open Real PolyLink
open scoped ContDiff

noncomputable section

namespace Kirby.DualHandles

/-! ### Directions -/

/-- The pairing is additive. -/
theorem planeDot_add (p q e : ℂ) : planeDot (p + q) e = planeDot p e + planeDot q e := by
  simp [planeDot]
  ring

/-- The pairing is homogeneous. -/
theorem planeDot_smul (c : ℝ) (p e : ℂ) : planeDot (c • p) e = c * planeDot p e := by
  simp [planeDot]
  ring

/-- The pairing of two directions. -/
theorem planeDot_unitDir (a b : ℝ) : planeDot (unitDir a) (unitDir b) = cos (a - b) := by
  simp [planeDot, unitDir, Real.cos_sub]

/-- The pairing with a direction changes slowly with its angle. -/
theorem abs_planeDot_unitDir_sub_le (p : ℂ) (a b : ℝ) :
    |planeDot p (unitDir a) - planeDot p (unitDir b)| ≤ (|p.re| + |p.im|) * |a - b| := by
  have e : planeDot p (unitDir a) - planeDot p (unitDir b) =
      p.re * (cos a - cos b) + p.im * (sin a - sin b) := by
    simp [planeDot, unitDir]
    ring
  rw [e, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  · exact Real.abs_cos_sub_cos_le a b
  · exact Real.abs_sin_sub_sin_le a b

/-- A pairing above `2/5` with a short vector means outside the inner cylinder. -/
theorem sq_gt_of_lt_planeDot {p e : ℂ} (he : ‖e‖ ≤ 1) (h : 2 / 5 < planeDot p e) :
    4 / 25 < ‖p‖ ^ 2 := by
  have h1 := (le_abs_self _).trans (abs_planeDot_le p e)
  have h2 : ‖p‖ * ‖e‖ ≤ ‖p‖ := mul_le_of_le_one_right (norm_nonneg _) he
  nlinarith [norm_nonneg p]

/-- Directions multiply by adding the angles. -/
theorem unitDir_natCast_mul (k : ℕ) (a : ℝ) : unitDir (k * a) = unitDir a ^ k := by
  induction k with
  | zero => simp [unitDir, Complex.ext_iff]
  | succ k ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;>
      simp [unitDir, add_mul, Real.cos_add, Real.sin_add]
    ring

/-- A power of `I` is a direction. -/
theorem I_pow_eq_unitDir (k : ℕ) : Complex.I ^ k = unitDir (k * (π / 2)) := by
  rw [unitDir_natCast_mul]
  congr 1
  simp [unitDir, Complex.ext_iff]

/-! ### The rising polygon -/

/-- The centre of the polygon at its `k`-th vertex. -/
def helixCentre : ℕ → ℂ
  | 1 => ⟨191 / 500, 191 / 500⟩
  | 2 => ⟨0, 27 / 50⟩
  | 3 => ⟨-(191 / 500), 191 / 500⟩
  | 4 => ⟨-(27 / 50), 0⟩
  | 5 => ⟨-(191 / 500), -(191 / 500)⟩
  | 6 => ⟨0, -(27 / 50)⟩
  | 7 => ⟨191 / 500, -(191 / 500)⟩
  | _ => ⟨27 / 50, 0⟩

/-- The horizontal part of the `k`-th vertex of the polygon of a strand. -/
def helixVertex (x : ℤ) (k : ℕ) : ℂ :=
  helixCentre k + (((x : ℝ) - 540000) / 1000000) • Complex.I ^ k

/-- The horizontal part of the polygon of a strand at a level. -/
def helixHoriz (x : ℤ) (σ : ℝ) : ℂ :=
  helixVertex x 0 + ∑ k ∈ Finset.range 8,
    max 0 (min 1 (16 * σ + 4 - k)) • (helixVertex x (k + 1) - helixVertex x k)

/-- The polygon of clamped increments on one of its segments. -/
theorem sum_clamp_eq (V : ℕ → ℂ) {n k : ℕ} (hk : k < n) {t u : ℝ}
    (ht : max 0 (min 1 (t - k)) = u) (hlo : ∀ j < k, max 0 (min 1 (t - (j : ℕ))) = 1)
    (hhi : ∀ j, k < j → j < n → max 0 (min 1 (t - (j : ℕ))) = 0) :
    V 0 + ∑ j ∈ Finset.range n, max 0 (min 1 (t - j)) • (V (j + 1) - V j) =
      (1 - u) • V k + u • V (k + 1) := by
  have h : ∀ j ∈ Finset.range n, max 0 (min 1 (t - j)) • (V (j + 1) - V j) =
      (if j ∈ Finset.range k then V (j + 1) - V j else 0) +
        if j = k then u • (V (k + 1) - V k) else 0 := by
    intro j hj
    rcases lt_trichotomy j k with h | h | h
    · rw [hlo j h, one_smul, if_pos (Finset.mem_range.2 h), if_neg h.ne, add_zero]
    · rw [h, ht, if_neg (by simp), if_pos rfl, zero_add]
    · rw [hhi j h (Finset.mem_range.1 hj), zero_smul, if_neg (by simp [h.le]), if_neg h.ne',
        add_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hk),
    Finset.inter_eq_right.2 (Finset.range_subset_range.2 hk.le), Finset.sum_range_sub]
  module

/-- The segment of a level in polygons of eight clamped increments, with the angle. -/
theorem exists_clamp_segment (σ : ℝ) : ∃ k < 8, ∃ u ∈ Set.Icc (0 : ℝ) 1,
    (∀ V : ℕ → ℂ, V 0 + ∑ j ∈ Finset.range 8,
      max 0 (min 1 (16 * σ + 4 - j)) • (V (j + 1) - V j) = (1 - u) • V k + u • V (k + 1)) ∧
      rampAngle σ = (k + u) * (π / 4) := by
  set t := 16 * σ + 4 with ht
  have hr : rampAngle σ = 2 * π * max 0 (min 1 (t / 8)) := by
    rw [rampAngle, ht]
    ring_nf
  rcases le_or_gt t 0 with h0 | h0
  · refine ⟨0, by norm_num, 0, ⟨le_rfl, zero_le_one⟩, fun V => ?_, ?_⟩
    · exact sum_clamp_eq V (by norm_num)
        (max_eq_left ((min_le_right _ _).trans (by simpa using h0))) (by simp)
        (fun j hj _ => max_eq_left ((min_le_right _ _).trans
          (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])))
    · rw [hr, max_eq_left ((min_le_right _ _).trans (by linarith))]
      simp
  rcases le_or_gt 8 t with h8 | h8
  · refine ⟨7, by norm_num, 1, ⟨zero_le_one, le_rfl⟩, fun V => ?_, ?_⟩
    · refine sum_clamp_eq V (by norm_num) ?_ (fun j hj => ?_)
        (fun j hj hj' => absurd hj (by omega))
      · rw [min_eq_left (by norm_num; linarith), max_eq_right zero_le_one]
      · have : (j : ℝ) + 1 ≤ 7 := by exact_mod_cast hj
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · rw [hr, min_eq_left (by linarith), max_eq_right zero_le_one]
      norm_num
      ring
  · have hk := Nat.floor_le h0.le
    have hk' := Nat.lt_floor_add_one t
    set k := ⌊t⌋₊
    have hk8 : k < 8 := by
      have : (k : ℝ) < (8 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨k, hk8, t - k, ⟨by linarith, by linarith⟩, fun V => ?_, ?_⟩
    · refine sum_clamp_eq V hk8 ?_ (fun j hj => ?_)
        (fun j hj _ => ?_)
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
        rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    · rw [hr, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring

/-- **The segment of a level**: the polygons of all strands and the angle. -/
theorem exists_helix_segment (σ : ℝ) : ∃ k < 8, ∃ u ∈ Set.Icc (0 : ℝ) 1,
    (∀ x, helixHoriz x σ = (1 - u) • helixVertex x k + u • helixVertex x (k + 1)) ∧
      rampAngle σ = (k + u) * (π / 4) := by
  obtain ⟨k, hk, u, hu, h, hr⟩ := exists_clamp_segment σ
  exact ⟨k, hk, u, hu, fun x => h (helixVertex x), hr⟩

/-- Outside the middle quarters the polygon is the strand. -/
theorem helixHoriz_of_le_abs (x : ℤ) {σ : ℝ} (h : 1 / 4 ≤ |σ|) :
    helixHoriz x σ = ((x / 1000000 : ℝ) : ℂ) := by
  have h0 : helixVertex x 0 = ((x / 1000000 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [helixVertex, helixCentre]
    ring
  rw [← h0, helixHoriz]
  rcases le_abs.1 h with h | h
  · rw [Finset.sum_congr rfl fun k hk => by
      have : (k : ℝ) + 1 ≤ 8 := by exact_mod_cast Finset.mem_range.1 hk
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ 16 * σ + 4 - k), max_eq_right zero_le_one,
        one_smul],
      Finset.sum_range_sub]
    simp [helixVertex, helixCentre, pow_succ]
  · rw [Finset.sum_eq_zero fun k _ => ?_, add_zero]
    rw [max_eq_left ((min_le_right _ _).trans ?_), zero_smul]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The polygon is continuous. -/
theorem continuous_helixHoriz (x : ℤ) : Continuous (helixHoriz x) := by
  unfold helixHoriz
  fun_prop

/-- The centres lie on the axes and diagonals, a little more than `27/50` out. -/
theorem exists_helixCentre_eq {k : ℕ} (hk : k ≤ 8) :
    ∃ ρ ∈ Set.Icc (27 / 50 : ℝ) (541 / 1000), helixCentre k = ρ • unitDir (k * (π / 4)) := by
  have h2 : √(2 : ℝ) ∈ Set.Icc (141421 / 100000 : ℝ) (141423 / 100000) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨if Even k then 27 / 50 else 191 / 500 * √2, ?_, ?_⟩
  · split_ifs
    · norm_num
    · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · have hω : unitDir (π / 4) ^ 2 = Complex.I := by
      rw [← unitDir_natCast_mul, show ((2 : ℕ) : ℝ) * (π / 4) = π / 2 by push_cast; ring]
      simp [unitDir, Complex.ext_iff]
    rw [unitDir_natCast_mul,
      show unitDir (π / 4) ^ k = Complex.I ^ (k / 2) * unitDir (π / 4) ^ (k % 2) by
        rw [← hω, ← pow_mul, ← pow_add, Nat.div_add_mod]]
    interval_cases k <;>
      simp [helixCentre, unitDir, pow_succ, Nat.even_iff, Complex.ext_iff] <;>
      linarith [hs]

/-- The offsets turn with the vertices, the difference of two strands along the offsets. -/
theorem helixHoriz_sub {x x' : ℤ} {σ u : ℝ} {k : ℕ}
    (h : ∀ x, helixHoriz x σ = (1 - u) • helixVertex x k + u • helixVertex x (k + 1)) :
    helixHoriz x σ - helixHoriz x' σ =
      (((x : ℝ) - x') / 1000000) • ((1 - u) • Complex.I ^ k + u • Complex.I ^ (k + 1)) := by
  rw [h, h, helixVertex, helixVertex, helixVertex, helixVertex]
  module

/-- The chord of a quarter turn against the direction at the same share of it. -/
theorem half_le_chord {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ (1 - u) * cos (u * (π / 2)) + u * cos ((1 - u) * (π / 2)) := by
  have key : ∀ v : ℝ, v ∈ Set.Icc (0 : ℝ) 1 → v ≤ cos ((1 - v) * (π / 2)) := fun v hv => by
    have h := Real.mul_le_sin (x := v * (π / 2)) (by nlinarith [Real.pi_pos, hv.1])
      (by nlinarith [Real.pi_pos, hv.2])
    rw [show 2 / π * (v * (π / 2)) = v by field_simp] at h
    rwa [show (1 - v) * (π / 2) = π / 2 - v * (π / 2) by ring, Real.cos_pi_div_two_sub]
  have h1 := key (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [sub_sub_cancel] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hu.2),
    mul_le_mul_of_nonneg_left (key u hu) hu.1, sq_nonneg (2 * u - 1)]

/-- Two strands at one level are in the same order, slid or along the polygon, for some short
vector. -/
theorem exists_order {σ : ℝ} (hσ : |σ| ≤ 1) : ∃ e : ℂ, ‖e‖ ≤ 1 ∧
    ∀ x x' : ℤ, 535000 ≤ x ∧ x ≤ 545000 → 535000 ≤ x' ∧ x' ≤ 545000 → x' < x →
      planeDot (slideFlat x' σ) e < planeDot (slideFlat x σ) e ∧
        planeDot (helixHoriz x' σ) e < planeDot (helixHoriz x σ) e := by
  obtain ⟨k, -, u, hu, hP, hramp⟩ := exists_helix_segment σ
  set e : ℂ := (1 - u) • Complex.I ^ k + u • Complex.I ^ (k + 1) with he
  have hn : ‖e‖ ≤ 1 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
    simp
  have h47 : 47 / 100 ≤ planeDot e (unitDir (2 * slideTurn σ)) := by
    have hd : ∀ j : ℕ, |planeDot (Complex.I ^ j) (unitDir (2 * slideTurn σ)) -
        planeDot (Complex.I ^ j) (unitDir (2 * rampAngle σ))| ≤ 262 / 10000 := fun j => by
      rw [I_pow_eq_unitDir, planeDot_unitDir, planeDot_unitDir]
      refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      rw [show (j : ℝ) * (π / 2) - 2 * slideTurn σ - (j * (π / 2) - 2 * rampAngle σ) =
        -(2 * (slideTurn σ - rampAngle σ)) by ring, abs_neg, abs_mul, abs_two]
      linarith [abs_slideTurn_sub_le hσ]
    have hmid : 1 / 2 ≤ (1 - u) * planeDot (Complex.I ^ k) (unitDir (2 * rampAngle σ)) +
        u * planeDot (Complex.I ^ (k + 1)) (unitDir (2 * rampAngle σ)) := by
      rw [I_pow_eq_unitDir, I_pow_eq_unitDir, planeDot_unitDir, planeDot_unitDir, hramp]
      refine (half_le_chord hu).trans (le_of_eq ?_)
      push_cast
      rw [← Real.cos_neg (u * (π / 2))]
      ring_nf
    rw [he, planeDot_add, planeDot_smul, planeDot_smul]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 (hd k)).1 (sub_nonneg.2 hu.2),
      mul_le_mul_of_nonneg_left (abs_le.1 (hd (k + 1))).1 hu.1]
  refine ⟨e, hn, fun x x' hx hx' hlt => ⟨?_, ?_⟩⟩
  · exact inner_flat_lt (abs_strandPole_sub_le hx) (abs_strandPole_sub_le hx')
      (strandPole_lt hx hx' hlt) hn h47
  · have hdiff := helixHoriz_sub (x := x) (x' := x') hP
    rw [← he] at hdiff
    have hee : 0 < planeDot e e := by
      have h1 := (abs_planeDot_le e (unitDir (2 * slideTurn σ)))
      rw [norm_unitDir, mul_one] at h1
      have h2 : 47 / 100 ≤ ‖e‖ := h47.trans ((le_abs_self _).trans h1)
      have h3 : planeDot e e = ‖e‖ ^ 2 := by
        rw [planeDot, Complex.sq_norm, Complex.normSq_apply]
      rw [h3]
      exact pow_pos (by linarith) 2
    rw [sub_eq_iff_eq_add'] at hdiff
    rw [hdiff, planeDot_add, planeDot_smul, lt_add_iff_pos_right]
    have : (x' : ℝ) < x := by exact_mod_cast hlt
    exact mul_pos (by linarith) hee

/-- Slid strands and polygons point along the angle. -/
theorem exists_outward {x : ℤ} (hx : 535000 ≤ x ∧ x ≤ 545000) {σ : ℝ} (hσ : |σ| ≤ 1) :
    2 / 5 < planeDot (slideFlat x σ) (unitDir (rampAngle σ)) ∧
      2 / 5 < planeDot (helixHoriz x σ) (unitDir (rampAngle σ)) ∧
      ‖helixHoriz x σ‖ ≤ 546 / 1000 := by
  refine ⟨?_, ?_⟩
  · have h := le_planeDot_flat_slidPole (abs_strandPole_sub_le hx) (slideTurn σ)
    have hd := abs_planeDot_unitDir_sub_le (slideFlat x σ) (slideTurn σ) (rampAngle σ)
    obtain ⟨-, hn2⟩ := norm_sq_slideFlat_mem hx σ
    have hn : ‖slideFlat x σ‖ ≤ 1 := by nlinarith [norm_nonneg (slideFlat x σ)]
    have h2 : |(slideFlat x σ).re| + |(slideFlat x σ).im| ≤ 2 := by
      linarith [Complex.abs_re_le_norm (slideFlat x σ), Complex.abs_im_le_norm (slideFlat x σ)]
    have := mul_le_mul h2 (abs_slideTurn_sub_le hσ) (abs_nonneg _) zero_le_two
    unfold slideFlat at hd this ⊢
    linarith [(abs_le.1 hd).2]
  obtain ⟨k, hk, u, hu, hP, hramp⟩ := exists_helix_segment σ
  obtain ⟨ρ, hρ, eρ⟩ := exists_helixCentre_eq hk.le
  obtain ⟨ρ', hρ', eρ'⟩ := exists_helixCentre_eq (show k + 1 ≤ 8 from hk)
  have hd : |((x : ℝ) - 540000) / 1000000| ≤ 5 / 1000 := by
    have h1 : (535000 : ℝ) ≤ x := by exact_mod_cast hx.1
    have h2 : (x : ℝ) ≤ 545000 := by exact_mod_cast hx.2
    rw [abs_le]
    constructor <;> linarith
  set d := ((x : ℝ) - 540000) / 1000000 with hdd
  have hI : ∀ j : ℕ, ‖Complex.I ^ j‖ = 1 := fun j => by simp
  constructor
  · have hoff : ∀ j : ℕ, -(5 / 1000) ≤ d * planeDot (Complex.I ^ j) (unitDir (rampAngle σ)) :=
      fun j => by
      refine (abs_le.1 ?_).1
      rw [abs_mul]
      refine (mul_le_mul hd ((abs_planeDot_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
        (by norm_num)).trans (le_of_eq (mul_one _))
      rw [hI, norm_unitDir, one_mul]
    rw [hP, planeDot_add, planeDot_smul, planeDot_smul, helixVertex, helixVertex, planeDot_add,
      planeDot_add, planeDot_smul, planeDot_smul, eρ, eρ', planeDot_smul, planeDot_smul,
      planeDot_unitDir, planeDot_unitDir, hramp, ← hdd]
    set y := u * (π / 4)
    set y' := (1 - u) * (π / 4)
    have e1 : (k : ℝ) * (π / 4) - (k + u) * (π / 4) = -y := by simp only [y]; ring
    have e2 : ((k + 1 : ℕ) : ℝ) * (π / 4) - (k + u) * (π / 4) = y' := by
      simp only [y']; push_cast; ring
    rw [e1, e2, Real.cos_neg, ← hramp]
    have hy : y ^ 2 ≤ u ^ 2 * (63 / 100) := by
      rw [show y ^ 2 = u ^ 2 * (π / 4) ^ 2 by simp only [y]; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_lt_d2, Real.pi_pos]) (sq_nonneg u)
    have hy' : y' ^ 2 ≤ (1 - u) ^ 2 * (63 / 100) := by
      rw [show y' ^ 2 = (1 - u) ^ 2 * (π / 4) ^ 2 by simp only [y']; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_lt_d2, Real.pi_pos]) (sq_nonneg _)
    have c1 : 1 - u ^ 2 * (63 / 200) ≤ cos y :=
      le_trans (by linarith) (Real.one_sub_sq_div_two_le_cos (x := y))
    have c2 : 1 - (1 - u) ^ 2 * (63 / 200) ≤ cos y' :=
      le_trans (by linarith) (Real.one_sub_sq_div_two_le_cos (x := y'))
    have c1' : 27 / 50 * (1 - u ^ 2 * (63 / 200)) ≤ ρ * cos y :=
      mul_le_mul hρ.1 c1 (by nlinarith [hu.1, hu.2]) (by linarith [hρ.1])
    have c2' : 27 / 50 * (1 - (1 - u) ^ 2 * (63 / 200)) ≤ ρ' * cos y' :=
      mul_le_mul hρ'.1 c2 (by nlinarith [hu.1, hu.2]) (by linarith [hρ'.1])
    nlinarith [mul_le_mul_of_nonneg_left c1' (sub_nonneg.2 hu.2),
      mul_le_mul_of_nonneg_left c2' hu.1,
      mul_le_mul_of_nonneg_left (hoff k) (sub_nonneg.2 hu.2),
      mul_le_mul_of_nonneg_left (hoff (k + 1)) hu.1, sq_nonneg (2 * u - 1)]
  · have hV : ∀ (j : ℕ) (r : ℝ), r ∈ Set.Icc (27 / 50 : ℝ) (541 / 1000) →
        helixCentre j = r • unitDir (j * (π / 4)) → ‖helixVertex x j‖ ≤ 546 / 1000 := by
      intro j r hr e
      refine (norm_add_le _ _).trans ?_
      rw [e, norm_smul, norm_smul, norm_unitDir, hI, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)]
      linarith [hr.2]
    rw [hP]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
    nlinarith [mul_le_mul_of_nonneg_left (hV k ρ hρ eρ) (sub_nonneg.2 hu.2),
      mul_le_mul_of_nonneg_left (hV (k + 1) ρ' hρ' eρ') hu.1]

/-! ### The hand -/

/-- The identity for `ccw`, the reflection in the plane `y = 0` otherwise. -/
def handR3 (ccw : Bool) (X : R3) : R3 := !₂[X 0, if ccw then X 1 else -X 1, X 2]

/-- The hand fixes the first coordinate. -/
@[simp] theorem handR3_zero (ccw : Bool) (X : R3) : handR3 ccw X 0 = X 0 := by simp [handR3]

/-- The hand on the second coordinate. -/
@[simp] theorem handR3_one (ccw : Bool) (X : R3) :
    handR3 ccw X 1 = if ccw then X 1 else -X 1 := by simp [handR3]

/-- The hand fixes the height. -/
@[simp] theorem handR3_two (ccw : Bool) (X : R3) : handR3 ccw X 2 = X 2 := by simp [handR3]

/-- The hand respects combinations. -/
theorem handR3_combine (ccw : Bool) (a : ℝ) (X Y : R3) :
    handR3 ccw ((1 - a) • X + a • Y) = (1 - a) • handR3 ccw X + a • handR3 ccw Y := by
  cases ccw <;> refine PolyLink.ext3 ?_ ?_ ?_ <;> (simp; try ring)

/-- The hand is an involution. -/
theorem handR3_handR3 (ccw : Bool) (X : R3) : handR3 ccw (handR3 ccw X) = X := by
  cases ccw <;> refine PolyLink.ext3 ?_ ?_ ?_ <;> simp

/-- The hand is continuous. -/
theorem continuous_handR3 (ccw : Bool) : Continuous (handR3 ccw) := by
  unfold handR3
  cases ccw <;> simp <;> fun_prop

variable {n : ℕ} {strands : List (Strand n)}

/-- Mirrored arcs are arcs. -/
theorem StrandArcs.hand {F : Strand n → ℝ → R3} (hF : StrandArcs strands F) (ccw : Bool) :
    StrandArcs strands fun s σ => handR3 ccw (F s σ) := by
  refine ⟨fun s hs => (continuous_handR3 ccw).comp (hF.continuous s hs),
    fun s hs σ h0 h1 => ?_, fun s hs => ?_, fun s hs σ hσ => ?_,
    fun s hs s' hs' σ σ' h h' e => ?_⟩
  · simp only [hF.eq_vert s hs σ h0 h1]
    refine PolyLink.ext3 ?_ ?_ ?_ <;> cases ccw <;> simp [vertPoint]
  · simpa using hF.rate s hs
  · cases ccw <;> simpa using hF.annulus s hs σ hσ
  · refine hF.disjoint s hs s' hs' σ σ' h h' ?_
    rw [← handR3_handR3 ccw (F s σ), e, handR3_handR3]

/-- **Combinations of arcs.**  If they are disjoint and both point outwards in one direction. -/
theorem StrandArcs.combine {F G : Strand n → ℝ → R3} (hF : StrandArcs strands F)
    (hG : StrandArcs strands G) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hout : ∀ s ∈ strands, ∀ σ, |σ| < 1 → ∃ e : ℂ, ‖e‖ ≤ 1 ∧
      2 / 5 < planeDot (horiz (F s σ)) e ∧ 2 / 5 < planeDot (horiz (G s σ)) e)
    (hdis : ∀ s ∈ strands, ∀ s' ∈ strands, ∀ σ σ' : ℝ, |σ| ≤ 1 → |σ'| ≤ 1 →
      (1 - a) • F s σ + a • G s σ = (1 - a) • F s' σ' + a • G s' σ' → s = s') :
    StrandArcs strands fun s σ => (1 - a) • F s σ + a • G s σ := by
  refine ⟨fun s hs =>
      ((hF.continuous s hs).const_smul (1 - a)).fun_add ((hG.continuous s hs).const_smul a),
    fun s hs σ h0 h1 => ?_, fun s hs => ?_, fun s hs σ hσ => ?_, hdis⟩
  · simp only [hF.eq_vert s hs σ h0 h1, hG.eq_vert s hs σ h0 h1, ← add_smul, sub_add_cancel,
      one_smul]
  · obtain ⟨m, hm, h⟩ := hF.rate s hs
    obtain ⟨m', hm', h'⟩ := hG.rate s hs
    refine ⟨min m m', lt_min hm hm', fun σ σ' h0 hle h1 => ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have k := (mul_le_mul_of_nonneg_right (min_le_left m m') (sub_nonneg.2 hle)).trans
      (h σ σ' h0 hle h1)
    have k' := (mul_le_mul_of_nonneg_right (min_le_right m m') (sub_nonneg.2 hle)).trans
      (h' σ σ' h0 hle h1)
    nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.2 ha.2), mul_le_mul_of_nonneg_left k' ha.1]
  · obtain ⟨e, he, h1, h2⟩ := hout s hs σ hσ
    rw [← norm_sq_horiz]
    set p := horiz (F s σ)
    set p' := horiz (G s σ)
    have e0 : horiz ((1 - a) • F s σ + a • G s σ) = (1 - a) • p + a • p' := by simp [p, p']
    simp only [e0]
    constructor
    · refine sq_gt_of_lt_planeDot he ?_
      rw [planeDot_add, planeDot_smul, planeDot_smul]
      rcases ha.1.eq_or_lt with h | h
      · simpa [← h] using h1
      · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ha.2), mul_lt_mul_of_pos_left h2 h]
    · have hp : ‖p‖ < 13 / 20 := by
        have := (hF.annulus s hs σ hσ).2
        rw [← norm_sq_horiz] at this
        nlinarith [norm_nonneg p]
      have hp' : ‖p'‖ < 13 / 20 := by
        have := (hG.annulus s hs σ hσ).2
        rw [← norm_sq_horiz] at this
        nlinarith [norm_nonneg p']
      have : (1 - a) • p + a • p' ∈ Metric.ball (0 : ℂ) (13 / 20) :=
        (convex_ball (0 : ℂ) (13 / 20)) (by simpa using hp) (by simpa using hp')
          (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel 1 a)
      rw [Metric.mem_ball, dist_zero_right] at this
      nlinarith [norm_nonneg ((1 - a) • p + a • p')]

/-! ### The four arcs -/

/-- The smooth strand. -/
def Strand.smoothArc (s : Strand n) (σ : ℝ) : R3 := blendPoint σ ((s.x / 1000000 : ℝ) : ℂ)

/-- The slid smooth strand. -/
def Strand.slidArc (s : Strand n) (σ : ℝ) : R3 := blendPoint σ (slideFlat s.x σ)

/-- The flattened slid strand. -/
def Strand.flatArc (s : Strand n) (σ : ℝ) : R3 := levelPoint (slideFlat s.x σ) (slideHeight σ)

/-- The rising polygon. -/
def Strand.polyArc (s : Strand n) (σ : ℝ) : R3 := levelPoint (helixHoriz s.x σ) (4 / 5 * σ)

/-- Nearly equal multiples of the strands are of equal strands. -/
theorem eq_of_smul_strand_eq {x x' : ℤ} (hx : 535000 ≤ x ∧ x ≤ 545000)
    (hx' : 535000 ≤ x' ∧ x' ≤ 545000)
    {g g' : ℝ} (hg : g ∈ Set.Icc (1 : ℝ) (1000001 / 1000000))
    (hg' : g' ∈ Set.Icc (1 : ℝ) (1000001 / 1000000))
    (h : g • ((x / 1000000 : ℝ) : ℂ) = g' • ((x' / 1000000 : ℝ) : ℂ)) : x = x' := by
  have e : g * x = g' * x' := by
    have := congrArg Complex.re h
    simp only [Complex.smul_re, Complex.ofReal_re, smul_eq_mul] at this
    linarith
  have h1 : (535000 : ℝ) ≤ x := by exact_mod_cast hx.1
  have h2 : (x : ℝ) ≤ 545000 := by exact_mod_cast hx.2
  have h3 : (535000 : ℝ) ≤ x' := by exact_mod_cast hx'.1
  have h4 : (x' : ℝ) ≤ 545000 := by exact_mod_cast hx'.2
  have a : (x : ℝ) - x' < 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hg.1 (by linarith : (0 : ℝ) ≤ x),
      mul_le_mul_of_nonneg_right hg'.2 (by linarith : (0 : ℝ) ≤ x')]
  have b : (x' : ℝ) - x < 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hg'.1 (by linarith : (0 : ℝ) ≤ x'),
      mul_le_mul_of_nonneg_right hg.2 (by linarith : (0 : ℝ) ≤ x)]
  have a' : x - x' < 1 := by exact_mod_cast a
  have b' : x' - x < 1 := by exact_mod_cast b
  omega

/-- Slid strands at one level differ. -/
theorem slideFlat_inj {x x' : ℤ} (hx : 535000 ≤ x ∧ x ≤ 545000)
    (hx' : 535000 ≤ x' ∧ x' ≤ 545000) {σ : ℝ}
    (hσ : |σ| ≤ 1) (h : slideFlat x σ = slideFlat x' σ) : x = x' := by
  obtain ⟨e, -, he⟩ := exists_order hσ
  rcases lt_trichotomy x x' with hlt | rfl | hlt
  · exact absurd (he x' x hx' hx hlt).1 (by rw [h]; exact lt_irrefl _)
  · rfl
  · exact absurd (he x x' hx hx' hlt).1 (by rw [h]; exact lt_irrefl _)

/-- The blended heights are away from zero near the ends. -/
theorem le_abs_combineHeight {a N σ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hN : N ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) (h0 : 1 / 2 ≤ |σ|) (h1 : |σ| ≤ 1) :
    16 / 100000 ≤ |(1 - a) * blendHeight σ N + a * slideHeight σ| := by
  have pos : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 →
      16 / 100000 ≤ (1 - a) * blendHeight y N + a * slideHeight y := fun y a0 a1 => by
    have k := blendHeight_sub_ge_of_pos hN (by norm_num : (0 : ℝ) ≤ 1 / 2) a0 a1
    have hz : 16 / 100000 ≤ blendHeight (1 / 2) N := by
      have hτ : |(1 / 2 : ℝ) / 1000| ≤ 1 / 1000 := by norm_num
      have hs := sin_sub_ge (σ := 0) (by norm_num) hτ (by norm_num)
      rw [Real.sin_zero, sub_zero, sub_zero] at hs
      rw [blendHeight, slideBlend_of_le (by norm_num), sub_zero, one_mul, zero_mul, add_zero]
      exact le_trans (by norm_num) (mul_le_mul (pageSlope_mem hτ hN.1 hN.2).1 hs (by norm_num)
        (le_trans (by norm_num) (pageSlope_mem hτ hN.1 hN.2).1))
    have hZ := slideHeight_sub_ge (σ := 0) (σ' := y) (by linarith)
    simp only [slideHeight, zero_mul, sub_zero] at hZ
    nlinarith [mul_le_mul_of_nonneg_left (show 16 / 100000 ≤ blendHeight y N by linarith)
      (sub_nonneg.2 ha.2), mul_le_mul_of_nonneg_left
        (show 16 / 100000 ≤ slideHeight y by rw [slideHeight]; linarith) ha.1]
  rcases le_abs.1 h0 with h | h
  · exact le_trans (pos σ h (abs_le.1 h1).2) (le_abs_self _)
  · have := pos (-σ) h (by linarith [(abs_le.1 h1).1])
    rw [blendHeight_neg, slideHeight_neg] at this
    exact le_trans (by linarith) (neg_le_abs _)

namespace IsNormal

variable {u : Fin (n + 1) → List IntPoint}

/-- Strands with equal first coordinates are equal. -/
theorem strand_eq (hu : IsNormal u strands) {s s' : Strand n} (hs : s ∈ strands)
    (hs' : s' ∈ strands) (h : s.x = s'.x) : s = s' :=
  List.inj_on_of_nodup_map hu.nodup hs hs' h

/-- The straight strands are arcs. -/
theorem strandArcs_vert (hu : IsNormal u strands) :
    StrandArcs strands fun s => vertPoint s.x := by
  refine ⟨fun s _ => ?_, fun s _ σ _ _ => rfl, fun s _ => ⟨4 / 5, by norm_num,
    fun σ σ' _ _ _ => ?_⟩, fun s hs σ _ => ?_, fun s hs s' hs' σ σ' _ _ e => ?_⟩
  · unfold vertPoint
    fun_prop
  · simp [vertPoint]
    linarith
  · have h1 : (535000 : ℝ) ≤ s.x := by exact_mod_cast (hu.strand_mem s hs).1.1
    have h2 : (s.x : ℝ) ≤ 545000 := by exact_mod_cast (hu.strand_mem s hs).1.2
    simp [vertPoint]
    constructor <;> nlinarith
  · refine hu.strand_eq hs hs' ?_
    have := congrArg (fun p : R3 => p 0) e
    simp [vertPoint] at this
    exact this

/-- Blended arcs whose radius moves slowly in the middle rise and stay in the annulus. -/
theorem blend_props {h : ℝ → ℂ} {x : ℤ}
    (hh : ContDiff ℝ ∞ h) (hN : ∀ σ, ‖h σ‖ ^ 2 ∈ Set.Icc (28 / 100 : ℝ) (30 / 100))
    (hend : ∀ σ, 1 / 2 ≤ |σ| → |σ| ≤ 1 → h σ = ((x / 1000000 : ℝ) : ℂ))
    (hlip : ∀ σ σ', |‖h σ'‖ ^ 2 - ‖h σ‖ ^ 2| ≤ 13 / 100 * |σ' - σ|)
    (hpos : ∀ σ, |σ| < 1 → ∃ e : ℂ, ‖e‖ ≤ 1 ∧ 2 / 5 < planeDot (h σ) e) :
    Continuous (fun σ => blendPoint σ (h σ)) ∧
      (∀ σ, 3 / 4 ≤ |σ| → |σ| ≤ 1 → blendPoint σ (h σ) = vertPoint x σ) ∧
      (∃ m, 0 < m ∧ ∀ σ σ', -1 ≤ σ → σ ≤ σ' → σ' ≤ 1 →
        m * (σ' - σ) ≤ blendPoint σ' (h σ') 2 - blendPoint σ (h σ) 2) ∧
      ∀ σ, |σ| < 1 → 4 / 25 < blendPoint σ (h σ) 0 ^ 2 + blendPoint σ (h σ) 1 ^ 2 ∧
        blendPoint σ (h σ) 0 ^ 2 + blendPoint σ (h σ) 1 ^ 2 < 169 / 400 := by
  have hI : ∀ σ, ‖h σ‖ ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := fun σ =>
    ⟨by linarith [(hN σ).1], by linarith [(hN σ).2]⟩
  have hn1 : ∀ σ, ‖h σ‖ ≤ 1 := fun σ => by nlinarith [(hN σ).2, norm_nonneg (h σ)]
  refine ⟨(contDiff_blendPoint hh (fun σ e => ?_) hn1).continuous, fun σ a b => ?_,
    ⟨19 / 100000, by norm_num, fun σ σ' a b c => ?_⟩, fun σ hσ => ?_⟩
  · have := (hN σ).1
    rw [e] at this
    norm_num at this
  · rw [blendPoint_of_ge a, hend σ (le_trans (by norm_num) a) b, ← vertPoint_eq_levelPoint]
  · rw [blendPoint_two, blendPoint_two]
    exact blendHeight_sub_ge hI (N₀ := ‖((x / 1000000 : ℝ) : ℂ)‖ ^ 2)
      (fun y a b => by rw [hend y a b]) hlip a b c
  · obtain ⟨G, hG, e⟩ := exists_horiz_blendPoint hσ.le (hI σ)
    obtain ⟨d, hd, hd'⟩ := hpos σ hσ
    rw [← norm_sq_horiz, e]
    refine ⟨sq_gt_of_lt_planeDot hd ?_, ?_⟩
    · rw [planeDot_smul]
      nlinarith [mul_le_mul_of_nonneg_right hG.1 (by linarith : 0 ≤ planeDot (h σ) d)]
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [hG.1]), mul_pow]
      exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by linarith [hG.1]) hG.2 2) (hN σ).2
        (sq_nonneg _) (sq_nonneg _)) (by norm_num)

/-- The strand points along the first axis. -/
theorem exists_strand_direction {x : ℤ} (hx : 535000 ≤ x ∧ x ≤ 545000) :
    ∃ e : ℂ, ‖e‖ ≤ 1 ∧ 2 / 5 < planeDot ((x / 1000000 : ℝ) : ℂ) e := by
  refine ⟨1, by simp, ?_⟩
  have h1 : (535000 : ℝ) ≤ x := by exact_mod_cast hx.1
  simp [planeDot]
  linarith

/-- A combination of the straight and the smooth strand lies near the multiples of the strand. -/
theorem exists_horiz_round {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {x : ℤ}
    (hx : 535000 ≤ x ∧ x ≤ 545000) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∃ g ∈ Set.Icc (1 : ℝ) (1000001 / 1000000),
      horiz ((1 - a) • vertPoint x σ + a • blendPoint σ ((x / 1000000 : ℝ) : ℂ)) =
        g • ((x / 1000000 : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := sq_strand_mem hx
  obtain ⟨G, hG, e⟩ := exists_horiz_blendPoint hσ
    (h := ((x / 1000000 : ℝ) : ℂ)) ⟨by linarith, by linarith⟩
  refine ⟨(1 - a) + a * G, ⟨by nlinarith [hG.1, ha.1], by nlinarith [hG.2, ha.1, ha.2]⟩, ?_⟩
  rw [horiz_add, horiz_smul, horiz_smul, e, vertPoint_eq_levelPoint, horiz_levelPoint]
  module

/-- **The rounding of the strands.** -/
theorem strandArcs_round (hu : IsNormal u strands) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    StrandArcs strands fun s σ => (1 - a) • vertPoint s.x σ + a • s.smoothArc σ := by
  have hmem := fun s (hs : s ∈ strands) => (hu.strand_mem s hs).1
  have key : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ strands, ∀ s' ∈ strands, ∀ σ σ' : ℝ, |σ| ≤ 1 →
      |σ'| ≤ 1 → (1 - b) • vertPoint s.x σ + b • s.smoothArc σ =
        (1 - b) • vertPoint s'.x σ' + b • s'.smoothArc σ' → s = s' := by
    intro b hb s hs s' hs' σ σ' h h' e
    obtain ⟨g, hg, eg⟩ := exists_horiz_round hb (hmem s hs) h
    obtain ⟨g', hg', eg'⟩ := exists_horiz_round hb (hmem s' hs') h'
    refine hu.strand_eq hs hs' (eq_of_smul_strand_eq (hmem s hs) (hmem s' hs') hg hg' ?_)
    simp only [Strand.smoothArc] at e
    rw [← eg, ← eg', e]
  have hsm : StrandArcs strands fun s => s.smoothArc := by
    have hp := fun s (hs : s ∈ strands) => blend_props (x := s.x) contDiff_const
      (fun _ => sq_strand_mem (hmem s hs)) (fun _ _ _ => rfl) (fun _ _ => by simp)
      fun _ _ => exists_strand_direction (hmem s hs)
    exact ⟨fun s hs => (hp s hs).1, fun s hs => (hp s hs).2.1, fun s hs => (hp s hs).2.2.1,
      fun s hs => (hp s hs).2.2.2, fun s hs s' hs' σ σ' h h' e =>
        key 1 ⟨zero_le_one, le_rfl⟩ s hs s' hs' σ σ' h h' (by simpa using e)⟩
  refine hu.strandArcs_vert.combine hsm ha (fun s hs σ hσ => ?_) (key a ha)
  obtain ⟨e, he, he'⟩ := exists_strand_direction (hmem s hs)
  obtain ⟨h1, h2⟩ := sq_strand_mem (hmem s hs)
  obtain ⟨G, hG, eG⟩ := exists_horiz_blendPoint hσ.le
    (h := ((s.x / 1000000 : ℝ) : ℂ)) ⟨by linarith, by linarith⟩
  refine ⟨e, he, by rw [vertPoint_eq_levelPoint, horiz_levelPoint]; exact he', ?_⟩
  rw [Strand.smoothArc, eG, planeDot_smul]
  nlinarith [mul_le_mul_of_nonneg_right hG.1 (le_trans (by norm_num) he'.le)]

/-- The combinations of the slid strand and the flattened one are disjoint. -/
theorem flatten_disjoint (hu : IsNormal u strands) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {s s' : Strand n} (hs : s ∈ strands) (hs' : s' ∈ strands) {σ σ' : ℝ} (h : |σ| ≤ 1)
    (h' : |σ'| ≤ 1)
    (e : (1 - a) • s.slidArc σ + a • s.flatArc σ = (1 - a) • s'.slidArc σ' + a • s'.flatArc σ') :
    s = s' := by
  have hx := (hu.strand_mem s hs).1
  have hx' := (hu.strand_mem s' hs').1
  have hI : ∀ {x : ℤ}, 535000 ≤ x ∧ x ≤ 545000 → ∀ y,
      ‖slideFlat x y‖ ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := fun hx y => by
    obtain ⟨h1, h2⟩ := norm_sq_slideFlat_mem hx y
    exact ⟨by linarith, by linarith⟩
  refine hu.strand_eq hs hs' ?_
  simp only [Strand.slidArc, Strand.flatArc] at e
  by_cases hmid : |σ| ≤ 1 / 2 ∧ |σ'| ≤ 1 / 2
  · obtain ⟨hm, hm'⟩ := hmid
    rw [blendPoint_of_le hm, blendPoint_of_le hm', slideHeight_of_le (hm.trans (by norm_num)),
      slideHeight_of_le (hm'.trans (by norm_num))] at e
    obtain ⟨hσσ, hk⟩ := eq_of_segment_pagePoint ha (by norm_num : (329 / 1000 : ℝ) ≤ 19 / 50)
      (abs_div_thousand_le h) (abs_div_thousand_le h') (hI hx σ) (hI hx' σ') e
    obtain rfl : σ = σ' := by linarith
    exact slideFlat_inj hx hx' h hk
  by_cases hend : 13 / 50 ≤ |σ| ∧ 13 / 50 ≤ |σ'|
  · rw [slideFlat_of_le_abs hx hend.1 h, slideFlat_of_le_abs hx' hend.2 h'] at e
    obtain ⟨h1, h2⟩ := sq_strand_mem hx
    obtain ⟨h1', h2'⟩ := sq_strand_mem hx'
    obtain ⟨G, hG, eG⟩ := exists_horiz_blendPoint h
      (h := ((s.x / 1000000 : ℝ) : ℂ)) ⟨by linarith, by linarith⟩
    obtain ⟨G', hG', eG'⟩ := exists_horiz_blendPoint h'
      (h := ((s'.x / 1000000 : ℝ) : ℂ)) ⟨by linarith, by linarith⟩
    have eh := congrArg horiz e
    simp only [horiz_add, horiz_smul, horiz_levelPoint, eG, eG', smul_smul, ← add_smul] at eh
    exact eq_of_smul_strand_eq hx hx' ⟨by nlinarith [hG.1, ha.2], by nlinarith [hG.2, ha.1, ha.2]⟩
      ⟨by nlinarith [hG'.1, ha.2], by nlinarith [hG'.2, ha.1, ha.2]⟩ eh
  exfalso
  have ez := congrArg (fun p : R3 => p 2) e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, blendPoint_two, levelPoint_two] at ez
  have small : ∀ {x : ℤ}, 535000 ≤ x ∧ x ≤ 545000 → ∀ y : ℝ, |y| < 13 / 50 →
      |(1 - a) * blendHeight y (‖slideFlat x y‖ ^ 2) + a * slideHeight y| < 10 / 100000 := by
    intro x hx y hy
    have hy1 : |y| ≤ 1 := hy.le.trans (by norm_num)
    obtain ⟨s1, s2⟩ := pageSlope_mem (abs_div_thousand_le hy1) (hI hx y).1 (hI hx y).2
    rw [blendHeight, slideBlend_of_le (hy.le.trans (by norm_num)), sub_zero, one_mul, zero_mul,
      add_zero, slideHeight_of_le (hy.le.trans (by norm_num))]
    have hs : |sin (y / 1000)| ≤ |y| / 1000 := by
      refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    have h1 : |pageSlope (y / 1000) (‖slideFlat x y‖ ^ 2) * sin (y / 1000)| ≤
        3751 / 10000 * (|y| / 1000) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ pageSlope (y / 1000) (‖slideFlat x y‖ ^ 2))]
      exact mul_le_mul s2 hs (abs_nonneg _) (by norm_num)
    have h2 : |19 / 50 * (y / 1000)| = 19 / 50 * (|y| / 1000) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 50), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (le_of_eq (abs_mul _ _))
      (le_of_eq (abs_mul _ _)))) ?_
    rw [abs_of_nonneg (sub_nonneg.2 ha.2), abs_of_nonneg ha.1, h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ha.2),
      mul_nonneg (sub_nonneg.2 ha.2) (abs_nonneg y), abs_nonneg y]
  rcases not_and_or.1 hend with hs1 | hs1 <;> rw [not_le] at hs1
  · have hbig : 1 / 2 < |σ'| := by
      by_contra hc
      exact hmid ⟨hs1.le.trans (by norm_num), not_lt.1 hc⟩
    have := small hx σ hs1
    rw [ez] at this
    linarith [le_abs_combineHeight ha (hI hx' σ') hbig.le h']
  · have hbig : 1 / 2 < |σ| := by
      by_contra hc
      exact hmid ⟨not_lt.1 hc, hs1.le.trans (by norm_num)⟩
    have := small hx' σ' hs1
    rw [← ez] at this
    linarith [le_abs_combineHeight ha (hI hx σ) hbig.le h]

/-- The slid strands are arcs. -/
theorem strandArcs_slid (hu : IsNormal u strands) : StrandArcs strands fun s => s.slidArc := by
  have hmem := fun s (hs : s ∈ strands) => (hu.strand_mem s hs).1
  have hp := fun s (hs : s ∈ strands) => blend_props (x := s.x)
    (contDiff_slideFlat (hmem s hs))
    (norm_sq_slideFlat_mem (hmem s hs))
    (fun σ a b => slideFlat_of_le_abs (hmem s hs) (le_trans (by norm_num) a) b)
    (abs_norm_sq_slideFlat_sub_le (hmem s hs))
    fun σ hσ => ⟨_, (norm_unitDir _).le, (exists_outward (hmem s hs) hσ.le).1⟩
  exact ⟨fun s hs => (hp s hs).1, fun s hs => (hp s hs).2.1, fun s hs => (hp s hs).2.2.1,
    fun s hs => (hp s hs).2.2.2, fun s hs s' hs' σ σ' h h' e =>
      hu.flatten_disjoint (a := 0) ⟨le_rfl, zero_le_one⟩ hs hs' h h' (by simpa using e)⟩

/-- The flattened slid strands are arcs. -/
theorem strandArcs_flat (hu : IsNormal u strands) : StrandArcs strands fun s => s.flatArc := by
  have hmem := fun s (hs : s ∈ strands) => (hu.strand_mem s hs).1
  refine ⟨fun s hs => ?_, fun s hs σ a b => ?_, fun s hs => ⟨19 / 50000, by norm_num,
    fun σ σ' _ h _ => by simpa [Strand.flatArc] using slideHeight_sub_ge h⟩,
    fun s hs σ hσ => ?_, fun s hs s' hs' σ σ' h h' e =>
      hu.flatten_disjoint (a := 1) ⟨zero_le_one, le_rfl⟩ hs hs' h h' (by simpa using e)⟩
  · have h := (contDiff_slideFlat (hmem s hs)).continuous
    have hZ : Continuous slideHeight := by
      unfold slideHeight
      exact continuous_id.mul (continuous_const.add (continuous_const.mul
        (smoothTransition.continuous.comp (by fun_prop))))
    have h1 := Complex.continuous_re.comp h
    have h2 := Complex.continuous_im.comp h
    unfold Strand.flatArc levelPoint
    simp only [Function.comp_def] at h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    fin_cases j
    exacts [h1, h2, hZ]
  · rw [Strand.flatArc, slideFlat_of_le_abs (hmem s hs) (le_trans (by norm_num) a) b,
      slideHeight_of_ge a, ← vertPoint_eq_levelPoint]
  · rw [← norm_sq_horiz, Strand.flatArc, horiz_levelPoint]
    exact ⟨by linarith [(norm_sq_slideFlat_mem (hmem s hs) σ).1],
      by linarith [(norm_sq_slideFlat_mem (hmem s hs) σ).2]⟩

/-- **The flattening of the slid strands.** -/
theorem strandArcs_flatten (hu : IsNormal u strands) (ccw : Bool) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    StrandArcs strands fun s σ =>
      (1 - a) • handR3 ccw (s.slidArc σ) + a • handR3 ccw (s.flatArc σ) := by
  simp only [← handR3_combine]
  refine (hu.strandArcs_slid.combine hu.strandArcs_flat ha (fun s hs σ hσ => ?_)
    fun s hs s' hs' σ σ' h h' e => hu.flatten_disjoint ha hs hs' h h' e).hand ccw
  have hx := (hu.strand_mem s hs).1
  obtain ⟨h1, -, -⟩ := exists_outward hx hσ.le
  obtain ⟨n1, n2⟩ := norm_sq_slideFlat_mem hx σ
  obtain ⟨G, hG, eG⟩ := exists_horiz_blendPoint hσ.le
    (h := slideFlat s.x σ) ⟨by linarith, by linarith⟩
  refine ⟨_, (norm_unitDir _).le, ?_, by rw [Strand.flatArc, horiz_levelPoint]; exact h1⟩
  rw [Strand.slidArc, eG, planeDot_smul]
  nlinarith [mul_le_mul_of_nonneg_right hG.1 (le_trans (by norm_num) h1.le)]

/-- The combinations of the flattened strand and the polygon are disjoint. -/
theorem straighten_disjoint (hu : IsNormal u strands) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {s s' : Strand n} (hs : s ∈ strands) (hs' : s' ∈ strands) {σ σ' : ℝ} (h : |σ| ≤ 1)
    (e : (1 - a) • s.flatArc σ + a • s.polyArc σ = (1 - a) • s'.flatArc σ' + a • s'.polyArc σ') :
    s = s' := by
  simp only [Strand.flatArc, Strand.polyArc] at e
  have ez := congrArg (fun p : R3 => p 2) e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, levelPoint_two] at ez
  have key : ∀ x y : ℝ, x ≤ y → 19 / 50000 * (y - x) ≤
      ((1 - a) * slideHeight y + a * (4 / 5 * y)) -
        ((1 - a) * slideHeight x + a * (4 / 5 * x)) := fun x y hxy => by
    nlinarith [mul_le_mul_of_nonneg_left (slideHeight_sub_ge hxy) (sub_nonneg.2 ha.2),
      mul_nonneg ha.1 (sub_nonneg.2 hxy)]
  obtain rfl : σ = σ' := by
    rcases le_total σ σ' with hle | hle <;> linarith [key _ _ hle]
  have eh := congrArg horiz e
  simp only [horiz_add, horiz_smul, horiz_levelPoint] at eh
  obtain ⟨d, -, hd⟩ := exists_order h
  have hx := (hu.strand_mem s hs).1
  have hx' := (hu.strand_mem s' hs').1
  have ed := congrArg (fun p => planeDot p d) eh
  simp only [planeDot_add, planeDot_smul] at ed
  refine hu.strand_eq hs hs' ?_
  rcases lt_trichotomy s.x s'.x with hlt | heq | hlt
  · obtain ⟨k1, k2⟩ := hd _ _ hx' hx hlt
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0] at ed
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left k1.le (sub_nonneg.2 ha.2), mul_lt_mul_of_pos_left k2 h0]
  · exact heq
  · obtain ⟨k1, k2⟩ := hd _ _ hx hx' hlt
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0] at ed
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left k1.le (sub_nonneg.2 ha.2), mul_lt_mul_of_pos_left k2 h0]

/-- The polygons are arcs. -/
theorem strandArcs_poly (hu : IsNormal u strands) : StrandArcs strands fun s => s.polyArc := by
  refine ⟨fun s _ => ?_, fun s _ σ a _ => ?_, fun s _ => ⟨4 / 5, by norm_num,
    fun σ σ' _ _ _ => le_of_eq (by simp [Strand.polyArc]; ring)⟩, fun s hs σ hσ => ?_,
    fun s hs s' hs' σ σ' h h' e =>
      hu.straighten_disjoint (a := 1) ⟨zero_le_one, le_rfl⟩ hs hs' h (by simpa using e)⟩
  · have := continuous_helixHoriz s.x
    unfold Strand.polyArc levelPoint
    fun_prop
  · rw [Strand.polyArc, helixHoriz_of_le_abs _ (le_trans (by norm_num) a),
      ← vertPoint_eq_levelPoint]
  · rw [← norm_sq_horiz, Strand.polyArc, horiz_levelPoint]
    obtain ⟨-, h1, h2⟩ := exists_outward (hu.strand_mem s hs).1 hσ.le
    exact ⟨sq_gt_of_lt_planeDot (norm_unitDir _).le h1,
      lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by norm_num)⟩

/-- **The straightening of the flattened strands to the polygons.** -/
theorem strandArcs_straighten (hu : IsNormal u strands) (ccw : Bool) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    StrandArcs strands fun s σ =>
      (1 - a) • handR3 ccw (s.flatArc σ) + a • handR3 ccw (s.polyArc σ) := by
  simp only [← handR3_combine]
  refine (hu.strandArcs_flat.combine hu.strandArcs_poly ha (fun s hs σ hσ => ?_)
    fun s hs s' hs' σ σ' h _ e => hu.straighten_disjoint ha hs hs' h e).hand ccw
  obtain ⟨h1, h2, -⟩ := exists_outward (hu.strand_mem s hs).1 hσ.le
  exact ⟨_, (norm_unitDir _).le, by rw [Strand.flatArc, horiz_levelPoint]; exact h1,
    by rw [Strand.polyArc, horiz_levelPoint]; exact h2⟩

end IsNormal

end Kirby.DualHandles

end
