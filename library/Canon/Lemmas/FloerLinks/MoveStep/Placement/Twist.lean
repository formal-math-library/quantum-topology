/-
Twists of the plane about a point.
-/
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.FoamCategories.Lasagna.MoveFoams
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Twists of the plane

A piecewise linear map of the circle takes given points in cyclic order to given points in the
same order.  Carrying this out on every circle about a point, with the radii stretched, gives a
homeomorphism of the plane that takes finitely many curves crossing these circles once each to
given curves of this kind.

## Main definitions and results

* `FloerLinks.MovePlacement.IsKnots`: cyclically ordered angles.
* `FloerLinks.MovePlacement.circleLift`: the lift of the piecewise linear map of the circle.
* `FloerLinks.MovePlacement.polarPoint`: polar coordinates about a point.
* `FloerLinks.MovePlacement.exists_twist`: the homeomorphism of the plane.
-/

noncomputable section

open Real Set Filter Topology FoamCat

namespace FloerLinks.MovePlacement

/-! ### The map of the circle -/

/-- The angles `b 0, …, b (n - 1)` are in cyclic order; `b n` is the first one turn later. -/
def IsKnots (n : ℕ) (b : ℕ → ℝ) : Prop :=
  0 < n ∧ (∀ i < n, b i < b (i + 1)) ∧ b n = b 0 + 2 * π

/-- A step from one level to the next during the first `w` of every unit of time. -/
def stair (u w : ℝ) : ℝ := u + (min (Int.fract u / w) 1 - Int.fract u)

theorem stair_eq (u w : ℝ) : stair u w = ⌊u⌋ + min (Int.fract u / w) 1 := by
  rw [stair, Int.fract]
  ring

theorem stair_add_int (u w : ℝ) (k : ℤ) : stair (u + k) w = stair u w + k := by
  simp only [stair, Int.fract_add_intCast]
  ring

theorem stair_of_mem {u w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) :
    (u ∈ Icc (w - 1) 0 → stair u w = 0) ∧ (u ∈ Icc 0 w → stair u w = u / w) ∧
      (u ∈ Icc w 1 → stair u w = 1) := by
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · rcases eq_or_lt_of_le h₂ with rfl | h
    · simp [stair]
    · have hf : ⌊u⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [stair_eq, hf, min_eq_right ((one_le_div hw).2 (by
        rw [Int.fract, hf]; push_cast; linarith))]
      norm_num
  · rcases eq_or_lt_of_le (h₂.trans hw') with rfl | h
    · obtain rfl : w = 1 := le_antisymm hw' h₂
      simp [stair]
    · rw [stair_eq, Int.floor_eq_iff.2 (show ((0 : ℤ) : ℝ) ≤ u ∧ u < (0 : ℤ) + 1 by
        push_cast; exact ⟨h₁, by linarith⟩), Int.fract_eq_self.2 ⟨h₁, h⟩,
        min_eq_left ((div_le_one hw).2 h₂)]
      norm_num
  · rcases eq_or_lt_of_le h₂ with rfl | h
    · simp [stair]
    · rw [stair_eq, Int.floor_eq_iff.2 (show ((0 : ℤ) : ℝ) ≤ u ∧ u < (0 : ℤ) + 1 by
        push_cast; exact ⟨by linarith, by linarith⟩), Int.fract_eq_self.2 ⟨by linarith, h⟩,
        min_eq_right ((one_le_div hw).2 h₁)]
      norm_num

theorem continuous_stair {X : Type*} [TopologicalSpace X] {u w : X → ℝ} (hu : Continuous u)
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hle : ∀ x, w x ≤ 1) :
    Continuous fun x => stair (u x) (w x) := by
  refine hu.add ?_
  refine ContinuousOn.comp_fract (f := fun x s => min (s / w x) 1 - s) ?_ hu fun x => ?_
  · exact ((Continuous.min (continuous_snd.div (hw.comp continuous_fst) fun p => (hpos p.1).ne')
      continuous_const).sub continuous_snd).continuousOn
  · rw [zero_div, min_eq_left zero_le_one, min_eq_right ((one_le_div (hpos x)).2 (hle x))]
    simp

/-- The lift of the piecewise linear map of the circle that takes the angles `b` to `a`. -/
def circleLift (n : ℕ) (b a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a 0 + ∑ i ∈ Finset.range n,
    (a (i + 1) - a i) * stair ((θ - b i) / (2 * π)) ((b (i + 1) - b i) / (2 * π))

variable {n : ℕ} {b a : ℕ → ℝ}

namespace IsKnots

theorem le (hb : IsKnots n b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : b i ≤ b j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.1 h) (by omega)).trans (hb.2.1 j hj).le

theorem width (hb : IsKnots n b) {i : ℕ} (hi : i < n) :
    0 < (b (i + 1) - b i) / (2 * π) ∧ (b (i + 1) - b i) / (2 * π) ≤ 1 := by
  refine ⟨div_pos (sub_pos.2 (hb.2.1 i hi)) two_pi_pos, (div_le_one two_pi_pos).2 ?_⟩
  have h₁ := hb.le (Nat.zero_le i) hi.le
  have h₂ := hb.le (show i + 1 ≤ n from hi) le_rfl
  have := hb.2.2
  linarith

theorem exists_mem (hb : IsKnots n b) (θ : ℝ) :
    ∃ (j : ℕ) (k : ℤ) (y : ℝ), j < n ∧ y ∈ Icc (b j) (b (j + 1)) ∧ θ = y + k * (2 * π) := by
  classical
  have hy := toIcoMod_mem_Ico two_pi_pos (b 0) θ
  set y := toIcoMod two_pi_pos (b 0) θ with hydef
  have hex : ∃ j, y ≤ b (j + 1) := by
    refine ⟨n - 1, ?_⟩
    rw [Nat.sub_add_cancel hb.1, hb.2.2]
    exact hy.2.le
  have hjn : Nat.find hex < n := by
    refine lt_of_le_of_lt (Nat.find_min' hex ?_) (Nat.sub_lt hb.1 Nat.one_pos)
    rw [Nat.sub_add_cancel hb.1, hb.2.2]
    exact hy.2.le
  refine ⟨Nat.find hex, toIcoDiv two_pi_pos (b 0) θ, y, hjn, ⟨?_, Nat.find_spec hex⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; exact hy.1
    · have := Nat.find_min hex (Nat.sub_lt h Nat.one_pos)
      rw [Nat.sub_add_cancel h] at this
      exact (not_le.1 this).le
  · rw [hydef, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]

end IsKnots

/-- Between two knots the map is affine. -/
theorem circleLift_of_mem (hb : IsKnots n b) {j : ℕ} (hj : j < n) {y : ℝ}
    (hy : y ∈ Icc (b j) (b (j + 1))) :
    circleLift n b a y = a j + (a (j + 1) - a j) * ((y - b j) / (b (j + 1) - b j)) := by
  have hπ := two_pi_pos
  have hn := hb.2.2
  have h0 := hb.le (Nat.zero_le j) hj.le
  have hN := hb.le (show j + 1 ≤ n from hj) le_rfl
  have hterm : ∀ i ∈ Finset.range n,
      (a (i + 1) - a i) * stair ((y - b i) / (2 * π)) ((b (i + 1) - b i) / (2 * π)) =
        (if i < j then a (i + 1) - a i else 0) +
          if i = j then (a (j + 1) - a j) * ((y - b j) / (b (j + 1) - b j)) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hw, hw'⟩ := hb.width hi
    obtain ⟨hzero, hmid, hone⟩ := stair_of_mem (u := (y - b i) / (2 * π)) hw hw'
    have hbi := hb.le (Nat.zero_le i) hi.le
    rcases lt_trichotomy i j with h | rfl | h
    · have := hb.le (show i + 1 ≤ j from h) hj.le
      rw [hone ⟨div_le_div_of_nonneg_right (by linarith [hy.1]) hπ.le, (div_le_one hπ).2
        (by linarith [hy.2])⟩, if_pos h, if_neg h.ne]
      ring
    · rw [hmid ⟨div_nonneg (by linarith [hy.1]) hπ.le,
        div_le_div_of_nonneg_right (by linarith [hy.2]) hπ.le⟩, if_neg (lt_irrefl _), if_pos rfl,
        div_div_div_cancel_right₀ hπ.ne', zero_add]
    · have := hb.le (show j + 1 ≤ i from h) hi.le
      have := hb.le (show i + 1 ≤ n from hi) le_rfl
      rw [hzero ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) hπ.le⟩,
        if_neg h.asymm, if_neg h.ne', mul_zero, add_zero]
      rw [div_sub_one hπ.ne', div_le_div_iff_of_pos_right hπ]
      linarith [hy.1]
  rw [circleLift, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hj), ← Finset.sum_filter, Finset.range_eq_Ico,
    Finset.Ico_filter_lt, min_eq_right hj.le, ← Finset.range_eq_Ico, Finset.sum_range_sub,
    ← add_assoc, add_sub_cancel]

theorem circleLift_knot (hb : IsKnots n b) {j : ℕ} (hj : j < n) :
    circleLift n b a (b j) = a j := by
  rw [circleLift_of_mem hb hj ⟨le_rfl, (hb.2.1 j hj).le⟩]
  simp

theorem circleLift_add_int (ha : a n = a 0 + 2 * π) (θ : ℝ) (k : ℤ) :
    circleLift n b a (θ + k * (2 * π)) = circleLift n b a θ + k * (2 * π) := by
  have hπ := two_pi_pos.ne'
  have h : ∀ i, (θ + k * (2 * π) - b i) / (2 * π) = (θ - b i) / (2 * π) + k := fun i => by
    field_simp; ring
  simp only [circleLift, h, stair_add_int, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_range_sub]
  rw [ha]
  ring

theorem circleLift_comp (hb : IsKnots n b) (ha : IsKnots n a) (θ : ℝ) :
    circleLift n a b (circleLift n b a θ) = θ := by
  obtain ⟨j, k, y, hj, hy, rfl⟩ := hb.exists_mem θ
  have hd := sub_pos.2 (hb.2.1 j hj)
  have hd' := sub_pos.2 (ha.2.1 j hj)
  have h₀ : 0 ≤ (y - b j) / (b (j + 1) - b j) := div_nonneg (sub_nonneg.2 hy.1) hd.le
  have h₁ : (y - b j) / (b (j + 1) - b j) ≤ 1 := (div_le_one hd).2 (by linarith [hy.2])
  rw [circleLift_add_int ha.2.2, circleLift_add_int hb.2.2, circleLift_of_mem hb hj hy,
    circleLift_of_mem ha hj]
  · field_simp
    ring
  · constructor <;> nlinarith [mul_nonneg hd'.le h₀, mul_le_mul_of_nonneg_left h₁ hd'.le]

theorem circleLift_self (hb : IsKnots n b) (θ : ℝ) : circleLift n b b θ = θ := by
  obtain ⟨j, k, y, hj, hy, rfl⟩ := hb.exists_mem θ
  rw [circleLift_add_int hb.2.2, circleLift_of_mem hb hj hy]
  have := (sub_pos.2 (hb.2.1 j hj)).ne'
  field_simp
  ring

theorem continuous_circleLift {X : Type*} [TopologicalSpace X] {B A : ℕ → X → ℝ} {θ : X → ℝ}
    (hB : ∀ i, Continuous (B i)) (hA : ∀ i, Continuous (A i)) (hθ : Continuous θ)
    (hk : ∀ x, IsKnots n fun i => B i x) :
    Continuous fun x => circleLift n (fun i => B i x) (fun i => A i x) (θ x) := by
  refine (hA 0).add (continuous_finsetSum _ fun i hi => ?_)
  exact ((hA _).sub (hA _)).mul (continuous_stair ((hθ.sub (hB i)).div_const _)
    (((hB _).sub (hB _)).div_const _) (fun x => ((hk x).width (Finset.mem_range.1 hi)).1)
    fun x => ((hk x).width (Finset.mem_range.1 hi)).2)

/-! ### Polar coordinates -/

/-- The point at distance `ρ` from `c` in the direction of the angle `θ`. -/
def polarPoint (c : ℝ × ℝ) (ρ θ : ℝ) : ℝ × ℝ := (c.1 + ρ * cos θ, c.2 + ρ * sin θ)

/-- The vector from `c` to `x` as a complex number. -/
def planeVector (c x : ℝ × ℝ) : ℂ := ⟨x.1 - c.1, x.2 - c.2⟩

theorem polarPoint_add_int (c : ℝ × ℝ) (ρ θ : ℝ) (k : ℤ) :
    polarPoint c ρ (θ + k * (2 * π)) = polarPoint c ρ θ := by
  simp [polarPoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem polarPoint_planeVector (c x : ℝ × ℝ) :
    polarPoint c ‖planeVector c x‖ (planeVector c x).arg = x := by
  simp [polarPoint, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, planeVector]

theorem planeVector_polarPoint (c : ℝ × ℝ) (ρ θ : ℝ) :
    planeVector c (polarPoint c ρ θ) = ρ * Complex.exp (θ * Complex.I) := by
  apply Complex.ext <;> simp [planeVector, polarPoint, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem norm_planeVector_polarPoint (c : ℝ × ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖planeVector c (polarPoint c ρ θ)‖ = ρ := by
  rw [planeVector_polarPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, norm_eq_abs, abs_of_nonneg hρ]

theorem exists_arg_polarPoint (c : ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ∃ k : ℤ, (planeVector c (polarPoint c ρ θ)).arg = θ + k * (2 * π) := by
  obtain ⟨k, hk⟩ := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ θ |>
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
  refine ⟨k, ?_⟩
  rw [planeVector_polarPoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hk
  linarith

theorem continuous_planeVector (c : ℝ × ℝ) : Continuous (planeVector c) := by
  have : planeVector c = fun x => ((x.1 - c.1 : ℝ) : ℂ) + ((x.2 - c.2 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [planeVector]
  rw [this]
  fun_prop

theorem mem_roundDisc_iff {c : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) {x : ℝ × ℝ} :
    x ∈ roundDisc c r ↔ ‖planeVector c x‖ ≤ r := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [roundDisc, planeVector, sq]

/-- Radii changed by `φ` and angles on the circle of radius `ρ` by `F ρ`. -/
def polarMap (c : ℝ × ℝ) (φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  polarPoint c (φ ‖planeVector c x‖) (F ‖planeVector c x‖ (planeVector c x).arg)

variable {c : ℝ × ℝ} {φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem polarMap_polarPoint (hF : ∀ ρ θ (k : ℤ), F ρ (θ + k * (2 * π)) = F ρ θ + k * (2 * π))
    {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    polarMap c φ F (polarPoint c ρ θ) = polarPoint c (φ ρ) (F ρ θ) := by
  obtain ⟨k, hk⟩ := exists_arg_polarPoint c hρ θ
  rw [polarMap, norm_planeVector_polarPoint c hρ.le, hk, hF, polarPoint_add_int]

theorem eq_centre {c x : ℝ × ℝ} (hx : planeVector c x = 0) : x = c := by
  have h₁ := congrArg Complex.re hx
  have h₂ := congrArg Complex.im hx
  simp [planeVector] at h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

theorem polarMap_centre (h0 : φ 0 = 0) : polarMap c φ F c = c := by
  simp [polarMap, polarPoint, planeVector, show (⟨0, 0⟩ : ℂ) = 0 from rfl, h0]

theorem continuous_polarMap (hφ : Continuous φ) (h0 : φ 0 = 0)
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hFp : ∀ ρ θ (k : ℤ), F ρ (θ + k * (2 * π)) = F ρ θ + k * (2 * π)) :
    Continuous (polarMap c φ F) := by
  have hv := continuous_planeVector c
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : planeVector c x = 0
  · -- at the centre the radius tends to zero
    obtain rfl := eq_centre hx
    have hlim : Tendsto (fun y => φ ‖planeVector x y‖) (𝓝 x) (𝓝 0) :=
      (hφ.comp hv.norm).tendsto' x 0 (by simp [hx, h0])
    rw [ContinuousAt, polarMap_centre h0]
    refine Prod.tendsto_iff _ _ |>.2 ⟨?_, ?_⟩
    all_goals
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      simp only [polarMap, polarPoint, add_sub_cancel_left]
      refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) (by simpa using hlim.abs)
      rw [norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (by first | exact abs_cos_le_one _ | exact abs_sin_le_one _)
  · rcases em (planeVector c x ∈ Complex.slitPlane) with hs | hs
    · have harg : ContinuousAt (fun y => (planeVector c y).arg) x :=
        (Complex.continuousAt_arg hs).comp hv.continuousAt
      have hF' : ContinuousAt (fun y => F ‖planeVector c y‖ (planeVector c y).arg) x :=
        ContinuousAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) hF.continuousAt
          (hv.norm.continuousAt.prodMk harg)
      have hr : ContinuousAt (fun y => φ ‖planeVector c y‖) x := (hφ.comp hv.norm).continuousAt
      exact (continuousAt_const.add (hr.mul (continuous_cos.continuousAt.comp hF'))).prodMk
        (continuousAt_const.add (hr.mul (continuous_sin.continuousAt.comp hF')))
    · have hs' : -planeVector c x ∈ Complex.slitPlane := by
        simp [Complex.mem_slitPlane_iff, Complex.ext_iff] at hs hx ⊢
        exact .inl (lt_of_le_of_ne hs.1 fun h => hx h hs.2)
      have heq : polarMap c φ F = fun y => polarPoint c (φ ‖planeVector c y‖)
          (F ‖planeVector c y‖ ((-planeVector c y).arg + π)) := by
        funext y
        by_cases hy : planeVector c y = 0
        · simp [polarMap, hy, h0, polarPoint]
        · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
            (Complex.arg_neg_coe_angle hy)
          have : (-planeVector c y).arg + π = (planeVector c y).arg + (k + 1 : ℤ) * (2 * π) := by
            push_cast at hk ⊢; linarith
          rw [polarMap, this, hFp, polarPoint_add_int]
      rw [heq]
      have harg : ContinuousAt (fun y => (-planeVector c y).arg + π) x :=
        ((Complex.continuousAt_arg hs').comp (f := fun y => -planeVector c y)
          hv.neg.continuousAt).add continuousAt_const
      have hF' : ContinuousAt (fun y => F ‖planeVector c y‖ ((-planeVector c y).arg + π)) x :=
        ContinuousAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) hF.continuousAt
          (hv.norm.continuousAt.prodMk harg)
      have hr : ContinuousAt (fun y => φ ‖planeVector c y‖) x := (hφ.comp hv.norm).continuousAt
      exact (continuousAt_const.add (hr.mul (continuous_cos.continuousAt.comp hF'))).prodMk
        (continuousAt_const.add (hr.mul (continuous_sin.continuousAt.comp hF')))

theorem polarMap_polarMap {ψ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} (h0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hpos : ∀ ρ, 0 < ρ → 0 < φ ρ) (hψ : ∀ ρ, 0 < ρ → ψ (φ ρ) = ρ)
    (hG : ∀ ρ θ, 0 < ρ → G (φ ρ) (F ρ θ) = θ)
    (hGp : ∀ ρ θ (k : ℤ), G ρ (θ + k * (2 * π)) = G ρ θ + k * (2 * π)) (x : ℝ × ℝ) :
    polarMap c ψ G (polarMap c φ F x) = x := by
  conv_rhs => rw [← polarPoint_planeVector c x]
  rcases eq_or_ne (planeVector c x) 0 with h | h
  · obtain rfl := eq_centre h
    rw [polarMap_centre h0, polarMap_centre hψ0, polarPoint_planeVector]
  · have hρ : 0 < ‖planeVector c x‖ := norm_pos_iff.2 h
    rw [polarMap.eq_def c φ F x, polarMap_polarPoint hGp (hpos _ hρ), hψ _ hρ, hG _ _ hρ]

/-! ### The stretch of radii -/

/-- The piecewise linear bijection of the radii that takes `r` to `r'` and fixes those beyond
`R`. -/
def stretch (r r' R ρ : ℝ) : ℝ :=
  if ρ ≤ r then ρ * (r' / r) else if ρ ≤ R then r' + (ρ - r) * ((R - r') / (R - r)) else ρ

section Stretch

variable {r r' R : ℝ} (hr : 0 < r) (hr' : 0 < r') (hR : r < R) (hR' : r' < R)

include hr hR in
theorem continuous_stretch (r' : ℝ) : Continuous (stretch r r' R) := by
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
    intro x hx
    subst hx
    have := (sub_pos.2 hR).ne'
    field_simp
    simp
  · intro x hx
    subst hx
    rw [if_pos hR.le, sub_self, zero_mul, add_zero]
    field_simp

include hr hr' hR hR' in
theorem stretch_spec (ρ : ℝ) :
    (ρ ≤ r → stretch r r' R ρ ≤ r') ∧ (r ≤ ρ → r' ≤ stretch r r' R ρ) ∧
      (ρ ≤ R → stretch r r' R ρ ≤ R) ∧ (R ≤ ρ → stretch r r' R ρ = ρ) ∧
      stretch r' r R (stretch r r' R ρ) = ρ ∧ (0 < ρ → 0 < stretch r r' R ρ) := by
  have hd := sub_pos.2 hR
  have hd' := sub_pos.2 hR'
  have hq : 0 < r' / r := div_pos hr' hr
  unfold stretch
  by_cases h₁ : ρ ≤ r
  · rw [if_pos h₁]
    have hle : ρ * (r' / r) ≤ r' := by
      calc ρ * (r' / r) ≤ r * (r' / r) := mul_le_mul_of_nonneg_right h₁ hq.le
        _ = r' := by field_simp
    refine ⟨fun _ => hle, fun h => ?_, fun _ => by linarith, fun h => by linarith, ?_,
      fun h => mul_pos h hq⟩
    · obtain rfl : ρ = r := le_antisymm h₁ h
      exact (le_of_eq (by field_simp))
    · rw [if_pos hle]; field_simp
  · rw [if_neg h₁]
    push Not at h₁
    by_cases h₂ : ρ ≤ R
    · rw [if_pos h₂]
      set q := (R - r') / (R - r) with hqdef
      have hq' : 0 < q := div_pos hd' hd
      have hge : r' < r' + (ρ - r) * q := lt_add_of_pos_right _ (mul_pos (sub_pos.2 h₁) hq')
      have hle : r' + (ρ - r) * q ≤ R := by
        have : (ρ - r) * q ≤ (R - r) * q := mul_le_mul_of_nonneg_right (by linarith) hq'.le
        rw [hqdef, mul_div_cancel₀ _ hd.ne'] at this
        linarith
      refine ⟨fun h => by linarith, fun _ => hge.le, fun _ => hle, fun h => ?_, ?_,
        fun _ => by linarith⟩
      · obtain rfl : ρ = R := le_antisymm h₂ h
        rw [hqdef, mul_div_cancel₀ _ hd.ne']
        ring
      · rw [if_neg (not_le.2 hge), if_pos hle, hqdef]
        field_simp
        ring
    · rw [if_neg h₂]
      push Not at h₂
      refine ⟨fun h => by linarith, fun _ => by linarith, fun h => by linarith, fun _ => rfl,
        ?_, fun h => h⟩
      rw [if_neg (by linarith), if_neg (by linarith)]

end Stretch

/-- **The twist.**  Curves that cross each circle about `c` of radius between `r` and `R` once,
in cyclic order, are carried onto other such curves with the same ends on the outer circle by a
homeomorphism of the plane that fixes the points beyond it and takes the disc of radius `r` to
that of radius `r'`. -/
theorem exists_twist (c : ℝ × ℝ) {r r' R : ℝ} (hr : 0 < r) (hr' : 0 < r') (hR : r < R)
    (hR' : r' < R) {β α : ℕ → ℝ → ℝ} (hβc : ∀ i, Continuous (β i)) (hαc : ∀ i, Continuous (α i))
    (hβ : ∀ ρ ∈ Icc r R, IsKnots n fun i => β i ρ)
    (hα : ∀ σ ∈ Icc r' R, IsKnots n fun i => α i σ) (hend : ∀ i, α i R = β i R) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, R ≤ ‖planeVector c x‖ → h x = x) ∧
      h '' roundDisc c r = roundDisc c r' ∧
      ∀ ρ ∈ Icc r R, ∀ i < n, h (polarPoint c ρ (β i ρ)) =
        polarPoint c (stretch r r' R ρ) (α i (stretch r r' R ρ)) := by
  classical
  have hS := stretch_spec hr hr' hR hR'
  have hT := stretch_spec hr' hr hR' hR
  -- the radius moved into the range of the curves
  set cl : ℝ → ℝ → ℝ := fun s ρ => max s (min ρ R) with hcl
  have hmem : ∀ ρ, cl r ρ ∈ Icc r R := fun ρ => ⟨le_max_left _ _, max_le hR.le (min_le_right _ _)⟩
  have hmem' : ∀ ρ, cl r' ρ ∈ Icc r' R :=
    fun ρ => ⟨le_max_left _ _, max_le hR'.le (min_le_right _ _)⟩
  have himg : ∀ ρ ∈ Icc r R, stretch r r' R ρ ∈ Icc r' R :=
    fun ρ h => ⟨(hS ρ).2.1 h.1, (hS ρ).2.2.1 h.2⟩
  have himg' : ∀ ρ ∈ Icc r' R, stretch r' r R ρ ∈ Icc r R :=
    fun ρ h => ⟨(hT ρ).2.1 h.1, (hT ρ).2.2.1 h.2⟩
  have hcomm : ∀ ρ, cl r' (stretch r r' R ρ) = stretch r r' R (cl r ρ) := by
    intro ρ
    show max r' (min (stretch r r' R ρ) R) = stretch r r' R (max r (min ρ R))
    rcases le_total ρ r with h | h
    · rw [min_eq_left ((hS ρ).1 h |>.trans hR'.le), min_eq_left (h.trans hR.le),
        max_eq_left ((hS ρ).1 h), max_eq_left h]
      exact le_antisymm ((hS r).2.1 le_rfl) ((hS r).1 le_rfl)
    · rcases le_total ρ R with h' | h'
      · rw [min_eq_left ((hS ρ).2.2.1 h'), min_eq_left h', max_eq_right ((hS ρ).2.1 h),
          max_eq_right h]
      · rw [(hS ρ).2.2.2.1 h', min_eq_right h', max_eq_right hR'.le, max_eq_right hR.le,
          (hS R).2.2.2.1 le_rfl]
  set F : ℝ → ℝ → ℝ := fun ρ => circleLift n (fun i => β i (cl r ρ))
    (fun i => α i (stretch r r' R (cl r ρ))) with hFdef
  set G : ℝ → ℝ → ℝ := fun σ => circleLift n (fun i => α i (cl r' σ))
    (fun i => β i (stretch r' r R (cl r' σ))) with hGdef
  have hFk : ∀ ρ, IsKnots n fun i => α i (stretch r r' R (cl r ρ)) :=
    fun ρ => hα _ (himg _ (hmem ρ))
  have hGk : ∀ σ, IsKnots n fun i => β i (stretch r' r R (cl r' σ)) :=
    fun σ => hβ _ (himg' _ (hmem' σ))
  have hFp : ∀ ρ θ (k : ℤ), F ρ (θ + k * (2 * π)) = F ρ θ + k * (2 * π) :=
    fun ρ θ k => circleLift_add_int (hFk ρ).2.2 θ k
  have hGp : ∀ σ θ (k : ℤ), G σ (θ + k * (2 * π)) = G σ θ + k * (2 * π) :=
    fun σ θ k => circleLift_add_int (hGk σ).2.2 θ k
  have hclc : ∀ s, Continuous (cl s) := fun s =>
    continuous_const.max (continuous_id.min continuous_const)
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 p.2 :=
    continuous_circleLift (fun i => (hβc i).comp ((hclc r).comp continuous_fst))
      (fun i => (hαc i).comp ((continuous_stretch hr hR r').comp ((hclc r).comp continuous_fst)))
      continuous_snd fun p => hβ _ (hmem p.1)
  have hGc : Continuous fun p : ℝ × ℝ => G p.1 p.2 :=
    continuous_circleLift (fun i => (hαc i).comp ((hclc r').comp continuous_fst))
      (fun i => (hβc i).comp ((continuous_stretch hr' hR' r).comp ((hclc r').comp continuous_fst)))
      continuous_snd fun p => hα _ (hmem' p.1)
  have hzero : ∀ s s', 0 < s → stretch s s' R 0 = 0 := fun s s' h => by
    simp [stretch, h.le]
  have hGF : ∀ ρ θ, 0 < ρ → G (stretch r r' R ρ) (F ρ θ) = θ := by
    intro ρ θ _
    simp only [hFdef, hGdef, hcomm, (hS (cl r ρ)).2.2.2.2.1]
    exact circleLift_comp (hβ _ (hmem ρ)) (hFk ρ) θ
  have hcomm' : ∀ σ, cl r (stretch r' r R σ) = stretch r' r R (cl r' σ) := by
    intro σ
    rw [← (hS (cl r (stretch r' r R σ))).2.2.2.2.1, ← hcomm, (hT σ).2.2.2.2.1]
  have hFG : ∀ σ θ, 0 < σ → F (stretch r' r R σ) (G σ θ) = θ := by
    intro σ θ _
    simp only [hFdef, hGdef, hcomm', (hT (cl r' σ)).2.2.2.2.1]
    exact circleLift_comp (hα _ (hmem' σ)) (hGk σ) θ
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := polarMap c (stretch r r' R) F
      invFun := polarMap c (stretch r' r R) G
      left_inv := polarMap_polarMap (hzero r r' hr) (hzero r' r hr') (fun ρ => (hS ρ).2.2.2.2.2)
        (fun ρ _ => (hS ρ).2.2.2.2.1) hGF hGp
      right_inv := polarMap_polarMap (hzero r' r hr') (hzero r r' hr)
        (fun ρ => (hT ρ).2.2.2.2.2) (fun ρ _ => (hT ρ).2.2.2.2.1) hFG hFp
      continuous_toFun := continuous_polarMap (continuous_stretch hr hR r') (hzero r r' hr) hFc
        hFp
      continuous_invFun := continuous_polarMap (continuous_stretch hr' hR' r) (hzero r' r hr')
        hGc hGp }
  refine ⟨h, fun x hx => ?_, ?_, fun ρ hρ i hi => ?_⟩
  · show polarMap c _ F x = x
    have e : cl r ‖planeVector c x‖ = R := by
      show max r (min _ R) = R
      rw [min_eq_right hx, max_eq_right hR.le]
    conv_rhs => rw [← polarPoint_planeVector c x]
    rw [polarMap, (hS _).2.2.2.1 hx]
    congr 1
    have eR := (hS R).2.2.2.1 le_rfl
    simp only [hFdef, e, eR, hend]
    exact circleLift_self (hβ R ⟨hR.le, le_rfl⟩) _
  · ext y
    simp only [mem_image, mem_roundDisc_iff hr.le, mem_roundDisc_iff hr'.le]
    constructor
    · rintro ⟨x, hx, rfl⟩
      show ‖planeVector c (polarMap c (stretch r r' R) F x)‖ ≤ r'
      rcases eq_or_ne ‖planeVector c x‖ 0 with h0 | h0
      · rw [polarMap, h0, hzero r r' hr, norm_planeVector_polarPoint c le_rfl]
        exact hr'.le
      · rw [polarMap, norm_planeVector_polarPoint c
          ((hS _).2.2.2.2.2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).le]
        exact (hS _).1 hx
    · intro hy
      refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
      show ‖planeVector c (polarMap c (stretch r' r R) G y)‖ ≤ r
      rcases eq_or_ne ‖planeVector c y‖ 0 with h0 | h0
      · rw [polarMap, h0, hzero r' r hr', norm_planeVector_polarPoint c le_rfl]
        exact hr.le
      · rw [polarMap, norm_planeVector_polarPoint c
          ((hT _).2.2.2.2.2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).le]
        exact (hT _).1 hy
  · show polarMap c _ F _ = _
    rw [polarMap_polarPoint hFp (hr.trans_le hρ.1)]
    congr 1
    have e : cl r ρ = ρ := by
      show max r (min ρ R) = ρ
      rw [min_eq_left hρ.2, max_eq_right hρ.1]
    simp only [hFdef, e]
    exact circleLift_knot (hβ ρ hρ) hi

end FloerLinks.MovePlacement

end
