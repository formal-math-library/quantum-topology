/-
A map of a double torus to the circle which winds once round one of the two tori.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.DoubleTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A map to the circle

A double torus has a smooth map to the circle which winds once in one direction of the lower torus
and not at all in the other directions.  In the coordinates of the two tori it has an angle.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusAngle up low c α β`: the angles of the map `c` on the two tori.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.exists_circleMap`
-/

open scoped ContDiff Manifold Topology
open Set Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The functions `α` and `β` are angles of the map `c` to the circle on the upper and on the lower
torus; `c` winds once in the direction of `i` on the lower torus, and not in the other directions.
-/
structure IsTorusAngle {R : Type*} (up low : ℂ → R) (c : R → Circle) (α β : ℂ → ℝ) : Prop where
  continuousOn_up : ContinuousOn α holedPlane
  continuousOn_low : ContinuousOn β holedPlane
  apply_up (z : ℂ) : z ∈ holedPlane → c (up z) = Circle.exp (2 * π * α z)
  apply_low (z : ℂ) : z ∈ holedPlane → c (low z) = Circle.exp (2 * π * β z)
  up_add (z : ℂ) (m n : ℤ) : z ∈ holedPlane → α (z + ⟨m, n⟩) = α z
  low_add (z : ℂ) (m n : ℤ) : z ∈ holedPlane → β (z + ⟨m, n⟩) = β z + n
  eq_ringInversion (z : ℂ) : z ∈ gluingRing → α z = β (ringInversion z)

/-- A function which grows by one over every interval of length one and is constant about the
integers. -/
def turns (y : ℝ) : ℝ := stair (fun q => (q / 2 : ℤ)) (4 * y + 3 / 2)

theorem contDiff_turns : ContDiff ℝ ∞ turns :=
  (contDiff_stair _).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem turns_add_int (y : ℝ) (n : ℤ) : turns (y + n) = turns y + n := by
  have h : 4 * (y + n) + 3 / 2 = 4 * y + 3 / 2 + 2 * (2 * n : ℤ) := by
    push_cast
    ring
  have h1 : ∀ q : ℤ, (q + 2 * n) / 2 = q / 2 + n := fun q => by omega
  rw [turns, turns, h, ← stair_shift]
  simp only [stair, h1]
  push_cast
  ring

theorem turns_eq {y : ℝ} {q : ℤ} (h1 : 2 * (q : ℝ) ≤ 4 * y + 3 / 2)
    (h2 : 4 * y + 3 / 2 ≤ 2 * q + 3) : turns y = (q / 2 : ℤ) +
      (((q + 1) / 2 : ℤ) - (q / 2 : ℤ)) * smoothTransition (4 * y + 3 / 2 - 2 * q - 1) :=
  stair_eq _ h1 h2

theorem turns_eq_zero {y : ℝ} (hy : |y| ≤ 3 / 8) : turns y = 0 := by
  rw [abs_le] at hy
  rw [turns_eq (q := 0) (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2])]
  norm_num

theorem abs_turns_lt {y : ℝ} (hy : |y| < 1 / 2) : |turns y| < 1 / 2 := by
  rw [abs_lt] at hy ⊢
  rcases le_or_gt |y| (3 / 8) with h | h
  · rw [turns_eq_zero h]
    norm_num
  rcases lt_abs.1 h with h | h
  · rw [turns_eq (q := 1) (by push_cast; linarith) (by push_cast; linarith [hy.2])]
    have h1 := smoothTransition_lt_half (x := 4 * y + 3 / 2 - 2 * ((1 : ℤ) : ℝ) - 1)
      (by push_cast; linarith [hy.2])
    have h2 := smoothTransition.nonneg (4 * y + 3 / 2 - 2 * ((1 : ℤ) : ℝ) - 1)
    norm_num at h1 h2 ⊢
    constructor <;> linarith
  · rw [turns_eq (q := -1) (by push_cast; linarith [hy.1]) (by push_cast; linarith)]
    have h1 := half_lt_smoothTransition (x := 4 * y + 3 / 2 - 2 * ((-1 : ℤ) : ℝ) - 1)
      (by push_cast; linarith [hy.1])
    have h2 := smoothTransition.le_one (4 * y + 3 / 2 - 2 * ((-1 : ℤ) : ℝ) - 1)
    norm_num at h1 h2 ⊢
    constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R}

theorem IsHoledTorus.continuousOn {p : ℂ → R} (h : IsHoledTorus I p) : ContinuousOn p holedPlane :=
  fun z hz => (h.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.continuousWithinAt

/-- The angles of a homotopic map. -/
theorem IsTorusAngle.mul_exp {c₀ : R → Circle} {α β : ℂ → ℝ} (hc₀ : IsTorusAngle up low c₀ α β)
    (h : IsDoubleTorus I up low) {u : R → ℝ} (hu : Continuous u) {c : R → Circle}
    (hc : ∀ x, c x = c₀ x * Circle.exp (2 * π * u x)) :
    IsTorusAngle up low c (fun z => α z + u (up z)) fun z => β z + u (low z) where
  continuousOn_up := hc₀.continuousOn_up.add
    (hu.comp_continuousOn h.isHoledTorus_up.continuousOn)
  continuousOn_low := hc₀.continuousOn_low.add
    (hu.comp_continuousOn h.isHoledTorus_low.continuousOn)
  apply_up z hz := by rw [hc, hc₀.apply_up z hz, mul_add, Circle.exp_add]
  apply_low z hz := by rw [hc, hc₀.apply_low z hz, mul_add, Circle.exp_add]
  up_add z m n hz := by rw [hc₀.up_add z m n hz, h.isHoledTorus_up.add_eq hz]
  low_add z m n hz := by
    rw [hc₀.low_add z m n hz, h.isHoledTorus_low.add_eq hz, add_right_comm]
  eq_ringInversion z hz := by rw [hc₀.eq_ringInversion z hz, h.up_eq hz]

theorem exp_two_pi_turns_add (z : ℂ) (m n : ℤ) :
    Circle.exp (2 * π * turns (z + ⟨m, n⟩).im) = Circle.exp (2 * π * turns z.im) := by
  rw [Complex.add_im, turns_add_int, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

/-- The angles of a map which turns in one direction of the lower torus and is constant off it. -/
theorem IsDoubleTorus.isTorusAngle (h : IsDoubleTorus I up low) {c : R → Circle}
    (hc : Continuous c) (hc1 : ∀ z ∈ holedPlane, c (low z) = Circle.exp (2 * π * turns z.im))
    (hc2 : ∀ x, x ∉ low '' holedPlane → c x = 1) :
    IsTorusAngle up low c (fun z => (c (up z) : ℂ).arg / (2 * π)) fun z => turns z.im := by
  have hc5 : ∀ z ∈ gluingRing, (c (up z) : ℂ).arg = 2 * π * turns (ringInversion z).im ∧
      (c (up z) : ℂ).arg ≠ π := fun z hz => by
    have h1 := abs_turns_lt (lt_of_le_of_lt (le_max_right _ _)
      (max_lt_of_mem_gluingRing (ringInversion_mem hz)))
    rw [abs_lt] at h1
    have h2 : 2 * π * turns (ringInversion z).im < π := by nlinarith [pi_pos]
    rw [h.up_eq hz, hc1 _ (gluingRing_subset_holedPlane (ringInversion_mem hz)),
      Circle.arg_exp (by nlinarith [pi_pos]) h2.le]
    exact ⟨rfl, h2.ne⟩
  have hc6 : ∀ z ∈ holedPlane, (c (up z) : ℂ) ∈ Complex.slitPlane := fun z hz => by
    by_cases hz' : up z ∈ low '' holedPlane
    · obtain ⟨z', hz', h1⟩ := hz'
      obtain ⟨w, hw, m, n, -, -, rfl, -⟩ := (h.eq_iff z z' hz hz').1 h1.symm
      rw [h.isHoledTorus_up.add_eq (gluingRing_subset_holedPlane hw)]
      exact Complex.mem_slitPlane_iff_arg.2 ⟨(hc5 w hw).2, Circle.coe_ne_zero _⟩
    · rw [hc2 _ hz']
      exact Complex.one_mem_slitPlane
  refine ⟨fun z hz => ?_, (contDiff_turns.continuous.comp Complex.continuous_im).continuousOn,
    fun z hz => ?_, hc1, fun z m n hz => ?_, fun z m n _ => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousAt (fun z => (c (up z) : ℂ)) z :=
      (continuous_subtype_val.comp hc).continuousAt.comp
        (h.isHoledTorus_up.1 z hz).contMDiffAt.continuousAt
    exact ((ContinuousAt.comp (f := fun z => (c (up z) : ℂ)) (Complex.continuousAt_arg (hc6 z hz))
      h1).div_const _).continuousWithinAt
  · show c (up z) = _
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  · show (c (up _) : ℂ).arg / _ = _
    rw [h.isHoledTorus_up.add_eq hz]
  · rw [Complex.add_im]
    exact turns_add_int _ _
  · show _ / _ = turns _
    rw [(hc5 z hz).1, mul_div_cancel_left₀ _ (by positivity)]

/-- **A map of a double torus to the circle**, with its angles. -/
theorem IsDoubleTorus.exists_circleMap [T2Space R] (h : IsDoubleTorus I up low) :
    ∃ (c : C(R, Circle)) (α β : ℂ → ℝ), IsTorusAngle up low c α β := by
  have hF : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ fun z : ℂ => Circle.exp (2 * π * turns z.im) :=
    contMDiff_circleExp.comp (contDiff_const.mul (contDiff_turns.comp
      Complex.imCLM.contDiff)).contMDiff
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_descend isOpen_holedPlane h.isHoledTorus_low.1
    hF.contMDiffOn (fun z hz z' hz' hzz' => by
      obtain ⟨m, n, rfl⟩ := (h.isHoledTorus_low.2 z z' hz hz').1 hzz'
      exact (exp_two_pi_turns_add z m n).symm) fun _ => 1
  let K : Set ℂ := Icc 0 1 ×ℂ Icc (1 / 4) (3 / 4)
  have hK : K ⊆ holedPlane := fun z hz m n =>
    Or.inr (lt_abs_sub_intCast ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ n)
  have hKc : IsClosed (low '' K) :=
    ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (h.isHoledTorus_low.continuousOn.mono hK)).isClosed
  have hc4 : ∀ x, x ∉ low '' K → c x = 1 := fun x hx => by
    by_cases hx' : x ∈ low '' holedPlane
    · obtain ⟨z, hz, rfl⟩ := hx'
      have h1 : low (z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩) = low z := h.isHoledTorus_low.add_eq hz _ _
      have h2 : z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩ ∉ K := fun h2 => hx ⟨_, h2, h1⟩
      have h3 : (z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩).re = Int.fract z.re := by
        simp [Int.fract, sub_eq_add_neg]
      have h4 : (z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩).im = Int.fract z.im := by
        simp [Int.fract, sub_eq_add_neg]
      rw [hc1 z hz, ← exp_two_pi_turns_add z (-⌊z.re⌋) (-⌊z.im⌋), h4]
      rw [Complex.mem_reProdIm, h3, h4, not_and, mem_Icc, mem_Icc, not_and_or, not_le, not_le] at h2
      have h5 := Int.fract_nonneg z.im
      have h6 := Int.fract_lt_one z.im
      rcases h2 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ with h7 | h7
      · rw [turns_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩), mul_zero, Circle.exp_zero]
      · have h8 : turns (Int.fract z.im - 1) = 0 :=
          turns_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩)
        have h9 := turns_add_int (Int.fract z.im - 1) 1
        rw [h8, Int.cast_one, sub_add_cancel, zero_add] at h9
        rw [h9, mul_one, Circle.exp_two_pi]
    · exact hc2 x hx'
  have hc : Continuous c := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx' : x ∈ low '' holedPlane
    · obtain ⟨z, hz, rfl⟩ := hx'
      exact (hc3 z hz).continuousAt
    · refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds fun hx => hx' (image_mono hK hx)] with y hy
      exact (hc4 y hy).symm
  exact ⟨⟨c, hc⟩, _, _, h.isTorusAngle hc hc1 hc2⟩

end FurtherProofs.PropertyP
