/-
The plane without a lattice of points pushed into a neighbourhood of the lines through the lattice.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A torus with one puncture is pushed into its two circles

On the torus `(ℝ/2π)²` without the point `(π, π)` there is a smooth injective immersion into any
neighbourhood of the two circles `u = 0`, `v = 0` which fixes these circles: blow up a disc at
the puncture, then move `u` towards `0` by a Möbius map of its circle, the more so the further
`v` is from `0`, and then the same with `u` and `v` exchanged.

## Main results

* `FloerLinks.Greene.Fibre.exists_push`: the map, in periodic coordinates of the plane.
-/

open Set Function Filter
open scoped ContDiff Topology Real

noncomputable section

namespace FloerLinks.Greene.Fibre

/-- The plane without the points of `(π, π) + 2πℤ²`. -/
def puncturedPlane : Set (ℝ × ℝ) :=
  {p | ¬(Real.cos p.1 = -1 ∧ Real.cos p.2 = -1)}

/-- A neighbourhood of the lines through the lattice. -/
def crossNhd (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 - Real.cos p.1 < ε ∨ 1 - Real.cos p.2 < ε}

/-- The translation by a vector of the lattice. -/
def latticeShift (m n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + m * (2 * π), p.2 + n * (2 * π))

/-- The punctured plane is open. -/
theorem isOpen_puncturedPlane : IsOpen puncturedPlane :=
  ((isClosed_eq (Real.continuous_cos.comp continuous_fst) continuous_const).inter
    (isClosed_eq (Real.continuous_cos.comp continuous_snd) continuous_const)).isOpen_compl

/-! ### The blow up -/

/-- The nearest representative of `u - π` modulo `2π`. -/
def centred (u : ℝ) : ℝ := u - π - round ((u - π) / (2 * π)) * (2 * π)

/-- The centred representative is at most `π` in absolute value. -/
theorem abs_centred_le (u : ℝ) : |centred u| ≤ π := by
  have h := abs_sub_round ((u - π) / (2 * π))
  have e : centred u = ((u - π) / (2 * π) - round ((u - π) / (2 * π))) * (2 * π) := by
    rw [centred, sub_mul _ _ (2 * π), div_mul_cancel₀ _ Real.two_pi_pos.ne']
  rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

/-- The cosine of the centred representative of `u` is `-cos u`. -/
theorem cos_centred (u : ℝ) : Real.cos (centred u) = -Real.cos u := by
  rw [centred, Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]

/-- The centred representative has period `2π`. -/
theorem centred_shift (u : ℝ) (m : ℤ) : centred (u + m * (2 * π)) = centred u := by
  have h : (u + m * (2 * π) - π) / (2 * π) = (u - π) / (2 * π) + m := by
    field_simp
    ring
  rw [centred, centred, h, round_add_intCast]
  push_cast
  ring

/-- Near a point of value less than `π` the representative is a translation. -/
theorem centred_eventuallyEq {u : ℝ} (h : |centred u| < π) :
    ∀ᶠ x in 𝓝 u, centred x = centred u + (x - u) := by
  have hr : ∀ x, |centred u + (x - u)| < π → centred x = centred u + (x - u) := fun x hx => by
    set j := round ((u - π) / (2 * π))
    have he : (x - π) / (2 * π) = (centred u + (x - u)) / (2 * π) + j := by
      unfold centred
      field_simp
      simp only [j]
      ring_nf
    have h0 : round ((centred u + (x - u)) / (2 * π)) = 0 := by
      rw [round_eq_zero_iff]
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      exact ⟨by rw [le_div_iff₀ Real.two_pi_pos]; linarith,
        by rw [div_lt_iff₀ Real.two_pi_pos]; linarith⟩
    rw [centred, he, round_add_intCast, h0, zero_add]
    show x - π - (j : ℝ) * (2 * π) = u - π - (j : ℝ) * (2 * π) + (x - u)
    ring
  exact ((isOpen_lt (f := fun x => |centred u + (x - u)|) (by fun_prop) continuous_const).mem_nhds
    (by simpa using h) : {x | |centred u + (x - u)| < π} ∈ 𝓝 u) |> mem_of_superset <| hr

/-- The offset of a point from the nearest puncture. -/
def offset (p : ℝ × ℝ) : ℂ := ⟨centred p.1, centred p.2⟩

/-- The offset from the nearest puncture vanishes at no point of the punctured plane. -/
theorem offset_ne_zero {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) : offset p ≠ 0 := fun h => by
  have h1 : centred p.1 = 0 := congrArg Complex.re h
  have h2 : centred p.2 = 0 := congrArg Complex.im h
  refine hp ⟨?_, ?_⟩
  · have := cos_centred p.1
    rw [h1, Real.cos_zero] at this
    linarith
  · have := cos_centred p.2
    rw [h2, Real.cos_zero] at this
    linarith

/-- Push a point of `ℂ` away from the origin by `φ` of its distance. -/
def radialPush (φ : ℝ → ℝ) (z : ℂ) : ℂ := z + (φ ‖z‖ / ‖z‖) • z

/-- The radial push adds `φ` of the distance to the distance from the origin. -/
theorem norm_radialPush {φ : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ φ ‖z‖) :
    ‖radialPush φ z‖ = ‖z‖ + φ ‖z‖ := by
  have hn := norm_pos_iff.2 hz
  rw [radialPush, show z + (φ ‖z‖ / ‖z‖) • z = (1 + φ ‖z‖ / ‖z‖) • z by
    rw [add_smul, one_smul], norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
    div_mul_cancel₀ _ hn.ne']

/-- The radial push is an immersion off the origin where the profile moves
outwards and its slope exceeds `-1`. -/
theorem injective_fderiv_radialPush {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {z : ℂ} (hz : z ≠ 0)
    (h0 : 0 ≤ φ ‖z‖) (h1 : 0 < 1 + deriv φ ‖z‖) :
    Injective (fderiv ℝ (radialPush φ) z) := by
  have hn := norm_pos_iff.2 hz
  set L : ℂ →L[ℝ] ℝ := ‖z‖⁻¹ • innerSL ℝ z
  have hnorm : HasFDerivAt (fun y : ℂ => ‖y‖) L z := by
    have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y =>
      (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv ?_
    ext w
    simp [L, Real.sqrt_sq (norm_nonneg z)]
    ring
  have hφd : HasDerivAt φ (deriv φ ‖z‖) ‖z‖ :=
    (hφ.differentiable (by simp) _).hasDerivAt
  have hq : HasDerivAt (fun r => φ r / r) ((deriv φ ‖z‖ * ‖z‖ - φ ‖z‖) / ‖z‖ ^ 2) ‖z‖ := by
    simpa using hφd.fun_div (hasDerivAt_id ‖z‖) hn.ne'
  have hD : HasFDerivAt (radialPush φ) (ContinuousLinearMap.id ℝ ℂ +
      ((φ ‖z‖ / ‖z‖) • ContinuousLinearMap.id ℝ ℂ +
        (((deriv φ ‖z‖ * ‖z‖ - φ ‖z‖) / ‖z‖ ^ 2) • L).smulRight z)) z :=
    (hasFDerivAt_id z).add ((hq.comp_hasFDerivAt z hnorm).smul (hasFDerivAt_id z))
  rw [hD.fderiv, injective_iff_map_eq_zero]
  intro w hw
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, L, innerSL_apply_apply] at hw
  set σ := inner ℝ z w
  have hσ : (1 + deriv φ ‖z‖) * σ = 0 := by
    have h := congrArg (inner ℝ z) hw
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_zero_right] at h
    have e : σ = inner ℝ z w := rfl
    rw [← e] at h
    field_simp at h
    refine mul_left_cancel₀ hn.ne' ?_
    linear_combination h
  rw [(mul_eq_zero.1 hσ).resolve_left h1.ne', mul_zero, mul_zero, zero_smul, add_zero] at hw
  have hpos : (0 : ℝ) < 1 + φ ‖z‖ / ‖z‖ := by positivity
  rw [show w + (φ ‖z‖ / ‖z‖) • w = (1 + φ ‖z‖ / ‖z‖) • w by rw [add_smul, one_smul]] at hw
  exact (smul_eq_zero.1 hw).resolve_left hpos.ne'

/-- A profile which pushes outwards inside radius two and keeps the distances
above a positive bound. -/
theorem exists_radial_profile : ∃ (φ : ℝ → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ ∞ φ ∧ (∀ r, 0 ≤ φ r) ∧
    (∀ r, 2 ≤ r → φ r = 0) ∧ (∀ r, 0 < 1 + deriv φ r) ∧ ∀ r, 0 ≤ r → c ≤ r + φ r := by
  set h : ℝ → ℝ := fun r => Real.smoothTransition (2 - r) * Real.smoothTransition (2 + r)
  have hh : ContDiff ℝ ∞ h :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
  have hs : HasCompactSupport h := HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2))
    fun r hr => by
      simp only [mem_Icc, not_and_or, not_le] at hr
      rcases hr with hr | hr
      · simp [h, Real.smoothTransition.zero_of_nonpos (show 2 + r ≤ 0 by linarith)]
      · simp [h, Real.smoothTransition.zero_of_nonpos (show 2 - r ≤ 0 by linarith)]
  obtain ⟨M, hM⟩ := hs.deriv.exists_bound_of_continuous (hh.continuous_deriv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h0 : ∀ r, 0 ≤ h r := fun r =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  set a := 1 / (M + 1)
  have ha : 0 < a := by positivity
  have haM : a * M < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  refine ⟨fun r => a * h r, min 1 a, lt_min one_pos ha, contDiff_const.mul hh,
    fun r => mul_nonneg ha.le (h0 r), fun r hr => ?_, fun r => ?_, fun r hr => ?_⟩
  · simp [h, Real.smoothTransition.zero_of_nonpos (show 2 - r ≤ 0 by linarith)]
  · rw [deriv_const_mul _ (hh.differentiable (by simp) r)]
    have h1 : |a * deriv h r| ≤ a * M := by
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (hM r) ha.le
    linarith [(abs_le.1 h1).1]
  · rcases le_or_gt 1 r with h1 | h1
    · exact (min_le_left _ _).trans (h1.trans (le_add_of_nonneg_right (mul_nonneg ha.le (h0 r))))
    · have e : h r = 1 := by
        simp [h, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - r by linarith),
          Real.smoothTransition.one_of_one_le (show 1 ≤ 2 + r by linarith)]
      show min 1 a ≤ r + a * h r
      rw [e, mul_one]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left hr)

/-- The blow up of the punctures. -/
theorem exists_blowUp : ∃ (B : ℝ × ℝ → ℝ × ℝ) (η : ℝ), 0 < η ∧ ContDiffOn ℝ ∞ B puncturedPlane ∧
    (∀ m n p, B (latticeShift m n p) = latticeShift m n (B p)) ∧
    (∀ p ∈ puncturedPlane, Injective (fderiv ℝ B p)) ∧
    (∀ p ∈ puncturedPlane, ∀ q ∈ puncturedPlane, ∀ m n, B p = latticeShift m n (B q) →
      p = latticeShift m n q) ∧
    (∀ t, B (t, 0) = (t, 0) ∧ B (0, t) = (0, t)) ∧
    ∀ p ∈ puncturedPlane, η ≤ 1 + Real.cos (B p).1 ∨ η ≤ 1 + Real.cos (B p).2 := by
  obtain ⟨φ, c, hc, hφ, hφ0, hφ2, hφd, hφc⟩ := exists_radial_profile
  let E : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  let B : ℝ × ℝ → ℝ × ℝ := fun p => p + E ((φ ‖offset p‖ / ‖offset p‖) • offset p)
  have hBo : ∀ p, B p = p + E (radialPush φ (offset p) - offset p) := fun p => by
    simp [B, radialPush]
  have hoff : ∀ m n p, offset (latticeShift m n p) = offset p := fun m n p => by
    simp only [offset, latticeShift, centred_shift]
  -- far from the punctures it is the identity, near them it is the radial push
  have hfar : ∀ p, 2 ≤ ‖offset p‖ → B p = p := fun p hp => by simp [B, hφ2 _ hp]
  have hloc : ∀ p ∈ puncturedPlane, (∀ᶠ q in 𝓝 p, B q = q) ∨ ∃ d : ℝ × ℝ,
      (∀ᶠ q in 𝓝 p, B q = E (radialPush φ (Complex.equivRealProdCLM.symm (q - d))) + d) ∧
        Complex.equivRealProdCLM.symm (p - d) = offset p := by
    intro p hp
    by_cases h : |centred p.1| ≤ 5 / 2 ∧ |centred p.2| ≤ 5 / 2
    · right
      refine ⟨(p.1 - centred p.1, p.2 - centred p.2), ?_, Complex.ext (by simp [offset])
        (by simp [offset])⟩
      have hπ := Real.pi_gt_three
      filter_upwards [(continuous_fst.tendsto p).eventually
          (centred_eventuallyEq (show |centred p.1| < π by linarith [h.1])),
        (continuous_snd.tendsto p).eventually
          (centred_eventuallyEq (show |centred p.2| < π by linarith [h.2]))] with q h1 h2
      have e : Complex.equivRealProdCLM.symm (q - (p.1 - centred p.1, p.2 - centred p.2)) =
          offset q := by
        apply Complex.ext <;> simp [offset, h1, h2] <;> ring
      rw [hBo, e, map_sub]
      refine Prod.ext ?_ ?_ <;> simp [E, offset, h1, h2] <;> ring
    · left
      rw [not_and_or, not_le, not_le] at h
      have key : ∀ x : ℝ, 5 / 2 < |centred x| → Real.cos (5 / 2) > -Real.cos x := fun x hx => by
        rw [← cos_centred, ← Real.cos_abs (centred x)]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (abs_centred_le x) hx
      have back : ∀ x : ℝ, -Real.cos x < Real.cos (5 / 2) → 2 ≤ |centred x| := fun x hx => by
        by_contra hlt
        have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (centred x))
          (by linarith [Real.pi_gt_three] : (5 / 2 : ℝ) ≤ π) (by linarith : |centred x| ≤ 5 / 2)
        rw [Real.cos_abs, cos_centred] at this
        linarith
      have ho : IsOpen {q : ℝ × ℝ | -Real.cos q.1 < Real.cos (5 / 2) ∨
          -Real.cos q.2 < Real.cos (5 / 2)} :=
        (isOpen_lt (Real.continuous_cos.comp continuous_fst).neg continuous_const).union
          (isOpen_lt (Real.continuous_cos.comp continuous_snd).neg continuous_const)
      filter_upwards [ho.mem_nhds (h.imp (key _) (key _))] with q hq
      refine hfar q ?_
      rcases hq with hq | hq
      · exact (back _ hq).trans (Complex.abs_re_le_norm (offset q))
      · exact (back _ hq).trans (Complex.abs_im_le_norm (offset q))
  have hout : ∀ p ∈ puncturedPlane, c ≤ ‖radialPush φ (offset p)‖ := fun p hp => by
    rw [norm_radialPush (offset_ne_zero hp) (hφ0 _)]
    exact hφc _ (norm_nonneg _)
  -- the centred representatives of the image
  have hrep : ∀ p ∈ puncturedPlane, offset (B p) = radialPush φ (offset p) := by
    intro p hp
    by_cases h2 : 2 ≤ ‖offset p‖
    · rw [hfar p h2, radialPush, hφ2 _ h2, zero_div, zero_smul, add_zero]
    · have hn := norm_radialPush (offset_ne_zero hp) (hφ0 ‖offset p‖)
      have hlt : ‖radialPush φ (offset p)‖ < π := by
        have hmono : StrictMono fun r => r + φ r := strictMono_of_deriv_pos fun r => by
          rw [deriv_fun_add differentiableAt_fun_id (hφ.differentiable (by simp) r)]
          simpa using hφd r
        have := hmono (not_le.1 h2)
        simp only [hφ2 2 le_rfl, add_zero] at this
        rw [hn]
        linarith [Real.pi_gt_three]
      set z := radialPush φ (offset p) with hz
      have hre := (Complex.abs_re_le_norm z).trans_lt hlt
      have him := (Complex.abs_im_le_norm z).trans_lt hlt
      have aux : ∀ u w : ℝ, |w| < π → centred (u + (w - centred u)) = w := fun u w hw => by
        have he : (u + (w - centred u) - π) / (2 * π) =
            w / (2 * π) + round ((u - π) / (2 * π)) := by
          unfold centred
          field_simp
          ring
        have h0 : round (w / (2 * π)) = 0 := by
          rw [round_eq_zero_iff]
          obtain ⟨h1, h2⟩ := abs_lt.1 hw
          exact ⟨by rw [le_div_iff₀ Real.two_pi_pos]; linarith,
            by rw [div_lt_iff₀ Real.two_pi_pos]; linarith⟩
        rw [centred, he, round_add_intCast, h0, zero_add]
        unfold centred
        ring
      rw [hBo, ← hz]
      exact Complex.ext (by simpa [offset, E] using aux p.1 z.re hre)
        (by simpa [offset, E] using aux p.2 z.im him)
  have hη : 0 < 1 - Real.cos (min (c / 2) 1) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (le_trans (min_le_right (c / 2) 1) (by linarith [Real.pi_gt_three]))
      (lt_min (half_pos hc) one_pos)
    rw [Real.cos_zero] at this
    linarith
  refine ⟨B, 1 - Real.cos (min (c / 2) 1), hη, fun p hp => ContDiffAt.contDiffWithinAt ?_,
    fun m n p => ?_, fun p hp => ?_, fun p hp q hq m n h => ?_, fun t => ?_, fun p hp => ?_⟩
  · rcases hloc p hp with h | ⟨d, h, he⟩
    · exact contDiffAt_id.congr_of_eventuallyEq h
    · refine ((E.contDiff.contDiffAt.comp p (?_ : ContDiffAt ℝ ∞ (fun q =>
        radialPush φ (Complex.equivRealProdCLM.symm (q - d))) p)).add
        contDiffAt_const).congr_of_eventuallyEq h
      have hz : Complex.equivRealProdCLM.symm (p - d) ≠ 0 := he ▸ offset_ne_zero hp
      refine ContDiffAt.comp p (g := radialPush φ)
        (f := fun q => Complex.equivRealProdCLM.symm (q - d))
        (contDiffAt_id.add (((hφ.contDiffAt.comp _ (contDiffAt_norm ℝ hz)).div
          (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz)).smul contDiffAt_id)) ?_
      exact
        (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  · simp only [B, hoff]
    simp only [latticeShift, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    constructor <;> ring
  · rcases hloc p hp with h | ⟨d, h, he⟩
    · rw [Filter.EventuallyEq.fderiv_eq h, fderiv_fun_id]
      exact injective_id
    · rw [Filter.EventuallyEq.fderiv_eq h, fderiv_add_const]
      have hz : Complex.equivRealProdCLM.symm (p - d) ≠ 0 := he ▸ offset_ne_zero hp
      have h1 := injective_fderiv_radialPush hφ hz (hφ0 _) (hφd _)
      have hd : HasFDerivAt (fun q => Complex.equivRealProdCLM.symm (q - d))
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p :=
        Complex.equivRealProdCLM.symm.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const d)
      have hr : DifferentiableAt ℝ (radialPush φ) (Complex.equivRealProdCLM.symm (p - d)) :=
        (contDiffAt_id.add (((hφ.contDiffAt.comp _ (contDiffAt_norm ℝ hz)).div
          (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz)).smul contDiffAt_id)).differentiableAt
            (n := ∞) (by simp)
      rw [HasFDerivAt.fderiv (f := fun x => E (radialPush φ
        (Complex.equivRealProdCLM.symm (x - d)))) (E.hasFDerivAt.comp p
          (HasFDerivAt.comp (g := radialPush φ)
        (f := fun x => Complex.equivRealProdCLM.symm (x - d)) p hr.hasFDerivAt hd))]
      exact (Complex.equivRealProdCLM.injective).comp
        (h1.comp Complex.equivRealProdCLM.symm.injective)
  · have hz : radialPush φ (offset p) = radialPush φ (offset q) := by
      rw [← hrep p hp, ← hrep q hq, h, hoff]
    have hn := congrArg norm hz
    rw [norm_radialPush (offset_ne_zero hp) (hφ0 _),
      norm_radialPush (offset_ne_zero hq) (hφ0 _)] at hn
    have hmono : StrictMono fun r => r + φ r := strictMono_of_deriv_pos fun r => by
      rw [deriv_fun_add differentiableAt_fun_id (hφ.differentiable (by simp) r)]
      simpa using hφd r
    have hnn : ‖offset p‖ = ‖offset q‖ := hmono.injective hn
    have hpq : offset p = offset q := by
      have hpos : (0 : ℝ) < 1 + φ ‖offset q‖ / ‖offset q‖ := by
        have := norm_pos_iff.2 (offset_ne_zero hq)
        have := hφ0 ‖offset q‖
        positivity
      rw [radialPush, radialPush, hnn] at hz
      refine smul_right_injective ℂ hpos.ne' ?_
      simpa [add_smul] using hz
    simp only [B, hpq] at h
    simp only [latticeShift, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · have h0 : |centred 0| = π := by
      have hh : round ((0 - π) / (2 * π)) = 0 := by
        rw [zero_sub, neg_div, show π / (2 * π) = 1 / 2 by field_simp, round_eq_zero_iff]
        norm_num
      rw [centred, hh]
      simp [abs_of_pos Real.pi_pos]
    constructor <;> refine hfar _ ?_
    · exact le_trans (h0 ▸ by linarith [Real.pi_gt_three]) (Complex.abs_im_le_norm (offset (t, 0)))
    · exact le_trans (h0 ▸ by linarith [Real.pi_gt_three]) (Complex.abs_re_le_norm (offset (0, t)))
  · have hn := (hrep p hp).symm ▸ hout p hp
    have hb : c / 2 ≤ |centred (B p).1| ∨ c / 2 ≤ |centred (B p).2| := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      have h2 := Complex.norm_le_abs_re_add_abs_im (offset (B p))
      have e1 : (offset (B p)).re = centred (B p).1 := rfl
      have e2 : (offset (B p)).im = centred (B p).2 := rfl
      rw [e1, e2] at h2
      linarith [hcon.1, hcon.2]
    have key : ∀ u, c / 2 ≤ |centred u| → 1 - Real.cos (min (c / 2) 1) ≤ 1 + Real.cos u := by
      intro u hu
      have := Real.cos_le_cos_of_nonneg_of_le_pi (le_min (half_pos hc).le zero_le_one)
        (abs_centred_le u) ((min_le_left _ _).trans hu)
      rw [Real.cos_abs, cos_centred] at this
      linarith
    exact hb.imp (key _) (key _)

/-! ### The two moves of the circle -/

/-- The lift `u - 2 arctan (r sin u / (1 + r cos u))` of the Möbius map which moves the unit
circle towards `1`. -/
def circleMove (r u : ℝ) : ℝ := u - 2 * Real.arctan (r * Real.sin u / (1 + r * Real.cos u))

/-- For `|r| < 1` the number `1 + r cos u` is positive. -/
theorem one_add_mul_cos_pos {r : ℝ} (hr : |r| < 1) (u : ℝ) : 0 < 1 + r * Real.cos u := by
  have : |r * Real.cos u| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one u)
  linarith [(abs_le.1 this).1]

/-- The move of the circle commutes with the shifts by multiples of `2π`. -/
theorem circleMove_shift (r u : ℝ) (m : ℤ) :
    circleMove r (u + m * (2 * π)) = circleMove r u + m * (2 * π) := by
  simp only [circleMove, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  ring

/-- The derivative of the move of the circle. -/
theorem hasDerivAt_circleMove {r : ℝ} (hr : |r| < 1) (u : ℝ) :
    HasDerivAt (circleMove r) ((1 - r ^ 2) / (1 + 2 * r * Real.cos u + r ^ 2)) u := by
  have hd := one_add_mul_cos_pos hr u
  have h := (hasDerivAt_id u).sub ((((Real.hasDerivAt_sin u).const_mul r).fun_div
    (((Real.hasDerivAt_cos u).const_mul r).const_add 1) hd.ne').arctan.const_mul 2)
  refine h.congr_deriv ?_
  have e : 1 + 2 * r * Real.cos u + r ^ 2 =
      (1 + r * Real.cos u) ^ 2 + (r * Real.sin u) ^ 2 := by
    linear_combination -(r ^ 2) * Real.sin_sq_add_cos_sq u
  have hpos : 0 < 1 + 2 * r * Real.cos u + r ^ 2 := by rw [e]; positivity
  rw [div_pow, one_add_div (pow_ne_zero 2 hd.ne'), ← e]
  field_simp
  linear_combination -(2 * r ^ 2) * Real.sin_sq_add_cos_sq u

/-- The derivative of the move of the circle is positive. -/
theorem circleMove_deriv_pos {r : ℝ} (hr : |r| < 1) (u : ℝ) :
    0 < (1 - r ^ 2) / (1 + 2 * r * Real.cos u + r ^ 2) := by
  refine div_pos (by nlinarith [sq_abs r, abs_nonneg r]) ?_
  nlinarith [pow_pos (one_add_mul_cos_pos hr u) 2, sq_nonneg (r * Real.sin u),
    Real.sin_sq_add_cos_sq u]

/-- The distance from `1` of the moved point of the circle. -/
theorem one_sub_cos_circleMove {r : ℝ} (hr : |r| < 1) (u : ℝ) :
    1 - Real.cos (circleMove r u) =
      (1 - r) ^ 2 * (1 - Real.cos u) / (1 + 2 * r * Real.cos u + r ^ 2) := by
  have hd := one_add_mul_cos_pos hr u
  set q := r * Real.sin u / (1 + r * Real.cos u) with hq
  have h1 : Real.cos (2 * Real.arctan q) = (1 - q ^ 2) / (1 + q ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  have h2 : Real.sin (2 * Real.arctan q) = 2 * q / (1 + q ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 + q ^ 2 by positivity)
    rw [show 2 * (q / √(1 + q ^ 2)) * (1 / √(1 + q ^ 2)) = 2 * q / (√(1 + q ^ 2) * √(1 + q ^ 2))
      by ring, hs]
  have e : 1 + 2 * r * Real.cos u + r ^ 2 =
      (1 + r * Real.cos u) ^ 2 + (r * Real.sin u) ^ 2 := by
    linear_combination -(r ^ 2) * Real.sin_sq_add_cos_sq u
  have hpos : 0 < 1 + 2 * r * Real.cos u + r ^ 2 := by rw [e]; positivity
  have hpos' := e ▸ hpos
  rw [circleMove, Real.cos_sub, h1, h2, hq, div_pow, one_sub_div (pow_ne_zero 2 hd.ne'),
    one_add_div (pow_ne_zero 2 hd.ne'), ← e, div_div_div_cancel_right₀ (pow_ne_zero 2 hd.ne'),
    show 2 * (r * Real.sin u / (1 + r * Real.cos u)) /
        ((1 + 2 * r * Real.cos u + r ^ 2) / (1 + r * Real.cos u) ^ 2) =
      2 * r * Real.sin u * (1 + r * Real.cos u) / (1 + 2 * r * Real.cos u + r ^ 2) by
      rw [div_div_eq_mul_div]; field_simp,
    mul_div_assoc', mul_div_assoc', ← add_div, one_sub_div hpos.ne']
  congr 1
  linear_combination (-(r * (2 + r * Real.cos u))) * Real.sin_sq_add_cos_sq u

/-- The move never leads away from `0`, and far from `π` it leads close to it. -/
theorem circleMove_estimate {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (u : ℝ) :
    1 - Real.cos (circleMove r u) ≤ 1 - Real.cos u ∧
      ∀ η, 0 < η → η ≤ 1 + Real.cos u → 1 / 2 ≤ r →
        1 - Real.cos (circleMove r u) ≤ 2 * (1 - r) / η := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg h0]
  have hu0 : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
  have hu1 : 0 ≤ 1 + Real.cos u := by linarith [Real.neg_one_le_cos u]
  have hden : 1 + 2 * r * Real.cos u + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 + Real.cos u) := by ring
  have hpos : 0 < 1 + 2 * r * Real.cos u + r ^ 2 := by
    rw [hden]
    have := sub_pos.2 h1
    positivity
  rw [one_sub_cos_circleMove hr]
  refine ⟨?_, fun η hη hu hr2 => ?_⟩
  · rw [div_le_iff₀ hpos, hden]
    nlinarith [mul_nonneg (mul_nonneg h0 hu1) hu0]
  · rw [div_le_div_iff₀ hpos hη, hden]
    have a1 : (1 - r) ^ 2 * (1 - Real.cos u) * η ≤ (1 - r) * 2 * η := by
      have : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
      have h2 : (1 - r) ^ 2 * (1 - Real.cos u) ≤ (1 - r) * 2 :=
        mul_le_mul this (by linarith [Real.neg_one_le_cos u]) hu0 (by linarith)
      exact mul_le_mul_of_nonneg_right h2 hη.le
    have a2 : η ≤ (1 - r) ^ 2 + 2 * r * (1 + Real.cos u) := by nlinarith
    nlinarith

/-- The strength of the move, depending on the other coordinate. -/
def strength (R δ x : ℝ) : ℝ := R * (1 - Real.cos x) / (1 - Real.cos x + δ)

/-- The strength lies in `[0, 1)` and is bounded below away from the punctures. -/
theorem strength_spec {R δ : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ strength R δ x ∧ strength R δ x < 1 ∧
      ∀ ε, 0 < ε → ε ≤ 1 - Real.cos x → R * ε / (ε + δ) ≤ strength R δ x := by
  have h0 : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  refine ⟨by unfold strength; positivity, ?_, fun ε hε hx => ?_⟩
  · rw [strength, div_lt_one (by linarith)]
    nlinarith
  · rw [strength, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hR hδ.le) (sub_nonneg.2 hx)]

/-- Both moves, one after the other. -/
theorem exists_moves {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ F ∧
      (∀ m n p, F (latticeShift m n p) = latticeShift m n (F p)) ∧
      (∀ p, Injective (fderiv ℝ F p)) ∧ Injective F ∧
      (∀ t, F (t, 0) = (t, 0) ∧ F (0, t) = (0, t)) ∧
      ∀ p, η ≤ 1 + Real.cos p.1 ∨ η ≤ 1 + Real.cos p.2 → F p ∈ crossNhd ε := by
  -- the least strength that suffices
  set r₀ : ℝ := max (1 / 2) (1 - ε * η / 4)
  have hr₀ : r₀ < 1 := max_lt (by norm_num) (by linarith [mul_pos hε hη])
  have hr₀0 : 0 < r₀ := lt_max_of_lt_left (by norm_num)
  set R := (1 + r₀) / 2 with hRdef
  have hR : 0 ≤ R := by linarith
  have hR1 : R < 1 := by linarith
  set δ := ε * (R - r₀) / r₀ with hδdef
  have hδ : 0 < δ := div_pos (mul_pos hε (by linarith)) hr₀0
  have hkey : R * ε / (ε + δ) = r₀ := by
    rw [hδdef]
    have : R ≠ 0 := by linarith
    field_simp
    ring_nf
    field_simp
  let S := strength R δ
  have hS : ∀ x, |S x| < 1 := fun x => by
    rw [abs_of_nonneg (strength_spec hR hR1 hδ x).1]
    exact (strength_spec hR hR1 hδ x).2.1
  have hSs : ContDiff ℝ ∞ S :=
    (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).div
      ((contDiff_const.sub Real.contDiff_cos).add contDiff_const)
      fun x => (add_pos_of_nonneg_of_pos (by linarith [Real.cos_le_one x]) hδ).ne'
  let F₁ : ℝ × ℝ → ℝ × ℝ := fun p => (circleMove (S p.2) p.1, p.2)
  let F₂ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, circleMove (S p.1) p.2)
  have hm : ∀ {f g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p => circleMove (S (g p)) (f p) := fun {f g} hf hg =>
    hf.sub (contDiff_const.mul (Real.contDiff_arctan.comp (((hSs.comp hg).mul
      (Real.contDiff_sin.comp hf)).div (contDiff_const.add ((hSs.comp hg).mul
        (Real.contDiff_cos.comp hf))) fun p => (one_add_mul_cos_pos (hS _) _).ne')))
  have h1s : ContDiff ℝ ∞ F₁ := (hm contDiff_fst contDiff_snd).prodMk contDiff_snd
  have h2s : ContDiff ℝ ∞ F₂ := contDiff_fst.prodMk (hm contDiff_snd contDiff_fst)
  have hinj : ∀ x, Injective (circleMove (S x)) := fun x =>
    (strictMono_of_deriv_pos fun u => by
      rw [(hasDerivAt_circleMove (hS x) u).deriv]
      exact circleMove_deriv_pos (hS x) u).injective
  have hd : ∀ {F : ℝ × ℝ → ℝ × ℝ} (p v : ℝ × ℝ), ContDiff ℝ ∞ F → fderiv ℝ F p v = 0 →
      fderiv ℝ (fun q => (F q).1) p v = 0 ∧ fderiv ℝ (fun q => (F q).2) p v = 0 := by
    intro F p v hF h
    have hF' := (hF.differentiable (by simp) p).hasFDerivAt
    rw [hF'.fst.fderiv, hF'.snd.fderiv]
    simp [h]
  have hd1 : ∀ p, Injective (fderiv ℝ F₁ p) := fun p => by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    obtain ⟨e1, e2⟩ := hd p _ h1s h
    change fderiv ℝ Prod.snd p (a, b) = 0 at e2
    rw [fderiv_snd] at e2
    obtain rfl : b = 0 := e2
    have hl : HasDerivAt (fun t : ℝ => p + t • ((1 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add p
    have hc :=
      ((hm contDiff_fst contDiff_snd).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hl (by simp)
    have hc' : HasDerivAt (fun t => circleMove (S p.2) (p.1 + t))
        ((1 - S p.2 ^ 2) / (1 + 2 * S p.2 * Real.cos p.1 + S p.2 ^ 2)) 0 :=
      HasDerivAt.comp_const_add p.1 0 (by simpa using hasDerivAt_circleMove (hS p.2) p.1)
    have he := hc.unique (hc'.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp))
    rw [show ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) by simp, map_smul,
      show fderiv ℝ (fun q => (F₁ q).1) p ((1 : ℝ), (0 : ℝ)) = _ from he, smul_eq_mul] at e1
    simp [(mul_eq_zero.1 e1).resolve_right (circleMove_deriv_pos (hS p.2) p.1).ne']
  have hd2 : ∀ p, Injective (fderiv ℝ F₂ p) := fun p => by
    have hF : F₂ = Prod.swap ∘ F₁ ∘ Prod.swap := rfl
    have hs : ∀ q : ℝ × ℝ, HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := fun q =>
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    rw [hF, ((hs _).comp p (((h1s.differentiable (by simp) _).hasFDerivAt).comp p (hs p))).fderiv]
    exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective.comp
      ((hd1 _).comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective)
  have hlat : ∀ x : ℝ, ∀ m : ℤ, S (x + (m : ℝ) * (2 * π)) = S x := fun x m => by
    simp [S, strength, Real.cos_add_int_mul_two_pi]
  have hS0 : S 0 = 0 := by simp [S, strength]
  refine ⟨F₂ ∘ F₁, h2s.comp h1s, fun m n p => ?_, fun p => ?_,
    Injective.comp (fun p q h => ?_) (fun p q h => ?_), fun t => ?_, fun p hp => ?_⟩
  · simp [F₁, F₂, latticeShift, circleMove_shift, hlat]
  · rw [fderiv_comp p (h2s.differentiable (by simp) _) (h1s.differentiable (by simp) _)]
    exact (hd2 _).comp (hd1 _)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [F₂] at h1 h2
    exact Prod.ext h1 (hinj _ (h1 ▸ h2))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [F₁] at h1 h2
    exact Prod.ext (hinj _ (h2 ▸ h1)) h2
  · simp [F₁, F₂, hS0, circleMove]
  · have est := fun x u => circleMove_estimate (strength_spec hR hR1 hδ x).1
      (strength_spec hR hR1 hδ x).2.1 u
    -- far in one coordinate and not yet near in the other
    have go : ∀ x u, η ≤ 1 + Real.cos u → ε ≤ 1 - Real.cos x →
        1 - Real.cos (circleMove (S x) u) < ε := by
      intro x u hu hx
      have hs : r₀ ≤ S x := hkey ▸ (strength_spec hR hR1 hδ x).2.2 ε hε hx
      refine ((est x u).2 η hη hu ((le_max_left _ _).trans hs)).trans_lt ?_
      rw [div_lt_iff₀ hη]
      have : 1 - ε * η / 4 ≤ S x := (le_max_right _ _).trans hs
      linarith [mul_pos hε hη]
    show 1 - Real.cos (circleMove (S p.2) p.1) < ε ∨ 1 - Real.cos (circleMove _ p.2) < ε
    by_cases hv : 1 - Real.cos p.2 < ε
    · exact Or.inr ((est _ _).1.trans_lt hv)
    rcases hp with hp | hp
    · exact Or.inl (go _ _ hp (not_lt.1 hv))
    · by_cases hu : 1 - Real.cos (circleMove (S p.2) p.1) < ε
      · exact Or.inl hu
      · exact Or.inr (go _ _ hp (not_lt.1 hu))

/-- **The punctured torus goes into a neighbourhood of its two circles**, by a periodic smooth
immersion, injective on the torus, which fixes the circles. -/
theorem exists_push {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ P puncturedPlane ∧
      (∀ m n p, P (latticeShift m n p) = latticeShift m n (P p)) ∧
      (∀ p ∈ puncturedPlane, Injective (fderiv ℝ P p)) ∧
      (∀ p ∈ puncturedPlane, ∀ q ∈ puncturedPlane, ∀ m n, P p = latticeShift m n (P q) →
        p = latticeShift m n q) ∧
      (∀ t, P (t, 0) = (t, 0) ∧ P (0, t) = (0, t)) ∧
      ∀ p ∈ puncturedPlane, P p ∈ crossNhd ε := by
  obtain ⟨B, η, hη, hBs, hBl, hBd, hBi, hBa, hBo⟩ := exists_blowUp
  obtain ⟨F, hFs, hFl, hFd, hFi, hFa, hFo⟩ := exists_moves hη hε
  refine ⟨F ∘ B, hFs.comp_contDiffOn hBs, fun m n p => by simp [hBl, hFl], fun p hp => ?_,
    fun p hp q hq m n h => hBi p hp q hq m n (hFi (h.trans (hFl m n _).symm)),
    fun t => by simp [hBa, hFa], fun p hp => hFo _ (hBo p hp)⟩
  rw [fderiv_comp p (hFs.differentiable (by simp) _)
    ((hBs.contDiffAt (isOpen_puncturedPlane.mem_nhds hp)).differentiableAt (by simp))]
  exact (hFd _).comp (hBd p hp)

end FloerLinks.Greene.Fibre

end
