/-
Sheets with three lanes at the outer sphere and one at the inner.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Fields
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Profiles

/-!
# Sheets with three lanes at one end

A function on the slice that is `x³ - x` at the outer sphere and `x³ + x` at the inner one is
moved sideways next to the inner sphere, so that the one lane there is `x = -1`.  The fields are
given by their numbers of turns at the four lanes.

## Main definitions

* `Lasagna.TwistModel.IsTriple H`: the functions.
* `Lasagna.TwistModel.tripleFn H`: the sheet with the inner lane moved to `-1`.
* `Lasagna.TwistModel.tripleField Φ H p q r s`: the field of given turns at the lanes.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The derivative of the inequality of the shell along the radius. -/
theorem fderiv_windowFun_radial (q : Slice) :
    fderiv ℝ windowFun q (q.1, 0) = 2 * ‖q.1‖ ^ 2 * (13 / 4 - 2 * ‖q.1‖ ^ 2) := by
  have hn : HasFDerivAt (fun y : Slice => ‖y.1‖ ^ 2)
      ((2 • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hf : HasFDerivAt windowFun _ q := (hn.sub_const 1).mul (hn.const_sub (9 / 4))
  rw [hf.fderiv]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem norm_sq_eq_of_windowFun_eq_zero {q : Slice} (h : windowFun q = 0) :
    ‖q.1‖ ^ 2 = 1 ∨ ‖q.1‖ ^ 2 = 9 / 4 :=
  (mul_eq_zero.1 h).imp sub_eq_zero.1 fun h => (sub_eq_zero.1 h).symm

theorem fderiv_windowFun_radial_ne_zero {q : Slice} (h : windowFun q = 0) :
    fderiv ℝ windowFun q (q.1, 0) ≠ 0 := by
  rw [fderiv_windowFun_radial]
  rcases norm_sq_eq_of_windowFun_eq_zero h with e | e <;> rw [e] <;> norm_num

/-- Where a function is a function of `x` alone near a point, so is its differential. -/
theorem fderiv_of_eventuallyEq_snd {G : Slice → ℝ} {f : ℝ → ℝ} {f' : ℝ} {q : Slice}
    (h : G =ᶠ[𝓝 q] fun y => f y.2) (hf : HasDerivAt f f' q.2) (v : Slice) :
    fderiv ℝ G q v = f' * v.2 := by
  rw [h.fderiv_eq, (show HasFDerivAt (fun y : Slice => f y.2) _ q from
    hf.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ))).fderiv]
  simp

/-- The equation of a strand alone is a sheet. -/
theorem isSheet_snd : IsSheet (Prod.snd : Slice → ℝ) where
  contDiff := contDiff_snd
  regular q _ h := by simpa [fderiv_snd] using DFunLike.congr_fun h ((0 : ℂ), (1 : ℝ))
  bounded := ⟨0, fun q hq => le_of_eq (by rw [show q.2 = 0 from hq.1, abs_zero])⟩
  transverse q _ hw := ⟨(q.1, 0), by simp [fderiv_snd], fderiv_windowFun_radial_ne_zero hw⟩

/-- The amount by which the lanes are moved: `1` next to the inner sphere. -/
def shift (u : ℝ) : ℝ := rise (221 / 100) (1 / 50) u

theorem shift_eq_zero {u : ℝ} (h : u ≤ 221 / 100) : shift u = 0 := rise_eq_zero (by norm_num) h

theorem shift_eq_one {u : ℝ} (h : 223 / 100 ≤ u) : shift u = 1 :=
  rise_eq_one (by norm_num) (by linarith)

/-- A function with three lanes at the outer sphere and one at the inner one. -/
structure IsTriple (H : Slice → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ H
  /-- Three lanes at the outer sphere. -/
  low_eq : ∀ q : Slice, ‖q.1‖ ^ 2 ≤ 21 / 20 → H q = q.2 ^ 3 - q.2
  /-- One lane at the inner sphere. -/
  high_eq : ∀ q : Slice, 43 / 20 ≤ ‖q.1‖ ^ 2 → H q = q.2 ^ 3 + q.2
  /-- The zeros are regular. -/
  regular : ∀ q : Slice, 51 / 50 < ‖q.1‖ ^ 2 → H q = 0 → fderiv ℝ H q ≠ 0
  /-- The zeros are bounded. -/
  bounded : ∀ q : Slice, H q = 0 → |q.2| ≤ 3

/-- The sheet with the inner lane moved to `-1`. -/
def tripleFn (H : Slice → ℝ) (q : Slice) : ℝ := H (q.1, q.2 + shift (‖q.1‖ ^ 2))

theorem contDiff_shiftMap :
    ContDiff ℝ ∞ fun q : Slice => ((q.1, q.2 + shift (‖q.1‖ ^ 2)) : Slice) :=
  contDiff_fst.prodMk
    (contDiff_snd.add (contDiff_rise.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)))

theorem tripleFn_of_le {H : Slice → ℝ} {q : Slice} (h : ‖q.1‖ ^ 2 ≤ 221 / 100) :
    tripleFn H q = H q := by rw [tripleFn, shift_eq_zero h, add_zero]

variable {H : Slice → ℝ} (hH : IsTriple H)

include hH

theorem IsTriple.tripleFn_eventuallyEq_low {q : Slice} (h : ‖q.1‖ ^ 2 < 21 / 20) :
    tripleFn H =ᶠ[𝓝 q] fun y => y.2 ^ 3 - y.2 := by
  filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds h)] with y hy
  have hy' : ‖y.1‖ ^ 2 < 21 / 20 := hy
  rw [tripleFn_of_le (by linarith), hH.low_eq y hy'.le]

theorem IsTriple.tripleFn_eventuallyEq_high {q : Slice} (h : 223 / 100 < ‖q.1‖ ^ 2) :
    tripleFn H =ᶠ[𝓝 q] fun y => (y.2 + 1) ^ 3 + (y.2 + 1) := by
  filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds h)] with y hy
  have hy' : 223 / 100 < ‖y.1‖ ^ 2 := hy
  rw [tripleFn, shift_eq_one hy'.le, hH.high_eq ((y.1, y.2 + 1) : Slice) (show 43 / 20 ≤ ‖y.1‖ ^ 2 by linarith)]

/-- The lanes at the outer sphere. -/
theorem IsTriple.low_zero {q : Slice} (h : ‖q.1‖ ^ 2 < 21 / 20) :
    (tripleFn H q = 0 ↔ q.2 = -1 ∨ q.2 = 0 ∨ q.2 = 1) ∧
      ∀ v, fderiv ℝ (tripleFn H) q v = (3 * q.2 ^ 2 - 1) * v.2 := by
  refine ⟨?_, fun v => fderiv_of_eventuallyEq_snd (f := fun x => x ^ 3 - x)
    (hH.tripleFn_eventuallyEq_low h)
    (((hasDerivAt_pow 3 q.2).sub (hasDerivAt_id q.2)).congr_deriv (by norm_num)) v⟩
  rw [(hH.tripleFn_eventuallyEq_low h).self_of_nhds]
  constructor
  · intro e
    have e' : (q.2 + 1) * (q.2 * (q.2 - 1)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 e' with e1 | e1
    · exact Or.inl (by linarith)
    · exact Or.inr ((mul_eq_zero.1 e1).imp_right fun e2 => by linarith)
  · rintro (e | e | e) <;> simp only [e] <;> norm_num

/-- The lane at the inner sphere. -/
theorem IsTriple.high_zero {q : Slice} (h : 223 / 100 < ‖q.1‖ ^ 2) :
    (tripleFn H q = 0 ↔ q.2 = -1) ∧
      ∀ v, fderiv ℝ (tripleFn H) q v = (3 * (q.2 + 1) ^ 2 + 1) * v.2 := by
  refine ⟨?_, fun v => fderiv_of_eventuallyEq_snd (f := fun x => (x + 1) ^ 3 + (x + 1))
    (hH.tripleFn_eventuallyEq_high h)
    (((((hasDerivAt_id q.2).add_const 1).pow 3).add
      ((hasDerivAt_id q.2).add_const 1)).congr_deriv (by norm_num)) v⟩
  rw [(hH.tripleFn_eventuallyEq_high h).self_of_nhds]
  constructor
  · intro e
    have e' : (q.2 + 1) * ((q.2 + 1) ^ 2 + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 e' with e1 | e1
    · linarith
    · linarith [sq_nonneg (q.2 + 1)]
  · intro e
    simp only [e]
    norm_num

/-- It is a sheet. -/
theorem IsTriple.isSheet : IsSheet (tripleFn H) where
  contDiff := hH.contDiff.comp contDiff_shiftMap
  regular q hq h0 := by
    rcases lt_or_ge (‖q.1‖ ^ 2) (21 / 20) with h | h
    · obtain ⟨hz, hd⟩ := hH.low_zero h
      have h1 := hd (0, 1)
      rw [h0] at h1
      rcases hz.1 hq with e | e | e <;> rw [e] at h1 <;> simp at h1 <;> norm_num at h1
    · set S : Slice → Slice := fun y => (y.1, y.2 + shift (‖y.1‖ ^ 2)) with hS
      set c : Slice → ℝ := fun y => shift (‖y.1‖ ^ 2) with hc
      have hcd : DifferentiableAt ℝ c q :=
        ((contDiff_rise.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)).differentiable
          (by simp)) q
      have hSd : HasFDerivAt S ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ + fderiv ℝ c q)) q :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hcd.hasFDerivAt)
      have hHd := ((hH.contDiff.differentiable (by simp)) (S q)).hasFDerivAt
      rw [show tripleFn H = H ∘ S from rfl, (hHd.comp q hSd).fderiv] at h0
      have hc0 : ∀ b : ℝ, fderiv ℝ c q (0, b) = 0 := fun b => by
        have hl : HasFDerivAt c ((fderiv ℝ (fun w : ℂ => shift (‖w‖ ^ 2)) q.1).comp
            (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
          (((contDiff_rise.comp (contDiff_norm_sq ℝ)).differentiable (by simp))
            q.1).hasFDerivAt.comp q hasFDerivAt_fst
        rw [hl.fderiv]
        simp
      refine hH.regular (S q) (show 51 / 50 < ‖q.1‖ ^ 2 by linarith) hq
        (ContinuousLinearMap.ext fun v => ?_)
      have h1 := DFunLike.congr_fun h0 (v.1, v.2 - fderiv ℝ c q (v.1, 0))
      have e : fderiv ℝ c q (v.1, v.2 - fderiv ℝ c q (v.1, 0)) = fderiv ℝ c q (v.1, 0) := by
        conv_lhs => rw [show ((v.1, v.2 - fderiv ℝ c q (v.1, 0)) : Slice) =
          (v.1, 0) + (0, v.2 - fderiv ℝ c q (v.1, 0)) by simp, map_add, hc0, add_zero]
      simpa [e] using h1
  bounded := ⟨4, fun q hq => by
    have h1 := abs_le.1 (hH.bounded _ hq.1)
    obtain ⟨a, b⟩ := rise_mem_Icc (a := 221 / 100) (w := 1 / 50) (u := ‖q.1‖ ^ 2)
    exact abs_le.2 ⟨by simp only [shift] at h1; linarith, by simp only [shift] at h1; linarith⟩⟩
  transverse q _ hw := by
    refine ⟨(q.1, 0), ?_, fderiv_windowFun_radial_ne_zero hw⟩
    rcases norm_sq_eq_of_windowFun_eq_zero hw with e | e
    · rw [(hH.low_zero (by rw [e]; norm_num)).2, mul_zero]
    · rw [(hH.high_zero (by rw [e]; norm_num)).2, mul_zero]

omit hH

/-- The value at `x` of the quadratic with given values at `-1`, `0`, `1`. -/
def threePoint {E : Type*} [AddCommGroup E] [Module ℝ E] (a b c : E) (x : ℝ) : E :=
  (x * (x - 1) / 2) • a + (1 - x ^ 2) • b + (x * (x + 1) / 2) • c

theorem threePoint_values {E : Type*} [AddCommGroup E] [Module ℝ E] (a b c : E) :
    threePoint a b c (-1) = a ∧ threePoint a b c 0 = b ∧ threePoint a b c 1 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [threePoint]

theorem contDiff_threePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b c : E) :
    ContDiff ℝ ∞ (threePoint a b c) :=
  ((((contDiff_id.mul (contDiff_id.sub contDiff_const)).div_const 2).smul contDiff_const).add
    ((contDiff_const.sub (contDiff_id.pow 2)).smul contDiff_const)).add
      (((contDiff_id.mul (contDiff_id.add contDiff_const)).div_const 2).smul contDiff_const)

/-- The vector of the coordinates which is `I` in the disc. -/
def laneVec (Φ : ℂ → ℂ) (x : ℝ) : ℂ := invFun (fderiv ℝ Φ x) Complex.I

theorem fderiv_laneVec {Φ : ℂ → ℂ} (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) (x : ℝ) :
    fderiv ℝ Φ x (laneVec Φ x) = Complex.I :=
  invFun_eq ((LinearMap.equivOfDetNeZero _ (hΦ x)).surjective Complex.I)

/-- The field at the lanes, continued to all `x`. -/
def laneField (Φ : ℂ → ℂ) : ℝ → ℂ :=
  threePoint (laneVec Φ (-1)) (laneVec Φ 0) (laneVec Φ 1)

theorem laneField_apply (Φ : ℂ → ℂ) {x : ℝ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    laneField Φ x = laneVec Φ x := by
  obtain ⟨a, b, c⟩ := threePoint_values (laneVec Φ (-1)) (laneVec Φ 0) (laneVec Φ 1)
  rcases hx with rfl | rfl | rfl
  exacts [a, b, c]

/-- The angle of `v` at a lane crossed with the slope `g`. -/
def laneAngle (g : ℝ) (v : ℂ) : ℝ := Complex.arg ⟨v.im, g * v.re⟩

theorem exists_eq_smul_angleDir {g : ℝ} (hg : g ≠ 0) {v : ℂ} (hv : v ≠ 0) (j : ℤ) :
    ∃ c : ℝ, 0 < c ∧
      (⟨g * v.re, v.im⟩ : ℂ) = c • angleDir (laneAngle g v + 2 * Real.pi * j) := by
  have hz : (⟨v.im, g * v.re⟩ : ℂ) ≠ 0 := fun h => hv (Complex.ext
    ((mul_eq_zero.1 (congrArg Complex.im h)).resolve_left hg) (congrArg Complex.re h))
  refine ⟨_, norm_pos_iff.2 hz, ?_⟩
  rw [show 2 * Real.pi * (j : ℝ) = j * (2 * Real.pi) by ring, angleDir,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, laneAngle, Complex.sin_arg,
    Complex.cos_arg hz]
  apply Complex.ext <;> simp <;> field_simp

/-- The angles of given turns at the four lanes: `p` at the inner one, `q`, `r`, `s` at `-1`,
`0`, `1` outside. -/
def tripleAngle (Φ : ℂ → ℂ) (p q r s : ℤ) (y : Slice) : ℝ :=
  fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2) *
      threePoint (laneAngle 2 (laneVec Φ (-1)) + 2 * Real.pi * q)
        (laneAngle (-1) (laneVec Φ 0) + 2 * Real.pi * r)
        (laneAngle 2 (laneVec Φ 1) + 2 * Real.pi * s) y.2 +
    (1 - fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2)) *
      (laneAngle 1 (laneVec Φ (-1)) + 2 * Real.pi * p)

theorem contDiff_tripleAngle (Φ : ℂ → ℂ) (p q r s : ℤ) : ContDiff ℝ ∞ (tripleAngle Φ p q r s) :=
  ((contDiff_fall.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)).mul
      ((contDiff_threePoint _ _ _).comp contDiff_snd)).add
    ((contDiff_const.sub (contDiff_fall.comp ((contDiff_norm_sq ℝ).comp contDiff_fst))).mul
      contDiff_const)

/-- The field of given turns at the four lanes. -/
def tripleField (Φ : ℂ → ℂ) (H : Slice → ℝ) (p q r s : ℤ) : Slice → ℂ × ℂ :=
  sheetField (laneField Φ) (tripleFn H) (tripleAngle Φ p q r s)

theorem contDiff_laneField (Φ : ℂ → ℂ) : ContDiff ℝ ∞ (laneField Φ) := contDiff_threePoint _ _ _

include hH

theorem IsTriple.contDiff_tripleField (Φ : ℂ → ℂ) (p q r s : ℤ) :
    ContDiff ℝ ∞ (tripleField Φ H p q r s) :=
  contDiff_sheetField (contDiff_laneField Φ) hH.isSheet.contDiff
    (contDiff_tripleAngle Φ p q r s)

/-- The field has its angle. -/
theorem IsTriple.hasAngle_tripleField {Φ : ℂ → ℂ} (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0)
    (p q r s : ℤ) :
    HasAngle (tripleFn H) (tripleField Φ H p q r s) (tripleAngle Φ p q r s) := by
  have hv : ∀ x : ℝ, laneVec Φ x ≠ 0 := fun x e => by
    have h := fderiv_laneVec hΦ x
    rw [e, map_zero] at h
    exact Complex.I_ne_zero h.symm
  refine hasAngle_sheetField hH.isSheet (contDiff_tripleAngle Φ p q r s).continuous.continuousOn
    fun y hy hw => ?_
  obtain ⟨w, x⟩ := y
  have hcode : code (tripleFn H) (w, x) ((0 : ℂ), laneField Φ x) =
      ⟨fderiv ℝ (tripleFn H) (w, x) ((0 : ℂ), (laneField Φ x).re), (laneField Φ x).im⟩ :=
    code_apply _ _ _
  rw [hcode]
  obtain ⟨a, b, c⟩ := threePoint_values (laneAngle 2 (laneVec Φ (-1)) + 2 * Real.pi * q)
    (laneAngle (-1) (laneVec Φ 0) + 2 * Real.pi * r) (laneAngle 2 (laneVec Φ 1) + 2 * Real.pi * s)
  have hu : ‖w‖ ^ 2 < 101 / 100 ∨ 224 / 100 < ‖w‖ ^ 2 := by
    by_contra h
    exact hw (edgeWeight_eq_zero (le_of_not_gt fun h' => h (Or.inl h'))
      (le_of_not_gt fun h' => h (Or.inr h')))
  rcases hu with hu | hu
  · obtain ⟨hz, hd⟩ := hH.low_zero (q := (w, x)) (show ‖w‖ ^ 2 < 21 / 20 by linarith)
    rw [hd, tripleAngle, fall_eq_one (by norm_num) (show ‖w‖ ^ 2 ≤ 3 / 2 - 1 / 4 by linarith)]
    simp only [one_mul, sub_self, zero_mul, add_zero]
    rcases hz.1 hy.1 with e | e | e <;> obtain rfl : x = _ := e
    · rw [a, laneField_apply Φ (Or.inl rfl), show (3 * (-1 : ℝ) ^ 2 - 1) = 2 by norm_num]
      exact exists_eq_smul_angleDir two_ne_zero (hv _) q
    · rw [b, laneField_apply Φ (Or.inr (Or.inl rfl)),
        show (3 * (0 : ℝ) ^ 2 - 1) = -1 by norm_num]
      exact exists_eq_smul_angleDir (by norm_num) (hv _) r
    · rw [c, laneField_apply Φ (Or.inr (Or.inr rfl)), show (3 * (1 : ℝ) ^ 2 - 1) = 2 by norm_num]
      exact exists_eq_smul_angleDir two_ne_zero (hv _) s
  · obtain ⟨hz, hd⟩ := hH.high_zero (q := (w, x)) (show 223 / 100 < ‖w‖ ^ 2 by linarith)
    rw [hd, tripleAngle, fall_eq_zero (by norm_num) (show 3 / 2 ≤ ‖w‖ ^ 2 by linarith)]
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    obtain rfl : x = -1 := hz.1 hy.1
    rw [laneField_apply Φ (Or.inl rfl), show (3 * ((-1 : ℝ) + 1) ^ 2 + 1) = 1 by norm_num]
    exact exists_eq_smul_angleDir one_ne_zero (hv _) p

omit hH

/-- The stages are such functions. -/
theorem isTriple_stage {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) (1 / 20))
    (hnt : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, NoTangency ramp (stage l j s) u) (j : Fin 5) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsTriple (cubicSheet ramp tilt (stage l j s)) := by
  obtain ⟨hl0, hl1⟩ := hl
  have hst : ContDiff ℝ ∞ (stage l j s) := by
    exact (contDiff_stage l j).comp (contDiff_const.prodMk contDiff_id) (f := fun u => (s, u))
  have hzero : ∀ u, u ≤ 21 / 20 ∨ 43 / 20 ≤ u → stage l j s u = 0 := by
    intro u hu
    have h1 : tilt u = 0 := tilt_eq_zero (hu.imp (fun h => by linarith) fun h => by linarith)
    have h2 : dip u = 0 := dip_eq_zero (hu.imp (fun h => by linarith) fun h => by linarith)
    have h3 : ∀ c ≤ lastEnd, longDip c l u = 0 := fun c hc => by
      rcases hu with h | h
      · rw [longDip, rise_eq_zero (by norm_num) (by linarith), zero_mul]
      · rw [longDip, fall_eq_zero hl0 (by rw [lastEnd] at hc; linarith), mul_zero]
    have h4 : slowDip l u = 0 := by
      rcases hu with h | h
      · rw [slowDip, rise_eq_zero (by norm_num) (by linarith), zero_mul]
      · rw [slowDip, fall_eq_zero hl0 (by rw [lastEnd]; linarith), mul_zero]
    have h5 := h3 (3 / 2) (by norm_num [lastEnd])
    have h6 := h3 (3 / 2 + s * (13 / 20)) (by rw [lastEnd]; linarith [hs.2])
    have h7 := h3 lastEnd le_rfl
    fin_cases j <;> simp [stage, h1, h2, h4, h5, h6, h7]
  have hb : ∀ u, |tilt u| ≤ 11 / 10 ∧ |stage l j s u| ≤ 11 / 10 := fun u => by
    obtain ⟨t0, t1⟩ := tilt_mem_Icc u
    obtain ⟨d0, d1⟩ := dip_mem_Icc u
    have hL := fun c => longDip_mem_Icc c l u
    obtain ⟨w0, w1⟩ := slowDip_mem_Icc l u
    obtain ⟨hs0, hs1⟩ := hs
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ?_⟩
    have a1 := hL (3 / 2)
    have a2 := hL (3 / 2 + s * (13 / 20))
    have a3 := hL lastEnd
    fin_cases j <;> simp [stage] <;> constructor <;>
      nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, mul_le_mul_of_nonneg_left a1.2 hs0,
        mul_le_mul_of_nonneg_left a3.2 (sub_nonneg.2 hs1), mul_le_mul_of_nonneg_left w1 hs0,
        mul_le_mul_of_nonneg_left w1 (sub_nonneg.2 hs1),
        mul_le_mul_of_nonneg_left d1 (sub_nonneg.2 hs1)]
  refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun q hq h0 => ?_, fun q h0 => ?_⟩
  · exact (contDiff_cubicSheet (E := ℝ) (p := fun _ => ramp) (qp := fun _ => tilt)
      (qm := fun _ => stage l j s) (contDiff_ramp.comp contDiff_snd)
      (contDiff_tilt.comp contDiff_snd) (hst.comp contDiff_snd)).comp
        (contDiff_const.prodMk contDiff_id) (f := fun y => ((0 : ℝ), y))
  · rw [cubicSheet, ramp_eq_one (by linarith), tilt_eq_zero (Or.inl (by linarith)),
      hzero _ (Or.inl hq)]
    ring
  · rw [cubicSheet, ramp_eq_neg_one (by linarith), tilt_eq_zero (Or.inr (by linarith)),
      hzero _ (Or.inr hq)]
    ring
  · exact fderiv_cubicSheet_ne_zero contDiff_ramp contDiff_tilt hst (by linarith)
      (stage_le l j hs) h0 (noTangency_tilt _) (hnt j s hs _)
  · by_contra hx
    rw [not_le] at hx
    set u := ‖q.1‖ ^ 2 with hu
    set x := q.2
    have hr : |q.1.re / root u| ≤ 1 := by
      rw [abs_div, abs_of_pos (root_pos u), div_le_one (root_pos u), root]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      have hn : q.1.re ^ 2 ≤ u := by
        rw [hu, Complex.sq_norm, Complex.normSq_apply]
        nlinarith [mul_self_nonneg q.1.im]
      refine hn.trans ?_
      rcases le_total (1 / 2) u with h | h
      · rw [clamp_of_le h]
      · unfold clamp
        nlinarith [Real.smoothTransition.le_one (4 * u - 1)]
    obtain ⟨ha, hb'⟩ := hb u
    have hp : |ramp u| ≤ 1 := abs_le.2 ⟨by
      have := (rise_mem_Icc (a := 17 / 10) (w := 1 / 5) (u := u)).2
      unfold ramp
      linarith, ramp_le_one u⟩
    have e : x ^ 3 = ramp u * x - ((tilt u + stage l j s u) / 2 +
        (tilt u - stage l j s u) / 2 * (q.1.re / root u)) := by
      rw [cubicSheet, ← hu] at h0
      have hR := (root_pos u).ne'
      field_simp at h0 ⊢
      linear_combination h0
    have h1 := congrArg abs e
    rw [abs_pow] at h1
    have h2 : |x| ^ 3 ≤ |x| + 3 := by
      rw [h1]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hp
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_div, abs_div]
        have := mul_le_mul (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ha hb'))
          (abs_nonneg (2 : ℝ))) hr (abs_nonneg _) (by positivity)
        have := div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha hb'))
          (abs_nonneg (2 : ℝ))
        norm_num at *
        linarith
    have h3 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
    rw [h3] at h2
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (9 : ℝ) ≤ |x| ^ 2) (abs_nonneg x)]

end Lasagna.TwistModel

end
