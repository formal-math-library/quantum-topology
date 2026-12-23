/-
Signs between square roots and their quaternions, for the flat connection of the empty web.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame

/-!
# Signs between square roots

Square roots of complex numbers on one ray differ by a sign.  A pair of such signs has the
quaternion `i ^ a * j ^ b` and the rotation under it, and the rotations multiply like the pairs.
Two branches of the square root are used, one off the positive and one off the negative reals.

## Main definitions

* `GaugeAnalysis.EmptyWebFlat.opposite`: the sign between two square roots.
* `GaugeAnalysis.EmptyWebFlat.kleinLift`, `GaugeAnalysis.EmptyWebFlat.kleinTurn`: the quaternion and the
  rotation of a pair of signs.
* `GaugeAnalysis.EmptyWebFlat.mainRoot`, `GaugeAnalysis.EmptyWebFlat.upperRoot`: the branches.
-/

open scoped Quaternion Topology ComplexConjugate
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

/-! ### Roots on one ray -/

/-- Two non-zero numbers whose squares are on one ray. -/
def SameRay (a b : ℂ) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ a ^ 2 = (l : ℂ) * b ^ 2

/-- The first number is a negative multiple of the second, if their squares are on one ray. -/
def opposite (a b : ℂ) : Bool := decide ((a * conj b).re < 0)

theorem SameRay.exists_real {a b : ℂ} (h : SameRay a b) : ∃ s : ℝ, s ≠ 0 ∧ a = (s : ℂ) * b := by
  obtain ⟨-, -, l, hl, e⟩ := h
  have hs : ((Real.sqrt l : ℝ) : ℂ) ^ 2 = (l : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hl.le]
  rw [← hs, ← mul_pow] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
  · exact ⟨Real.sqrt l, (Real.sqrt_pos.2 hl).ne', e⟩
  · exact ⟨-Real.sqrt l, neg_ne_zero.2 (Real.sqrt_pos.2 hl).ne', by simpa using e⟩

theorem SameRay.symm {a b : ℂ} (h : SameRay a b) : SameRay b a := by
  obtain ⟨ha, hb, l, hl, e⟩ := h
  exact ⟨hb, ha, l⁻¹, inv_pos.2 hl, by
    rw [e, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hl.ne', Complex.ofReal_one, one_mul]⟩

theorem SameRay.trans {a b c : ℂ} (h : SameRay a b) (h' : SameRay b c) : SameRay a c := by
  obtain ⟨ha, -, l, hl, e⟩ := h
  obtain ⟨-, hc, l', hl', e'⟩ := h'
  exact ⟨ha, hc, l * l', mul_pos hl hl', by rw [e, e', Complex.ofReal_mul, mul_assoc]⟩

theorem opposite_smul {b : ℂ} (hb : b ≠ 0) (s : ℝ) : opposite ((s : ℂ) * b) b = decide (s < 0) := by
  have e : (((s : ℂ) * b) * conj b).re = s * Complex.normSq b := by
    rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold opposite
  rw [e]
  exact decide_eq_decide.2 (by
    constructor
    · exact fun h => by nlinarith [Complex.normSq_pos.2 hb]
    · exact fun h => mul_neg_of_neg_of_pos h (Complex.normSq_pos.2 hb))

theorem opposite_self (a : ℂ) : opposite a a = false := by
  rw [opposite, Complex.mul_conj, Complex.ofReal_re]
  exact decide_eq_false (not_lt.2 (Complex.normSq_nonneg a))

theorem opposite_neg_self {a : ℂ} (ha : a ≠ 0) : opposite (-a) a = true := by
  rw [show -a = ((-1 : ℝ) : ℂ) * a by simp, opposite_smul ha]
  exact decide_eq_true (by norm_num)

theorem opposite_comm (a b : ℂ) : opposite a b = opposite b a := by
  have e : (a * conj b).re = (b * conj a).re := by
    simp [Complex.mul_re]
    ring
  rw [opposite, opposite, e]

/-- The signs multiply. -/
theorem opposite_trans {a b c : ℂ} (h : SameRay a b) (h' : SameRay b c) :
    opposite a c = Bool.xor (opposite a b) (opposite b c) := by
  obtain ⟨s, hs, rfl⟩ := h.exists_real
  obtain ⟨t, ht, rfl⟩ := h'.exists_real
  have hc : c ≠ 0 := h'.2.1
  rw [opposite_smul (mul_ne_zero (Complex.ofReal_ne_zero.2 ht) hc), opposite_smul hc, ← mul_assoc,
    ← Complex.ofReal_mul, opposite_smul hc]
  rcases lt_or_gt_of_ne hs with hs | hs <;> rcases lt_or_gt_of_ne ht with ht | ht <;>
    simp [hs, ht, hs.not_gt, ht.not_gt, mul_neg_iff]

/-- Near a pair of roots on one ray the sign stays. -/
theorem eventually_opposite_eq {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : SameRay (f x) (g x)) :
    ∀ᶠ r in 𝓝 x, opposite (f r) (g r) = opposite (f x) (g x) := by
  have hne : (f x * conj (g x)).re ≠ 0 := by
    obtain ⟨s, hs, e⟩ := h.exists_real
    rw [e, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_ne_zero hs (Complex.normSq_pos.2 h.2.1).ne'
  have hc : ContinuousAt (fun r => (f r * conj (g r)).re) x :=
    Complex.continuous_re.continuousAt.comp
      (hf.mul (Complex.continuous_conj.continuousAt.comp hg))
  rcases lt_or_gt_of_ne hne with h0 | h0
  · filter_upwards [hc.eventually (eventually_lt_nhds h0)] with r hr
    exact (decide_eq_true hr).trans (decide_eq_true h0).symm
  · filter_upwards [hc.eventually (eventually_gt_nhds h0)] with r hr
    exact (decide_eq_false (not_lt.2 hr.le)).trans (decide_eq_false (not_lt.2 h0.le)).symm

/-! ### Quaternions and rotations -/

/-- The quaternion of a pair of signs. -/
def kleinLift (a b : Bool) : ℍ[ℝ] :=
  (if a then imQuaternion (EuclideanSpace.single 0 1) else 1) *
    (if b then imQuaternion (EuclideanSpace.single 1 1) else 1)

/-- The four coefficients of that quaternion. -/
theorem kleinLift_apply (a b : Bool) :
    (kleinLift a b).re = (if a || b then 0 else 1) ∧
      (kleinLift a b).imI = (if a && !b then 1 else 0) ∧
      (kleinLift a b).imJ = (if b && !a then 1 else 0) ∧
      (kleinLift a b).imK = (if a && b then 1 else 0) := by
  cases a <;> cases b <;>
    simp [kleinLift, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The rotation of a pair of signs. -/
def kleinTurn (a b : Bool) : End3 := conjTurn (kleinLift a b)

theorem norm_kleinLift (a b : Bool) : ‖kleinLift a b‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  cases a <;> cases b <;> simp [kleinLift_apply]

theorem liftsRotation_kleinLift (a b : Bool) : LiftsRotation (kleinLift a b) (kleinTurn a b) :=
  liftsRotation_conjTurn (norm_kleinLift a b)

theorem liftsRotation_neg {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) : LiftsRotation (-q) T :=
  ⟨by rw [norm_neg, h.1], fun v => by
    rw [star_neg, neg_mul, neg_mul, mul_neg, neg_neg]
    exact h.2 v⟩

/-- The rotations multiply like the pairs of signs. -/
theorem kleinTurn_mul (a b c d : Bool) :
    kleinTurn a b * kleinTurn c d = kleinTurn (Bool.xor a c) (Bool.xor b d) := by
  have h := lifts_mul (liftsRotation_kleinLift a b) (liftsRotation_kleinLift c d)
  have h' := liftsRotation_kleinLift (Bool.xor a c) (Bool.xor b d)
  have key : kleinLift a b * kleinLift c d = kleinLift (Bool.xor a c) (Bool.xor b d) ∨
      kleinLift a b * kleinLift c d = -kleinLift (Bool.xor a c) (Bool.xor b d) := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | (left; ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, kleinLift_apply]; done)
      | (right; ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, kleinLift_apply])
  rcases key with e | e <;> rw [e] at h
  · exact eq_of_lifts h h'
  · exact eq_of_lifts h (liftsRotation_neg h')

theorem kleinTurn_false : kleinTurn false false = 1 :=
  eq_of_lifts (liftsRotation_kleinLift false false)
    (by simpa [kleinLift] using liftsRotation_one)

theorem star_kleinTurn (a b : Bool) : star (kleinTurn a b) = kleinTurn a b := by
  have h := (lifts_star (liftsRotation_kleinLift a b)).2
  calc star (kleinTurn a b) = kleinTurn a b * kleinTurn a b * star (kleinTurn a b) := by
        rw [kleinTurn_mul, Bool.xor_self, Bool.xor_self, kleinTurn_false, one_mul]
    _ = kleinTurn a b := by rw [mul_assoc, h, mul_one]

theorem isRotation_kleinTurn (a b : Bool) : IsRotation (kleinTurn a b) := by
  refine ⟨star_mul_self_of_lifts (liftsRotation_kleinLift a b), ?_⟩
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases a <;> cases b <;>
    simp [LinearMap.toMatrix_apply, kleinTurn, conjTurn_apply, vecPart, kleinLift_apply, im_re,
      im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]

/-- A non-trivial pair of signs gives a rotation other than the identity. -/
theorem kleinTurn_ne_one {a b : Bool} (h : a = true ∨ b = true) : kleinTurn a b ≠ 1 := by
  intro e
  have h' : kleinTurn a b (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by rw [e]; rfl
  have h'' : kleinTurn a b (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by rw [e]; rfl
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h''
  cases a <;> cases b <;>
    simp [kleinTurn, conjTurn_apply, vecPart, kleinLift_apply, im_re, im_imI, im_imJ, im_imK,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at e0 e2 h
  all_goals linarith

/-! ### Two branches -/

/-- The principal square root. -/
def mainRoot (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

/-- The square root with positive imaginary part off the non-negative reals. -/
def upperRoot (z : ℂ) : ℂ := Complex.I * mainRoot (-z)

theorem mainRoot_sq (z : ℂ) : mainRoot z ^ 2 = z := by
  have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rwa [Nat.cast_ofNat] at h

theorem upperRoot_sq (z : ℂ) : upperRoot z ^ 2 = z := by
  rw [upperRoot, mul_pow, mainRoot_sq, Complex.I_sq, neg_one_mul, neg_neg]

theorem re_mainRoot_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (mainRoot z).re := by
  obtain ⟨ha, hz0⟩ := Complex.mem_slitPlane_iff_arg.1 hz
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi z) ha
  rw [mainRoot, Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  simp only [Complex.mul_im, Complex.log_im]
  norm_num
  constructor <;> linarith

theorem im_upperRoot_pos {z : ℂ} (hz : -z ∈ Complex.slitPlane) : 0 < (upperRoot z).im := by
  simpa [upperRoot] using re_mainRoot_pos hz

theorem continuousAt_mainRoot {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContinuousAt mainRoot z :=
  continuousAt_cpow_const hz

theorem continuousAt_upperRoot {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    ContinuousAt upperRoot z :=
  continuousAt_const.mul ((continuousAt_mainRoot hz).comp continuous_neg.continuousAt)

/-- Off the reals the two branches are opposite exactly below. -/
theorem opposite_mainRoot_upperRoot {z : ℂ} (hz : z.im ≠ 0) :
    opposite (mainRoot z) (upperRoot z) = decide (z.im < 0) := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hm := re_mainRoot_pos (z := z) (Or.inr hz)
  have hu := im_upperRoot_pos (z := z) (Or.inr (by simpa using hz))
  have hu0 : upperRoot z ≠ 0 := fun h => hu.ne' (by simp [h])
  have hm0 : mainRoot z ≠ 0 := fun h => hm.ne' (by simp [h])
  have hray : SameRay (mainRoot z) (upperRoot z) :=
    ⟨hm0, hu0, 1, one_pos, by rw [mainRoot_sq, upperRoot_sq, Complex.ofReal_one, one_mul]⟩
  obtain ⟨s, hs, e⟩ := hray.exists_real
  rw [e, opposite_smul hu0]
  refine decide_eq_decide.2 ?_
  have hzi : z.im = 2 * (mainRoot z).re * (mainRoot z).im := by
    conv_lhs => rw [← mainRoot_sq z]
    simp [pow_two]
    ring
  have hmi : (mainRoot z).im = s * (upperRoot z).im := by rw [e]; simp
  rw [hzi, hmi]
  constructor
  · exact fun h => mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos h hu)
  · intro h
    by_contra hn
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * (mainRoot z).re)
      (not_lt.1 hn)) hu.le]

end GaugeAnalysis.EmptyWebFlat

end
