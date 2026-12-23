/-
Flat connections on the product of a circle and a surface of genus two with given signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignChange
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CircleMap
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.FramePair
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Transfer

/-!
# Connections with given signs

On the product of a circle and a surface of genus two all eight triples of signs occur for the
parallel frames of flat connections.

## Main definitions

* `FurtherProofs.PropertyP.torusAxis T V x`: the axis of the rotations on the lower sheet.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_isNeckFrame_sign`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Turn

/-- The angle in halves of a turn which belongs to a sign. -/
def signAngle (s : ℤˣ) : ℝ := if s = 1 then 0 else 1

theorem turnTowards_add_signAngle (n : ℍ[ℝ]) (θ : ℝ) (s : ℤˣ) :
    turnTowards n (π * (θ + signAngle s)) = (s : ℤ) • turnTowards n (π * θ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [signAngle]
  · have h : (-1 : ℤˣ) ≠ 1 := by decide
    rw [signAngle, if_neg h, mul_add, mul_one, turnTowards, turnTowards, cos_add_pi, sin_add_pi]
    simp [neg_smul]

theorem turnTowards_zero (n : ℍ[ℝ]) : turnTowards n 0 = 1 := by simp [turnTowards]

/-- Conjugation turns the axis. -/
theorem mul_turnTowards_mul {p : ℍ[ℝ]} (hp : p ≠ 0) (n : ℍ[ℝ]) (θ : ℝ) :
    p * turnTowards n θ * p⁻¹ = turnTowards (p * n * p⁻¹) θ := by
  simp only [turnTowards, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    mul_inv_cancel₀ hp]

end Turn

section Axis

variable {T V : ℍ[ℝ]} {x : ℝ × ℂ}

/-- The axis before normalisation. -/
def torusVector (T V : ℍ[ℝ]) (x : ℝ × ℂ) : ℍ[ℝ] :=
  cos (π * x.2.im) • T + cos (π * x.1) • V + (sin (π * x.1) * sin (π * x.2.im)) • (T * V)

/-- The axis of the rotations on the lower sheet. -/
def torusAxis (T V : ℍ[ℝ]) (x : ℝ × ℂ) : ℍ[ℝ] := ‖torusVector T V x‖⁻¹ • torusVector T V x

theorem torusVector_add_one : torusVector T V (x + (0, 1)) = torusVector T V x := by
  simp [torusVector]

theorem contDiff_torusVector : ContDiff ℝ ∞ (torusVector T V) := by
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ => π * x.1 := contDiff_const.mul contDiff_fst
  have him : ContDiff ℝ ∞ fun x : ℝ × ℂ => π * x.2.im :=
    contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)
  exact ((him.cos.smul contDiff_const).add (hre.cos.smul contDiff_const)).add
    ((hre.sin.mul him.sin).smul contDiff_const)

variable (hT : ‖T‖ = 1) (hV : ‖V‖ = 1) (h : T * V = -(V * T))
include hT hV h

omit hV in
theorem torusVector_add_time : torusVector T V (x + (1, 0)) = T * torusVector T V x * T⁻¹ := by
  have hT0 : T ≠ 0 := norm_ne_zero_iff.1 (by simp [hT])
  have h1 : T * V * T⁻¹ = -V := by rw [h, neg_mul, mul_assoc, mul_inv_cancel₀ hT0, mul_one]
  have h2 : T * (T * V) * T⁻¹ = -(T * V) := by rw [mul_assoc, h1, mul_neg]
  simp only [torusVector, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2,
    mul_inv_cancel_right₀ hT0]
  simp [mul_add, cos_add_pi, sin_add_pi]

omit hT in
theorem torusVector_add_I : torusVector T V (x + (0, Complex.I)) =
    V * torusVector T V x * V⁻¹ := by
  have hV0 : V ≠ 0 := norm_ne_zero_iff.1 (by simp [hV])
  have h1 : V * T * V⁻¹ = -T := by
    rw [← neg_eq_iff_eq_neg.2 h, neg_mul, mul_inv_cancel_right₀ hV0]
  have h2 : V * (T * V) * V⁻¹ = -(T * V) := by
    rw [← mul_assoc, mul_inv_cancel_right₀ hV0, h, neg_neg]
  simp only [torusVector, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2,
    mul_inv_cancel_right₀ hV0]
  simp [mul_add, cos_add_pi, sin_add_pi]

theorem torusVector_mul_self : torusVector T V x * torusVector T V x =
    -(1 + (cos (π * x.1) * cos (π * x.2.im)) ^ 2) • (1 : ℍ[ℝ]) := by
  have hT0 : T ≠ 0 := norm_ne_zero_iff.1 (by simp [hT])
  have hV0 : V ≠ 0 := norm_ne_zero_iff.1 (by simp [hV])
  have hTT := mul_self_eq_neg_one_of_anticommute hT hV0 h
  have hVT : V * T = -(T * V) := by rw [h, neg_neg]
  have hVV := mul_self_eq_neg_one_of_anticommute hV hT0 hVT
  have h1 : T * (T * V) = -V := by rw [← mul_assoc, hTT, neg_one_mul]
  have h2 : V * (T * V) = T := by
    rw [← mul_assoc, hVT, neg_mul, mul_assoc, hVV, mul_neg_one, neg_neg]
  have h3 : T * V * T = V := by rw [mul_assoc, hVT, mul_neg, h1, neg_neg]
  have h4 : T * V * V = -T := by rw [mul_assoc, hVV, mul_neg_one]
  have h5 : T * V * (T * V) = -1 := by rw [mul_assoc, h2, hTT]
  have hs := sin_sq_add_cos_sq (π * x.1)
  have hs' := sin_sq_add_cos_sq (π * x.2.im)
  simp only [torusVector, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3, h4, h5, hTT,
    hVV, hVT]
  match_scalars
  · linear_combination -sin (π * x.2.im) ^ 2 * hs - (1 - cos (π * x.1) ^ 2) * hs'
  all_goals ring

theorem norm_torusVector_sq : ‖torusVector T V x‖ ^ 2 =
    1 + (cos (π * x.1) * cos (π * x.2.im)) ^ 2 := by
  rw [sq, ← norm_mul, torusVector_mul_self hT hV h, norm_smul, norm_one, mul_one, norm_neg,
    Real.norm_of_nonneg (by positivity)]

theorem torusVector_ne_zero : torusVector T V x ≠ 0 := fun h0 => by
  have h1 := norm_torusVector_sq (x := x) hT hV h
  rw [h0, norm_zero] at h1
  nlinarith [sq_nonneg (cos (π * x.1) * cos (π * x.2.im))]

theorem torusAxis_mul_self : torusAxis T V x * torusAxis T V x = -1 := by
  have h1 := norm_torusVector_sq (x := x) hT hV h
  have h2 := norm_ne_zero_iff.2 (torusVector_ne_zero (x := x) hT hV h)
  rw [torusAxis, smul_mul_smul_comm, torusVector_mul_self hT hV h, ← h1, neg_smul, smul_neg,
    smul_smul]
  field_simp
  simp

theorem contDiff_inv_norm_torusVector : ContDiff ℝ ∞ fun x => ‖torusVector T V x‖⁻¹ :=
  (contDiff_torusVector.norm ℝ fun _ => torusVector_ne_zero hT hV h).inv fun _ =>
    norm_ne_zero_iff.2 (torusVector_ne_zero hT hV h)

theorem contDiff_torusAxis : ContDiff ℝ ∞ (torusAxis T V) :=
  (contDiff_inv_norm_torusVector hT hV h).smul contDiff_torusVector

theorem norm_torusAxis : ‖torusAxis T V x‖ = 1 :=
  norm_smul_inv_norm (torusVector_ne_zero hT hV h)

end Axis

/-- A square root of `-1` with norm one is imaginary. -/
theorem re_eq_zero_of_norm_of_mul_self {n : ℍ[ℝ]} (h1 : ‖n‖ = 1) (h : n * n = -1) : n.re = 0 := by
  rw [← Quaternion.sq_eq_neg_normSq, sq, h, Quaternion.normSq_eq_norm_mul_self, h1]
  simp

section Function

/-- The holonomies which are those of the quaternions `q` up to the signs `s`. -/
def signHolonomy (q : Fin 3 → ℍ[ℝ]) (s : Fin 3 → ℤˣ) (i : Fin 3) : ℍ[ℝ] := (s i : ℤ) • (q i)⁻¹

theorem IsSheetFunction.mul {q : Fin 3 → ℍ[ℝ]} {s s' : Fin 3 → ℤˣ} {g k : ℝ × ℂ → ℍ[ℝ]}
    (hq : ∀ i, q i ≠ 0) (hg : IsSheetFunction q (signHolonomy q s) g)
    (hk : IsSheetFunction q (signHolonomy q s') k) :
    IsSheetFunction q (signHolonomy q (s * s')) fun x => g x * k x := by
  have key : ∀ i a b, q i * a * signHolonomy q s i * (q i * b * signHolonomy q s' i) =
      q i * (a * b) * signHolonomy q (s * s') i := fun i a b => by
    simp only [signHolonomy, mul_smul_comm, smul_mul_assoc, smul_smul]
    simp [mul_assoc, hq i, mul_comm (s' i : ℤ)]
  exact ⟨hg.contDiffOn.mul hk.contDiffOn,
    fun x hx => by rw [norm_mul, hg.norm_eq_one x hx, hk.norm_eq_one x hx, one_mul],
    fun x hx => by rw [hg.add_time x hx, hk.add_time x hx, key],
    fun x hx => by rw [hg.add_one x hx, hk.add_one x hx, key],
    fun x hx => by rw [hg.add_I x hx, hk.add_I x hx, key]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [CommGroup G] [MulAction G N] {d d' : Fin 3 → G}
  {ι : Type*} {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}

theorem conjAction_one (ht : IsTwist e q) (g : G) : conjAction ht g 1 = 1 := by
  rw [conjAction_apply, mul_one, mul_inv_cancel₀ (ht.ne_zero g)]

/-- The transfer of a function with signs to the other sheet. -/
theorem IsSheetFunction.ringTransfer (ht : IsTwist e q) {s : Fin 3 → ℤˣ} {g : ℝ × ℂ → ℍ[ℝ]}
    (hg : IsSheetFunction (q ∘ d) (signHolonomy (q ∘ d) s) g) (hs : s 0 = 1) (hd : d 0 = d' 0)
    (hg1 : ∀ x : ℝ × ℂ, max |x.2.re| |x.2.im| ≤ 3 / 8 → g x = 1) :
    IsSheetFunction (q ∘ d') (signHolonomy (q ∘ d') 1) (ringTransfer (conjAction ht) d' 1 g) := by
  have h1 := conjAction_one ht
  have h2 := isSheetSection_ringTransfer (F := g) (ρ := conjAction ht) h1 hd fun x hx => by
    rw [hg.add_time x hx, signHolonomy, hs]
    simp [conjAction_apply]
  have key : ∀ i v, conjAction ht (d' i) v = (q ∘ d') i * v * signHolonomy (q ∘ d') 1 i :=
    fun i v => by simp [conjAction_apply, signHolonomy]
  exact ⟨contDiffOn_ringTransfer h1 hg.contDiffOn hg1,
    fun x _ => ringTransfer_mem (P := {v | ‖v‖ = 1}) norm_one (fun g v hv => by
      rw [mem_ofPred_eq, conjAction_apply, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, hv]
      simp) hg.norm_eq_one x,
    fun x hx => by rw [h2.add_time x hx, key], fun x hx => by rw [h2.add_one x hx, key],
    fun x hx => by rw [h2.add_I x hx, key]⟩

end Function

section Model

variable {T V : ℍ[ℝ]} {s : Fin 3 → ℤˣ} {q : Fin 3 → ℍ[ℝ]}

/-- The turns on the upper sheet, about a fixed axis. -/
def upperTurn (T : ℍ[ℝ]) (s : Fin 3 → ℤˣ) (x : ℝ × ℂ) : ℍ[ℝ] :=
  turnTowards T (π * (signAngle (s 0) * turns x.2.re + signAngle (s 1) * turns x.2.im))

/-- The turns on the lower sheet. -/
def lowerTurn (T V : ℍ[ℝ]) (s : Fin 3 → ℤˣ) (x : ℝ × ℂ) : ℍ[ℝ] :=
  turnTowards (torusAxis T V x) (π * (signAngle (s 2) * turns x.2.re))

theorem turns_add_one (y : ℝ) : turns (y + 1) = turns y + 1 := by
  simpa using turns_add_int y 1

theorem upperTurn_eq_one {x : ℝ × ℂ} (hx : max |x.2.re| |x.2.im| ≤ 3 / 8) :
    upperTurn T s x = 1 := by
  rw [upperTurn, turns_eq_zero ((le_max_left _ _).trans hx),
    turns_eq_zero ((le_max_right _ _).trans hx)]
  simp [turnTowards]

theorem lowerTurn_eq_one {x : ℝ × ℂ} (hx : max |x.2.re| |x.2.im| ≤ 3 / 8) :
    lowerTurn T V s x = 1 := by
  rw [lowerTurn, turns_eq_zero ((le_max_left _ _).trans hx)]
  simp [turnTowards]

theorem contDiff_turnTowards {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : F → ℍ[ℝ]}
    {θ : F → ℝ} (hn : ContDiff ℝ ∞ n) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun x => turnTowards (n x) (θ x) :=
  (hθ.cos.smul contDiff_const).add (hθ.sin.smul hn)

theorem mul_mul_of_eq_one_or {p a : ℍ[ℝ]} (hp : p = 1 ∨ p = -1) (s : ℤˣ) :
    p * a * ((s : ℤ) • p⁻¹) = (s : ℤ) • a := by
  rw [mul_smul_comm]
  rcases hp with rfl | rfl <;> simp

theorem isSheetFunction_upperTurn (h0 : q 0 * q 0 = -1) (hn : ‖q 0‖ = 1)
    (h1 : q 1 = 1 ∨ q 1 = -1) (h2 : q 2 = 1 ∨ q 2 = -1) :
    IsSheetFunction q (signHolonomy q ![1, s 0, s 1]) (upperTurn (q 0) s) := by
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ => turns x.2.re :=
    contDiff_turns.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun x : ℝ × ℂ => turns x.2.im :=
    contDiff_turns.comp (Complex.imCLM.contDiff.comp contDiff_snd)
  have hq0 : q 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [hn])
  refine ⟨(contDiff_turnTowards contDiff_const (contDiff_const.mul
    ((contDiff_const.mul hre).add (contDiff_const.mul him)))).contDiffOn,
    fun x _ => norm_turnTowards (re_eq_zero_of_norm_of_mul_self hn h0) hn _, fun x _ => ?_,
    fun x _ => ?_, fun x _ => ?_⟩
  · have h3 := mul_turnTowards_mul hq0 (q 0)
      (π * (signAngle (s 0) * turns x.2.re + signAngle (s 1) * turns x.2.im))
    rw [mul_inv_cancel_right₀ hq0] at h3
    simpa [signHolonomy, upperTurn] using h3.symm
  · refine Eq.trans ?_ (mul_mul_of_eq_one_or h1 (s 0)).symm
    rw [upperTurn, upperTurn, ← turnTowards_add_signAngle]
    congr 2
    simp [turns_add_one]
    ring
  · refine Eq.trans ?_ (mul_mul_of_eq_one_or h2 (s 1)).symm
    rw [upperTurn, upperTurn, ← turnTowards_add_signAngle]
    congr 2
    simp [turns_add_one]
    ring

theorem isSheetFunction_lowerTurn (h0 : ‖q 0‖ = 1) (h2 : ‖q 2‖ = 1)
    (h : q 0 * q 2 = -(q 2 * q 0)) (h1 : q 1 = 1 ∨ q 1 = -1) :
    IsSheetFunction q (signHolonomy q ![1, s 2, 1]) (lowerTurn (q 0) (q 2) s) := by
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ => turns x.2.re :=
    contDiff_turns.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  have hq0 : q 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [h0])
  have hq2 : q 2 ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
  have hn : ∀ p : ℍ[ℝ], ‖p‖ = 1 → ∀ v : ℍ[ℝ], ‖p * v * p⁻¹‖ = ‖v‖ := fun p hp v => by simp [hp]
  refine ⟨(contDiff_turnTowards (contDiff_torusAxis h0 h2 h) (contDiff_const.mul
    (contDiff_const.mul hre))).contDiffOn, fun x _ => norm_turnTowards
      (re_eq_zero_of_norm_of_mul_self (norm_torusAxis h0 h2 h) (torusAxis_mul_self h0 h2 h))
      (norm_torusAxis h0 h2 h) _, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · have h3 : torusAxis (q 0) (q 2) (x + (1, 0)) = q 0 * torusAxis (q 0) (q 2) x * (q 0)⁻¹ := by
      rw [torusAxis, torusAxis, torusVector_add_time h0 h, hn _ h0, mul_smul_comm, smul_mul_assoc]
    simp [signHolonomy, lowerTurn, h3, mul_turnTowards_mul hq0]
  · refine Eq.trans ?_ (mul_mul_of_eq_one_or h1 (s 2)).symm
    rw [lowerTurn, lowerTurn, ← turnTowards_add_signAngle, torusAxis, torusVector_add_one]
    congr 2
    simp [turns_add_one]
    ring
  · have h3 : torusAxis (q 0) (q 2) (x + (0, Complex.I)) =
        q 2 * torusAxis (q 0) (q 2) x * (q 2)⁻¹ := by
      rw [torusAxis, torusAxis, torusVector_add_I h2 h, hn _ h2, mul_smul_comm, smul_mul_assoc]
    simp [signHolonomy, lowerTurn, h3, mul_turnTowards_mul hq2]

end Model

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [CommGroup G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- **All signs occur.** -/
theorem IsGenusTwoNeck.exists_isNeckFrame_sign (hN : IsGenusTwoNeck I d d' up low)
    (ht : IsTwist e q) (hq : IsNeckTwist q d d') (s : Fin 3 → ℤˣ) :
    ∃ A, IsConnection I q A ∧ IsNeckFrame he q d d' up low A s
      (fun x => upperTurn (q (d 0)) s x *
        ringTransfer (conjAction ht) d 1 (lowerTurn (q (d' 0)) (q (d' 2)) s) x)
      (fun x => ringTransfer (conjAction ht) d' 1 (upperTurn (q (d 0)) s) x *
        lowerTurn (q (d' 0)) (q (d' 2)) s x) := by
  have hd := hN.time_eq fun g x => ht.eq_one_of_smul_eq g x
  have h0 : q (d 0) * q (d 0) = -1 := by
    rw [hd]
    exact mul_self_eq_neg_one_of_anticommute (ht.norm_eq_one _) (ht.ne_zero _) hq.anticommute
  have hup :=
    isSheetFunction_upperTurn (q := q ∘ d) (s := s) h0 (ht.norm_eq_one _) hq.up_one hq.up_I
  have hlow := isSheetFunction_lowerTurn (q := q ∘ d') (s := s) (ht.norm_eq_one _)
    (ht.norm_eq_one _) hq.anticommute hq.low_one
  have h1 := IsSheetFunction.mul (q := q ∘ d) (fun i => ht.ne_zero _) hup
    (hlow.ringTransfer ht rfl hd.symm fun x hx => lowerTurn_eq_one hx)
  have h2 := IsSheetFunction.mul (q := q ∘ d') (fun i => ht.ne_zero _)
    (hup.ringTransfer ht rfl hd fun x hx => upperTurn_eq_one hx) hlow
  have h3 : signHolonomy (q ∘ d) (![1, s 0, s 1] * 1) =
      ![(q (d 0))⁻¹, (s 0 : ℤ) • (q (d 1))⁻¹, (s 1 : ℤ) • (q (d 2))⁻¹] := funext fun i => by
    fin_cases i <;> simp [signHolonomy]
  have h4 : signHolonomy (q ∘ d') (1 * ![1, s 2, 1]) =
      ![(q (d' 0))⁻¹, (s 2 : ℤ) • (q (d' 1))⁻¹, (q (d' 2))⁻¹] := funext fun i => by
    fin_cases i <;> simp [signHolonomy]
  rw [h3] at h1
  rw [h4] at h2
  refine hN.exists_isNeckFrame ht h1 h2 fun t z hz => ?_
  rw [ringTransfer_eq hz, ringTransfer_eq (ringInversion_mem hz), ringInversion_ringInversion hz]

end FurtherProofs.PropertyP
