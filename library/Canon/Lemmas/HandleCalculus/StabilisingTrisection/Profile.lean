/-
The profiles that open the angle of a half space onto a third of a circle.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Opening and closing an angle

For every `C` the function `closeAngle C` is an increasing diffeomorphism of the line that fixes
`0` and sends `2π/3` to `π`; for `C ≤ 3/2` it is the identity up to `π/4`, and for `2 ≤ C` it is
the multiplication by `3/2`.  `openAngle C` is its inverse.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.Stabilising

/-- The weight of the linear profile. -/
def nearWeight (C : ℝ) : ℝ := smoothTransition (2 * C - 3)

/-- The step of the profile that is the identity up to `π/4`. -/
def farStep (β : ℝ) : ℝ := π / 3 * smoothTransition ((β - π / 4) / (5 * π / 12))

/-- An increasing profile taking `2π/3` to `π`. -/
def closeAngle (C β : ℝ) : ℝ :=
  (1 - nearWeight C) * (β + farStep β) + nearWeight C * (3 / 2 * β)

theorem nearWeight_mem_Icc (C : ℝ) : nearWeight C ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem nearWeight_of_le {C : ℝ} (hC : C ≤ 3 / 2) : nearWeight C = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem nearWeight_of_ge {C : ℝ} (hC : 2 ≤ C) : nearWeight C = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem farStep_mem_Icc (β : ℝ) : farStep β ∈ Icc (0 : ℝ) (π / 3) :=
  ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩

theorem farStep_of_le {β : ℝ} (hβ : β ≤ π / 4) : farStep β = 0 := by
  rw [farStep, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero]

theorem monotone_farStep : Monotone farStep := fun a b h => by
  refine mul_le_mul_of_nonneg_left (smoothTransition.monotone ?_) (by positivity)
  gcongr

theorem closeAngle_of_le {C β : ℝ} (hC : C ≤ 3 / 2) (hβ : β ≤ π / 4) :
    closeAngle C β = β := by
  simp [closeAngle, nearWeight_of_le hC, farStep_of_le hβ]

theorem closeAngle_of_ge {C : ℝ} (hC : 2 ≤ C) (β : ℝ) : closeAngle C β = 3 / 2 * β := by
  simp [closeAngle, nearWeight_of_ge hC]

theorem closeAngle_zero (C : ℝ) : closeAngle C 0 = 0 := by
  simp [closeAngle, farStep_of_le (show (0 : ℝ) ≤ π / 4 by positivity)]

theorem closeAngle_two_pi_div_three (C : ℝ) : closeAngle C (2 * π / 3) = π := by
  have h : farStep (2 * π / 3) = π / 3 := by
    rw [farStep, smoothTransition.one_of_one_le, mul_one]
    rw [le_div_iff₀ (by positivity)]
    linarith [pi_pos]
  rw [closeAngle, h]
  ring

theorem contDiff_closeAngle : ContDiff ℝ ∞ fun p : ℝ × ℝ => closeAngle p.1 p.2 := by
  have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold closeAngle nearWeight farStep
  fun_prop

theorem strictMono_closeAngle (C : ℝ) : StrictMono (closeAngle C) := fun a b h => by
  obtain ⟨h0, h1⟩ := nearWeight_mem_Icc C
  have hm := monotone_farStep h.le
  simp only [closeAngle]
  nlinarith

theorem deriv_closeAngle_pos (C β : ℝ) : 0 < deriv (closeAngle C) β := by
  obtain ⟨h0, h1⟩ := nearWeight_mem_Icc C
  have hd : DifferentiableAt ℝ farStep β := by
    have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    have : ContDiff ℝ ∞ farStep := by unfold farStep; fun_prop
    exact this.differentiable (by simp) β
  have h : HasDerivAt (closeAngle C)
      ((1 - nearWeight C) * (1 + deriv farStep β) + nearWeight C * (3 / 2 * 1)) β :=
    (((hasDerivAt_id β).add hd.hasDerivAt).const_mul _).add
      (((hasDerivAt_id β).const_mul (3 / 2 : ℝ)).const_mul _)
  rw [h.deriv]
  have := monotone_farStep.deriv_nonneg (x := β)
  nlinarith

theorem surjective_closeAngle (C : ℝ) : Function.Surjective (closeAngle C) := by
  obtain ⟨h0, h1⟩ := nearWeight_mem_Icc C
  refine (contDiff_closeAngle.comp (contDiff_prodMk_right C)).continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with β hβ
    simp only [closeAngle, Function.comp_apply, id]
    nlinarith [(farStep_mem_Icc β).1]
  · refine tendsto_atBot_mono' _ ?_ tendsto_id
    filter_upwards [eventually_le_atBot 0] with β hβ
    simp only [closeAngle, Function.comp_apply, id]
    rw [farStep_of_le (by linarith [pi_pos])]
    nlinarith

/-- The inverse of the profile. -/
def openAngle (C : ℝ) : ℝ → ℝ := Function.invFun (closeAngle C)

theorem closeAngle_openAngle (C β : ℝ) : closeAngle C (openAngle C β) = β :=
  Function.rightInverse_invFun (surjective_closeAngle C) β

theorem openAngle_closeAngle (C β : ℝ) : openAngle C (closeAngle C β) = β :=
  Function.leftInverse_invFun (strictMono_closeAngle C).injective β

theorem openAngle_le_iff {C a b : ℝ} : openAngle C a ≤ b ↔ a ≤ closeAngle C b := by
  rw [← (strictMono_closeAngle C).le_iff_le, closeAngle_openAngle]

theorem le_openAngle_iff {C a b : ℝ} : b ≤ openAngle C a ↔ closeAngle C b ≤ a := by
  rw [← (strictMono_closeAngle C).le_iff_le, closeAngle_openAngle]

theorem openAngle_of_le {C β : ℝ} (hC : C ≤ 3 / 2) (hβ : β ≤ π / 4) : openAngle C β = β := by
  conv_lhs => rw [← closeAngle_of_le hC hβ]
  exact openAngle_closeAngle C β

theorem openAngle_of_ge {C : ℝ} (hC : 2 ≤ C) (β : ℝ) : openAngle C β = 2 / 3 * β := by
  have h : closeAngle C (2 / 3 * β) = β := by rw [closeAngle_of_ge hC]; ring
  conv_lhs => rw [← h]
  exact openAngle_closeAngle C _

theorem contDiff_openAngle : ContDiff ℝ ∞ fun p : ℝ × ℝ => openAngle p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨C, β⟩ => ?_
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, closeAngle p.1 p.2)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk contDiff_closeAngle
  set q : ℝ × ℝ := (C, openAngle C β) with hq
  have hΦq : Φ q = (C, β) := Prod.ext rfl (closeAngle_openAngle C β)
  have hf : HasFDerivAt (fun p : ℝ × ℝ => closeAngle p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => closeAngle p.1 p.2) q) q :=
    (contDiff_closeAngle.differentiable (by simp) q).hasFDerivAt
  have hd : fderiv ℝ (fun p : ℝ × ℝ => closeAngle p.1 p.2) q (0, 1) =
      deriv (closeAngle C) q.2 :=
    (hf.comp_hasDerivAt (f := fun t => (C, t)) q.2
      ((hasDerivAt_const q.2 C).prodMk (hasDerivAt_id' q.2))).deriv.symm
  set A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (fderiv ℝ (fun p : ℝ × ℝ => closeAngle p.1 p.2) q) with hA
  have hAinj : Function.Injective (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : w.1 = 0 := congrArg Prod.fst hw
    have h2 : fderiv ℝ (fun p : ℝ × ℝ => closeAngle p.1 p.2) q w = 0 := congrArg Prod.snd hw
    rw [show w = w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp [h1], map_smul, hd, smul_eq_mul,
      mul_eq_zero, or_iff_left (deriv_closeAngle_pos C q.2).ne'] at h2
    exact Prod.ext h1 h2
  let e := (LinearEquiv.ofInjectiveEndo _ hAinj).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := by
    have : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = A := ContinuousLinearMap.ext fun w => rfl
    rw [this]
    exact hasFDerivAt_fst.prodMk hf
  have hat : ContDiffAt ℝ ∞ Φ q := hΦ.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hu := (hat.hasStrictFDerivAt' he hn).localInverse_unique
    (g := fun p : ℝ × ℝ => (p.1, openAngle p.1 p.2))
    (Eventually.of_forall fun p => Prod.ext rfl (openAngle_closeAngle p.1 p.2))
  have h := (hat.to_localInverse he hn).congr_of_eventuallyEq hu
  rw [hΦq] at h
  exact h.snd

end HandleCalculus.Stabilising

end
