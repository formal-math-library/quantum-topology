/-
Smooth plateaus over boxes.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth plateaus over boxes

A smooth function of one variable that rises from zero to one, stays there and falls back to zero,
and the products of such functions of the coordinates of a Euclidean space.

## Main definitions

* `FurtherProofs.SeamWheel.plateau`: the function of one variable, one on `[-1, 1]` and zero off
  `(-2, 2)`.
* `FurtherProofs.SeamWheel.boxPlateau c a`: the product of the functions
  `plateau (a i * (u i - c i))`.

## Main results

* `FurtherProofs.SeamWheel.boxPlateau_pos_iff`: where it is positive.
* `FurtherProofs.SeamWheel.fderiv_boxPlateau_single`: its derivative along a coordinate vector.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.SeamWheel

/-- A smooth function with values in `[0, 1]` that is one on `[-1, 1]` and zero off `(-2, 2)`. -/
def plateau (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 2) * Real.smoothTransition (2 - t)

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem differentiableAt_plateau (t : ℝ) : DifferentiableAt ℝ plateau t :=
  contDiff_plateau.differentiable (by simp) t

theorem plateau_nonneg (t : ℝ) : 0 ≤ plateau t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem plateau_le_one (t : ℝ) : plateau t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem plateau_eq_one {t : ℝ} (h : |t| ≤ 1) : plateau t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem plateau_pos_iff {t : ℝ} : 0 < plateau t ↔ |t| < 2 := by
  rw [abs_lt]
  refine ⟨fun h => ?_, fun h => mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))⟩
  by_contra hn
  rcases not_and_or.1 hn with h' | h'
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul] at h
    exact h.false
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := 2 - t) (by linarith), mul_zero] at h
    exact h.false

/-- The function is flat where it is one. -/
theorem deriv_plateau_eq_zero {t : ℝ} (h : |t| ≤ 1) : deriv plateau t = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s =>
    (plateau_le_one s).trans (plateau_eq_one h).ge)

/-- On the right the function falls. -/
theorem deriv_plateau_nonpos {t : ℝ} (h : 0 ≤ t) : deriv plateau t ≤ 0 := by
  have hev : plateau =ᶠ[𝓝 t] fun s => Real.smoothTransition (2 - s) := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < t by linarith)] with s hs
    rw [plateau, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  rw [hev.deriv_eq]
  exact Antitone.deriv_nonpos fun s s' hs => Real.smoothTransition.monotone (by linarith)

/-- Somewhere on the right the function falls with slope one. -/
theorem exists_deriv_plateau : ∃ t ∈ Ioo (1 : ℝ) 2, deriv plateau t = -1 := by
  obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope plateau (show (1 : ℝ) < 2 by norm_num)
    contDiff_plateau.continuous.continuousOn fun s _ =>
      (differentiableAt_plateau s).differentiableWithinAt
  refine ⟨t, ht, h.trans ?_⟩
  have h2 : plateau 2 = 0 := le_antisymm (not_lt.1 fun h => by
    rw [plateau_pos_iff] at h
    norm_num at h) (plateau_nonneg 2)
  rw [h2, plateau_eq_one (by norm_num)]
  norm_num

/-- Somewhere the transition from zero to one has slope one. -/
theorem exists_deriv_smoothTransition :
    ∃ t ∈ Ioo (0 : ℝ) 1, deriv Real.smoothTransition t = 1 := by
  obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope Real.smoothTransition (show (0 : ℝ) < 1 by norm_num)
    Real.smoothTransition.continuous.continuousOn fun s _ =>
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).differentiableWithinAt
  refine ⟨t, ht, h.trans ?_⟩
  rw [Real.smoothTransition.one, Real.smoothTransition.zero]
  norm_num

variable {n : ℕ} (c a : Fin n → ℝ)

/-- The product of plateaus in the coordinates, around `c i` and with half width of the top
`1 / a i`. -/
def boxPlateau (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, plateau (a i * (u i - c i))

variable {c a} {u : EuclideanSpace ℝ (Fin n)}

theorem contDiff_boxPlateau : ContDiff ℝ ∞ (boxPlateau c a) :=
  contDiff_prod fun i _ => contDiff_plateau.comp
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const))

theorem boxPlateau_nonneg (u : EuclideanSpace ℝ (Fin n)) : 0 ≤ boxPlateau c a u :=
  Finset.prod_nonneg fun _ _ => plateau_nonneg _

theorem boxPlateau_pos_iff : 0 < boxPlateau c a u ↔ ∀ i, |a i * (u i - c i)| < 2 := by
  refine ⟨fun h i => plateau_pos_iff.1 ((plateau_nonneg _).lt_of_ne' fun h0 => h.ne' ?_),
    fun h => Finset.prod_pos fun i _ => plateau_pos_iff.2 (h i)⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

theorem boxPlateau_eq_one (h : ∀ i, |a i * (u i - c i)| ≤ 1) : boxPlateau c a u = 1 :=
  Finset.prod_eq_one fun i _ => plateau_eq_one (h i)

/-- The product of plateaus of finite widths has compact support. -/
theorem hasCompactSupport_boxPlateau (ha : ∀ i, 0 < a i) : HasCompactSupport (boxPlateau c a) := by
  refine HasCompactSupport.intro ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i => isCompact_Icc (a := c i - 2 / a i) (b := c i + 2 / a i)))
    fun u hu => le_antisymm (not_lt.1 fun h => hu fun i _ => ?_) (boxPlateau_nonneg u)
  have h1 := abs_lt.1 (boxPlateau_pos_iff.1 h i)
  have h2 : a i * (2 / a i) = 2 := mul_div_cancel₀ 2 (ha i).ne'
  constructor
  · refine le_of_mul_le_mul_left ?_ (ha i)
    show a i * (c i - 2 / a i) ≤ a i * u i
    linarith [h1.1, mul_sub (a i) (u i) (c i), mul_sub (a i) (c i) (2 / a i)]
  · refine le_of_mul_le_mul_left ?_ (ha i)
    show a i * u i ≤ a i * (c i + 2 / a i)
    linarith [h1.2, mul_sub (a i) (u i) (c i), mul_add (a i) (c i) (2 / a i)]

/-- The derivative along a coordinate vector. -/
theorem fderiv_boxPlateau_single (j : Fin n) :
    fderiv ℝ (boxPlateau c a) u (EuclideanSpace.single j 1) =
      a j * deriv plateau (a j * (u j - c j)) *
        ∏ i ∈ Finset.univ.erase j, plateau (a i * (u i - c i)) := by
  have h1 : ∀ i : Fin n, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) =>
      plateau (a i * (u i - c i))) ((deriv plateau (a i * (u i - c i)) * a i) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) u := fun i => by
    have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) => a i * (u i - c i))
        (a i • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) u :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (c i)).const_mul (a i)
    have h3 := (differentiableAt_plateau (a i * (u i - c i))).hasDerivAt.comp_hasFDerivAt u h2
    rwa [smul_smul] at h3
  have h := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h1 i
  rw [show boxPlateau c a = fun u => ∏ i, plateau (a i * (u i - c i)) from rfl, h.fderiv,
    sum_apply, Finset.sum_eq_single j]
  · simp
    ring
  · intro i _ hij
    simp [hij]
  · simp

/-- Along a coordinate on its plateau the function is flat. -/
theorem fderiv_boxPlateau_single_eq_zero {j : Fin n} (h : |a j * (u j - c j)| ≤ 1) :
    fderiv ℝ (boxPlateau c a) u (EuclideanSpace.single j 1) = 0 := by
  rw [fderiv_boxPlateau_single, deriv_plateau_eq_zero h, mul_zero, zero_mul]

/-- The function falls along a coordinate above its centre. -/
theorem fderiv_boxPlateau_single_nonpos {j : Fin n} (ha : 0 ≤ a j) (h : c j ≤ u j) :
    fderiv ℝ (boxPlateau c a) u (EuclideanSpace.single j 1) ≤ 0 := by
  rw [fderiv_boxPlateau_single]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha
    (deriv_plateau_nonpos (mul_nonneg ha (sub_nonneg.2 h))))
      (Finset.prod_nonneg fun _ _ => plateau_nonneg _)

/-- Where the function vanishes its derivative does. -/
theorem fderiv_boxPlateau_eq_zero (h : boxPlateau c a u = 0) : fderiv ℝ (boxPlateau c a) u = 0 :=
  IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun _ => h.trans_le (boxPlateau_nonneg _))

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
