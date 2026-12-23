/-
The curvature between two connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coulomb

/-!
# Connections between two connections

Let `φ` be a function with values in `[0, 1]`.  Where the connections `x` and `a` solve the
perturbed equation of anti-self-duality, the connection `x + φ (a - x)` solves it up to an error
which is bounded by the difference `a - x`.

## Main definition

* `FurtherProofs.PropertyP.interpolate φ x a`: the connection `x + φ (a - x)`.

## Main results

* `FurtherProofs.PropertyP.curvature_interpolate`: its curvature.
* `FurtherProofs.PropertyP.norm_curvature_interpolate_sub_le`: a bound of the curvature.
* `FurtherProofs.PropertyP.enorm_selfDualForm_interpolate_le`: the error of the equation.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type*} {ι : Type*} {φ : M → ℝ} {y : M}

/-- The form which is `a` where `φ` is one and `x` where `φ` is zero. -/
def interpolate (φ : M → ℝ) (x a : ι → M → ℍ[ℝ]) (i : ι) (y : M) : ℍ[ℝ] :=
  x i y + φ y • (a i y - x i y)

theorem interpolate_eq_left {x a : ι → M → ℍ[ℝ]} (h : φ y = 1) (i : ι) :
    interpolate φ x a i y = a i y := by
  rw [interpolate, h, one_smul, add_sub_cancel]

theorem interpolate_eq_right {x a : ι → M → ℍ[ℝ]} (h : φ y = 0) (i : ι) :
    interpolate φ x a i y = x i y := by
  rw [interpolate, h, zero_smul, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- **The curvature between two connections.** -/
theorem curvature_interpolate [IsManifold I ∞ M] [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {x a : ι → M → ℍ[ℝ]}
    (hx : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (x i) y)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) y) (hφ : MDifferentiableAt I 𝓘(ℝ) φ y)
    (j k : ι) : curvature he (interpolate φ x a) j k y =
      (1 - φ y) • curvature he x j k y + φ y • curvature he a j k y +
        (frameDeriv e j φ y • (a k y - x k y) - frameDeriv e k φ y • (a j y - x j y) -
          (φ y * (1 - φ y)) • ⁅a j y - x j y, a k y - x k y⁆) := by
  have h1 : ∀ j k, frameDeriv e j (interpolate φ x a k) y = frameDeriv e j (x k) y +
      (φ y • (frameDeriv e j (a k) y - frameDeriv e j (x k) y) +
        frameDeriv e j φ y • (a k y - x k y)) := fun j k => by
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => a k z - x k z) y := (ha k).sub (hx k)
    have h3 : frameDeriv e j (fun z => a k z - x k z) y =
        frameDeriv e j (a k) y - frameDeriv e j (x k) y := by
      have h := ((ha k).hasMFDerivAt.sub (hx k).hasMFDerivAt).mfderiv
      exact congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (e j y)) h
    rw [← h3, ← frameDeriv_fun_smul e j hφ h2]
    exact frameDeriv_fun_add e j (hx k) (hφ.smul h2)
  have h4 : ∑ i, structureFunction he j k i y • interpolate φ x a i y =
      ∑ i, structureFunction he j k i y • x i y +
        φ y • (∑ i, structureFunction he j k i y • a i y -
          ∑ i, structureFunction he j k i y • x i y) := by
    simp only [interpolate, smul_add, Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.smul_sum, ← smul_sub, smul_comm (φ y)]
  simp only [curvature, extDeriv, h1, h4, Ring.lie_def]
  simp only [interpolate, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

variable [IsManifold I ∞ M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G]
  [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {x a : Fin 4 → M → ℍ[ℝ]}
  {D m : ℝ≥0}

/-- **The curvature between two connections** is close to the curvature between the curvatures. -/
theorem norm_curvature_interpolate_sub_le (hx : IsConnection I q x) (ha : IsConnection I q a)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ01 : φ y ∈ Icc 0 1) (hD : ∀ i, |frameDeriv e i φ y| ≤ D)
    (hm : ‖toForm (a - x) y‖ ≤ m) (j k : Fin 4) :
    ‖curvature he (interpolate φ x a) j k y -
      ((1 - φ y) • curvature he x j k y + φ y • curvature he a j k y)‖ ≤
        2 * (D + m) * ‖toForm (a - x) y‖ := by
  set b := toForm (a - x)
  have hbi : ∀ i, ‖a i y - x i y‖ ≤ ‖b y‖ := fun i => PiLp.norm_apply_le (b y) i
  have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f y :=
    fun h => h.mdifferentiableAt (by simp)
  have h6 : ∀ j k, ‖frameDeriv e j φ y • (a k y - x k y)‖ ≤ D * ‖b y‖ := fun j k => by
    rw [norm_smul]
    exact mul_le_mul (hD j) (hbi k) (norm_nonneg _) D.coe_nonneg
  have h7 : ‖(φ y * (1 - φ y)) • ⁅a j y - x j y, a k y - x k y⁆‖ ≤ 2 * m * ‖b y‖ := by
    obtain ⟨h8, h9⟩ := hφ01
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h8 (sub_nonneg.2 h9))]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ h9 (sub_nonneg.2 h9) (by linarith))).trans ((norm_lie_le _ _).trans ?_)
    gcongr
    · exact (hbi j).trans hm
    · exact hbi k
  rw [curvature_interpolate he (fun i => hd (hx i).1) (fun i => hd (ha i).1)
    (hφ.mdifferentiableAt (by simp)), add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h6 j k) (h6 k j))) h7).trans_eq ?_)
  ring

/-- The self-dual curvature between two connections. -/
theorem norm_selfDualCurvature_interpolate_sub_le (hx : IsConnection I q x)
    (ha : IsConnection I q a) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ01 : φ y ∈ Icc 0 1)
    (hD : ∀ i, |frameDeriv e i φ y| ≤ D) (hm : ‖toForm (a - x) y‖ ≤ m) (i : Fin 3) :
    ‖selfDualCurvature he (interpolate φ x a) i y -
      ((1 - φ y) • selfDualCurvature he x i y + φ y • selfDualCurvature he a i y)‖ ≤
        4 * (D + m) * ‖toForm (a - x) y‖ := by
  have h5 := norm_curvature_interpolate_sub_le (he := he) hx ha hφ hφ01 hD hm
  have h6 : ∀ v w v₀ v₁ w₀ w₁ : ℍ[ℝ], v + w - ((1 - φ y) • (v₀ + w₀) + φ y • (v₁ + w₁)) =
      (v - ((1 - φ y) • v₀ + φ y • v₁)) + (w - ((1 - φ y) • w₀ + φ y • w₁)) := fun v w _ _ _ _ => by
    module
  simp only [selfDualCurvature, selfDual]
  rw [h6]
  refine (norm_add_le _ _).trans ((add_le_add (h5 _ _) (h5 _ _)).trans_eq ?_)
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Perturbation (I := I) e q}

/-- **The error of the equation** between two connections, at a point where both solve it. -/
theorem enorm_selfDualForm_interpolate_le (ht : IsTwist e q) (hx : IsConnection I q x)
    (ha : IsConnection I q a) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφg : ∀ (g : G) y, φ (g • y) = φ y)
    (hφ01 : ∀ z, φ z ∈ Icc 0 1) (hD : ∀ i, |frameDeriv e i φ y| ≤ D)
    (hm : ‖toForm (a - x) y‖ ≤ m) (hx0 : ∀ i, selfDualCurvature he x i y + P.toFun x i y = 0)
    (ha0 : ∀ i, selfDualCurvature he a i y + P.toFun a i y = 0) :
    ‖selfDualForm (selfDualCurvature he (interpolate φ x a) + P.toFun (interpolate φ x a)) y‖ₑ ≤
      (12 * (D + m) : ℝ≥0) * ‖toForm (a - x) y‖ₑ +
        2 * P.majorant.toFun (formSize (a - x)) y := by
  set b := toForm (a - x)
  set w : M → FormSpace := fun z => φ z • b z
  have hb : IsConnection I q (components b) := ha.sub hx
  have hw : IsConnection I q (components w) := hb.fun_smul hφ hφg
  have hxb : x + components b = a := add_sub_cancel _ _
  have hxw : x + components w = interpolate φ x a := rfl
  set S : Fin 3 → M → ℍ[ℝ] := fun i z => selfDualCurvature he (interpolate φ x a) i z -
    ((1 - φ z) • selfDualCurvature he x i z + φ z • selfDualCurvature he a i z) with hS
  have h1 : selfDualForm (selfDualCurvature he (interpolate φ x a) +
      P.toFun (interpolate φ x a)) y = selfDualForm S y +
        (variation P x w y - φ y • variation P x b y) := by
    ext i : 1
    refine Fin.cases (by simp [selfDualForm, variation]) (fun i => ?_) i
    show selfDualCurvature he (interpolate φ x a) i y + P.toFun (interpolate φ x a) i y =
      selfDualCurvature he (interpolate φ x a) i y -
        ((1 - φ y) • selfDualCurvature he x i y + φ y • selfDualCurvature he a i y) +
        (P.toFun (x + components w) i y - P.toFun x i y -
          φ y • (P.toFun (x + components b) i y - P.toFun x i y))
    rw [eq_neg_of_add_eq_zero_left (hx0 i), eq_neg_of_add_eq_zero_left (ha0 i), hxb, hxw]
    module
  have h6 : ‖selfDualForm S y‖ₑ ≤ (12 * (D + m) : ℝ≥0) * ‖b y‖ₑ := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
    refine ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ((norm_le_sum_norm _).trans ?_))
    rw [Fin.sum_univ_succ]
    refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ =>
      norm_selfDualCurvature_interpolate_sub_le hx ha hφ (hφ01 y) hD hm i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h7 : ∀ z, ‖φ z‖ₑ ≤ 1 := fun z => by
    rw [Real.enorm_eq_ofReal (hφ01 z).1]
    exact ENNReal.ofReal_le_one.2 (hφ01 z).2
  have h8 : formSize (components w) ≤ formSize (components b) := fun z =>
    Finset.sum_le_sum fun i _ => by
      show ‖φ z • b z i‖ₑ ≤ ‖b z i‖ₑ
      rw [enorm_smul]
      exact mul_le_of_le_one_left' (h7 z)
  rw [h1]
  refine (enorm_add_le _ _).trans (add_le_add h6 (enorm_sub_le.trans ?_))
  rw [two_mul, enorm_smul]
  exact add_le_add ((enorm_variation_le hx hw y ht).trans (P.majorant.mono h8 y))
    ((mul_le_of_le_one_left' (h7 y)).trans (enorm_variation_le hx hb y ht))

end FurtherProofs.PropertyP
