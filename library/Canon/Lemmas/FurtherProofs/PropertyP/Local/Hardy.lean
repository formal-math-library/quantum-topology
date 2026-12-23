/-
Hardy's inequality in dimension four and the energy identity of operators of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol

/-!
# Hardy's inequality and the energy identity

For functions with compact support on `ℝ⁴` the square mean of `u / |x|` is at most that of the
derivatives of `u`, and an operator `∑ i, γ i ∂ᵢ` of Dirac type has the same energy as the
derivatives.  The constant one in Hardy's inequality is what makes the weight `|x| ^ (-1 / 2)`
harmless in energy estimates.

## Main definitions

* `FurtherProofs.PropertyP.Local.pd i u`: the partial derivatives.
* `FurtherProofs.PropertyP.Local.gradSq u`: the squared length of the derivative.

## Main results

* `FurtherProofs.PropertyP.Local.integral_sq_div_le`: Hardy's inequality, regularised.
* `FurtherProofs.PropertyP.Local.integral_norm_sq_symbol`: the energy identity.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP.Local

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : EuclideanSpace ℝ (Fin 4) → F}

/-- The `i`-th partial derivative. -/
def pd (i : Fin 4) (u : EuclideanSpace ℝ (Fin 4) → F) (x : EuclideanSpace ℝ (Fin 4)) : F :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The squared length of the derivative of a function on `ℝ⁴`. -/
def gradSq (u : EuclideanSpace ℝ (Fin 4) → F) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i, ‖pd i u x‖ ^ 2

theorem gradSq_nonneg (u : EuclideanSpace ℝ (Fin 4) → F) (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_pd (hu : ContDiff ℝ 1 u) (i : Fin 4) : Continuous (pd i u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_gradSq (hu : ContDiff ℝ 1 u) : Continuous (gradSq u) :=
  continuous_finsetSum _ fun i _ => (continuous_pd hu i).norm.pow 2

theorem pd_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∉ tsupport u) (i : Fin 4) :
    pd i u x = 0 := by
  simp [pd, fderiv_of_notMem_tsupport ℝ hx]

theorem gradSq_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∉ tsupport u) :
    gradSq u x = 0 := by
  simp [gradSq, pd_eq_zero_of_notMem hx]

theorem hasCompactSupport_gradSq (hs : HasCompactSupport u) : HasCompactSupport (gradSq u) :=
  HasCompactSupport.intro hs fun _ hx => gradSq_eq_zero_of_notMem hx

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {u : EuclideanSpace ℝ (Fin 4) → F}

/-- **Hardy's inequality** in dimension four, regularised at the point. -/
theorem integral_sq_div_le (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (c : EuclideanSpace ℝ (Fin 4)) {s : ℝ} (hs0 : 0 < s) :
    ∫ x, ‖u x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) ≤ ∫ x, gradSq u x := by
  set q : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => ‖x - c‖ ^ 2 + s ^ 2 with hq
  have hq0 : ∀ x, 0 < q x := fun x => by positivity
  have hqc : ContDiff ℝ 1 q := ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  set h : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun i x => ‖u x‖ ^ 2 * ((x i - c i) * (q x)⁻¹) with hh
  have hproj : ∀ i, ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  have hhc : ∀ i, ContDiff ℝ 1 (h i) := fun i =>
    (hu.norm_sq ℝ).mul (((hproj i).sub contDiff_const).mul (hqc.inv fun x => (hq0 x).ne'))
  have hhs : ∀ i, HasCompactSupport (h i) := fun i => HasCompactSupport.intro hs fun x hx => by
    simp [hh, image_eq_zero_of_notMem_tsupport hx]
  have hpd : ∀ i x, pd i (h i) x = 2 * ⟪u x, pd i u x⟫ * ((x i - c i) / q x) +
      ‖u x‖ ^ 2 * (1 / q x - 2 * (x i - c i) ^ 2 / q x ^ 2) := by
    intro i x
    have h1 := (hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq
    have h2 : HasFDerivAt q (2 • (innerSL ℝ (x - c))) x := by
      have h : HasFDerivAt q _ x := ((hasFDerivAt_id x).sub_const c).norm_sq.add_const (s ^ 2)
      exact h.congr_fderiv (by ext; simp)
    have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y i - c i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.sub_const _
    have h4 : HasFDerivAt (h i) _ x :=
      h1.mul (h3.mul ((hasDerivAt_inv (hq0 x).ne').comp_hasFDerivAt x h2))
    have h6 := (hq0 x).ne'
    rw [pd, h4.fderiv]
    simp [pd, EuclideanSpace.inner_single_right]
    field_simp
    ring
  have hpt : ∀ x, ‖u x‖ ^ 2 / q x - gradSq u x ≤ ∑ i, pd i (h i) x := by
    intro x
    have h0 := hq0 x
    have h1 : ∀ i, -(‖u x‖ ^ 2 * ((x i - c i) / q x) ^ 2 + ‖pd i u x‖ ^ 2) ≤
        2 * ⟪u x, pd i u x⟫ * ((x i - c i) / q x) := fun i => by
      have h := abs_real_inner_le_norm (u x) (pd i u x)
      have h' : |2 * ⟪u x, pd i u x⟫ * ((x i - c i) / q x)| ≤
          2 * (‖u x‖ * ‖pd i u x‖) * |(x i - c i) / q x| := by
        rw [abs_mul, abs_mul, abs_two]
        gcongr
      have h2 := neg_abs_le (2 * ⟪u x, pd i u x⟫ * ((x i - c i) / q x))
      have h3 := sq_nonneg (‖u x‖ * |(x i - c i) / q x| - ‖pd i u x‖)
      have h4 : |(x i - c i) / q x| ^ 2 = ((x i - c i) / q x) ^ 2 := sq_abs _
      nlinarith
    have h2 : ∑ i, (x i - c i) ^ 2 = q x - s ^ 2 := by
      simp [hq, EuclideanSpace.norm_sq_eq]
    calc ‖u x‖ ^ 2 / q x - gradSq u x
        ≤ ‖u x‖ ^ 2 * (4 / q x - 3 * (q x - s ^ 2) / q x ^ 2) - gradSq u x := by
          have h3 : 4 / q x - 3 * (q x - s ^ 2) / q x ^ 2 = 1 / q x + 3 * s ^ 2 / q x ^ 2 := by
            field_simp
            ring
          have h4 : 0 ≤ ‖u x‖ ^ 2 * (3 * s ^ 2 / q x ^ 2) := by positivity
          rw [h3, mul_add, mul_one_div]
          linarith
      _ = ∑ i, (-(‖u x‖ ^ 2 * ((x i - c i) / q x) ^ 2 + ‖pd i u x‖ ^ 2) +
            ‖u x‖ ^ 2 * (1 / q x - 2 * (x i - c i) ^ 2 / q x ^ 2)) := by
          rw [← h2, gradSq]
          simp only [Fin.sum_univ_four]
          field_simp
          ring
      _ ≤ ∑ i, pd i (h i) x := Finset.sum_le_sum fun i _ => by
          rw [hpd]
          linarith [h1 i]
  have hi1 : Integrable (fun x => ‖u x‖ ^ 2 / q x) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hu.continuous.norm.pow 2).div hqc.continuous fun x => (hq0 x).ne'
    · exact HasCompactSupport.intro hs fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have hi2 : Integrable (gradSq u) :=
    (continuous_gradSq hu).integrable_of_hasCompactSupport (hasCompactSupport_gradSq hs)
  have hi3 : ∀ i, Integrable (pd i (h i)) := fun i =>
    (continuous_pd (hhc i) i).integrable_of_hasCompactSupport ((hhs i).fderiv_apply ℝ _)
  have key := integral_mono (hi1.sub hi2) (integrable_finsetSum _ fun i _ => hi3 i) hpt
  rw [integral_finsetSum _ fun i _ => hi3 i] at key
  have h0 : ∀ i, ∫ x, pd i (h i) x = 0 := fun i =>
    DiracSystem.integral_fderiv_apply_eq_zero (hhc i) (hhs i) _
  simp only [Pi.sub_apply] at key
  rw [integral_sub hi1 hi2, Finset.sum_eq_zero fun i _ => h0 i] at key
  linarith

/-- **The energy identity**: an operator of Dirac type has the energy of the derivatives. -/
theorem integral_norm_sq_symbol [FiniteDimensional ℝ F] {γ : Fin 4 → F →L[ℝ] F}
    (hγ : IsDiracSymbol γ) (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    ∫ x, ‖∑ i, γ i (pd i u x)‖ ^ 2 = ∫ x, gradSq u x := by
  have h := DiracSystem.integral_norm_sq_eq (μ := volume) hu hs
    (fun i : Fin 4 => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 4))) (a := fun i _ => γ i)
    (B := fun i j _ => ContinuousLinearMap.adjoint (γ i) ∘L γ j)
    (G := fun i j _ => if i = j then 1 else 0)
    (fun i j _ p q => by simp [ContinuousLinearMap.adjoint_inner_right])
    (fun _ _ => contDiff_const) (fun _ _ => contDiff_const) fun i j _ => by
      ext1 p
      refine (hγ.adjoint_apply_add i j p).trans ?_
      split_ifs <;> simp
  simpa [gradSq, pd, real_inner_self_eq_norm_sq] using h

end FurtherProofs.PropertyP.Local
