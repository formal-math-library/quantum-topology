/-
Constant perturbations of the Chern-Simons-Dirac functional by exact two-forms.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.SeibergWitten.GaugeEquivariance

/-!
# Exact perturbations

The integral of `a ∧ dξ` is a function of the connection `A₀ + i a` that is invariant under the
gauge group. Its gradient is a multiple of the constant one-form `*dξ`, which is a tame
perturbation.

## Main definitions

* `FurtherProofs.MonopoleKnot.exactForm he ξ`: the one-form `*dξ`.
* `FurtherProofs.MonopoleKnot.exactPerturbation he ξ`: the constant perturbation by it.

## Main results

* `FurtherProofs.MonopoleKnot.isTame_exactPerturbation`: it is tame.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer
open Manifold.FrameHodge

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Constant

variable {Y : Type*}

/-- The derivatives of a constant map vanish. -/
theorem fieldDerivative_const_succ (b : MonopoleFloer.Field Y) {m : ℕ}
    (hs : Fin (m + 1) → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y) :
    fieldDerivative (fun _ => b) hs x = 0 := by
  have h (c : MonopoleFloer.Field Y) : ((fun y => deriv (fun _ : ℝ => c.1 y) 0,
      fun y => deriv (fun _ : ℝ => c.2 y) 0) : MonopoleFloer.Field Y) = 0 :=
    Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
  induction m generalizing x with
  | zero => exact h b
  | succ m ih =>
    rw [fieldDerivative_succ]
    simp only [ih]
    exact h 0

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

theorem fieldNorm_zero_right (k : ℕ) : fieldNorm e k (0 : MonopoleFloer.Field Y) = 0 := by
  have h0 (l : ℕ) (y : Y) : derivNormSq e l (0 : Y → ℍ[ℝ]) y = 0 := derivNormSq_const_zero l y
  have h1 (l : ℕ) (y : Y) : derivNormSq e l (fun _ : Y => (0 : ℝ)) y = 0 :=
    derivNormSq_const_zero l y
  simp [fieldNorm, h0, h1]

theorem pathNormNat_zero_right (k : ℕ) : pathNormNat e k (0 : ℝ → MonopoleFloer.Field Y) = 0 := by
  have h (j : ℕ) (t : ℝ) : timeDeriv j (0 : ℝ → MonopoleFloer.Field Y) t = 0 :=
    Prod.ext (funext fun y => by cases j <;> simp [timeDeriv])
      (funext fun y => by cases j <;> simp [timeDeriv])
  simp [pathNormNat, h, fieldNorm_zero_right]

theorem dualPathNorm_nonneg (k : ℕ) (z : ℝ → MonopoleFloer.Field Y) : 0 ≤ dualPathNorm e k z := by
  refine Real.sSup_nonneg' ⟨_, ⟨0, ⟨contMDiff_const, contMDiff_const⟩, by simp [tsupport],
    by simp [pathNormNat_zero_right], rfl⟩, ?_⟩
  simp [pathPairing, fieldInner]

theorem dualPathNorm_zero_right (k : ℕ) :
    dualPathNorm e k (0 : ℝ → MonopoleFloer.Field Y) = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (dualPathNorm_nonneg k 0)
  rintro r ⟨w, -, -, -, rfl⟩
  simp [pathPairing, fieldInner]

/-- A constant map extends continuously with all its derivatives. -/
theorem extendsContinuously_const_map (b : MonopoleFloer.Field Y) (k : ℕ) {m : ℕ}
    {σ : Fin m → (ℝ → MonopoleFloer.Field Y) → ℝ} (hσ : ∀ i h, 0 ≤ σ i h)
    {l : (ℝ → MonopoleFloer.Field Y) → ℝ} (hl : l 0 = 0) :
    ExtendsContinuously e (fun _ => b) k σ l := by
  refine ⟨fun z _ => ?_, fun z _ _ ε hε => Filter.Eventually.of_forall fun p hs _ => ?_⟩
  · obtain _ | m := m
    · exact ⟨l fun _ => b, fun hs _ => by rw [Fin.prod_univ_zero, mul_one]; exact le_rfl⟩
    · refine ⟨0, fun hs _ => ?_⟩
      rw [show slicewiseDerivative (fun _ => b) hs z = 0 from
        funext fun t => fieldDerivative_const_succ b _ _, hl, zero_mul]
  · have h : slicewiseDerivative (fun _ => b) hs (z p.1) =
        slicewiseDerivative (fun _ => b) hs (z p.2) := by
      obtain _ | m := m
      · rfl
      · exact funext fun t => (fieldDerivative_const_succ b _ _).trans
          (fieldDerivative_const_succ b _ _).symm
    rw [h, sub_self, hl]
    exact mul_nonneg hε.le (Finset.prod_nonneg fun i _ => hσ i _)

end Constant

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The components `*dξ` of the exact two-form `dξ`. -/
def exactForm (ξ : Y → Fin 3 → ℝ) : Y → Fin 3 → ℝ := fun y k => frameCurl he (fun i z => ξ z i) k y

/-- The constant perturbation by `*dξ`. -/
def exactPerturbation (ξ : Y → Fin 3 → ℝ) : MonopoleFloer.Field Y → MonopoleFloer.Field Y :=
  fun _ => (exactForm he ξ, 0)

variable {he} [T2Space Y] [CompactSpace Y] {ξ : Y → Fin 3 → ℝ}
  (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
include hξ

omit [T2Space Y] [CompactSpace Y] in
theorem contMDiff_exactForm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (exactForm he ξ) :=
  contMDiff_frameCurl_pi he hξ

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The one-form `*dξ` is orthogonal to the logarithmic derivatives of gauge transformations. -/
theorem integral_exactForm_mul_eq_zero {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    ∫ y, ∑ k, exactForm he ξ y k * ((g y)⁻¹ * frameDeriv e k g y).im ∂frameVolume e = 0 := by
  have hinv (y : Y) : (g y)⁻¹ = conj (g y) :=
    inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num)
  simp only [hinv]
  refine integral_sum_frameCurl_mul_eq_zero he hξ (b := fun y k =>
    (conj (g y) * frameDeriv e k g y).im) (contMDiff_pi_space.2 fun k => ?_) fun k y => ?_
  · exact Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1))
  · rw [frameCurl, SeibergWitten.frameDeriv_im_conj_mul_frameDeriv_sub he hg.1 hg.2, sub_self]

omit [T2Space Y] in
theorem integrable_exactForm_mul {c : Y → Fin 3 → ℝ} (hc : Continuous c) :
    Integrable (fun y => ∑ k, exactForm he ξ y k * c y k) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp
    (contMDiff_exactForm hξ).continuous).mul ((continuous_apply k).comp hc))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit hξ [T2Space Y] [CompactSpace Y] in
theorem fieldInner_exactForm (x : MonopoleFloer.Field Y) : fieldInner e (exactForm he ξ, 0) x =
    1 / 4 * ∫ y, ∑ k, exactForm he ξ y k * x.1 y k ∂frameVolume e := by
  simp [fieldInner, integral_const_mul]

/-- **Constant exact perturbations are tame.** -/
theorem isTame_exactPerturbation : IsTame he u (exactPerturbation he ξ) where
  exists_gradient := by
    refine ⟨fun x => fieldInner e (exactForm he ξ, 0) x, fun g hg x hx => ?_, fun x h hx hh => ?_⟩
    · have h1 : Continuous fun y k => ((g y)⁻¹ * frameDeriv e k g y).im :=
        continuous_pi fun k => Complex.continuous_im.comp
          ((hg.1.continuous.inv₀ fun y h => by simpa [h] using hg.2 y).mul
            (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1).continuous)
      have h2 (y : Y) : ∑ k, exactForm he ξ y k * (gaugeField he u g x).1 y k =
          ∑ k, exactForm he ξ y k * x.1 y k -
            2 * ∑ k, exactForm he ξ y k * ((g y)⁻¹ * frameDeriv e k g y).im := by
        simp only [gaugeField, Fin.sum_univ_three]
        ring
      simp only [fieldInner_exactForm, h2]
      rw [integral_sub (integrable_exactForm_mul hξ hx.1.continuous)
        ((integrable_exactForm_mul hξ h1).const_mul 2), integral_const_mul,
        integral_exactForm_mul_eq_zero hξ hg, mul_zero, sub_zero]
    · have h1 (s : ℝ) : fieldInner e (exactForm he ξ, 0) (x + s • h) =
          fieldInner e (exactForm he ξ, 0) x + s * fieldInner e (exactForm he ξ, 0) h := by
        have h2 (y : Y) : ∑ k, exactForm he ξ y k * (x + s • h).1 y k =
            ∑ k, exactForm he ξ y k * x.1 y k + s * ∑ k, exactForm he ξ y k * h.1 y k := by
          simp only [Fin.sum_univ_three, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        simp only [fieldInner_exactForm, h2]
        rw [integral_add (integrable_exactForm_mul hξ hx.1.continuous)
          ((integrable_exactForm_mul hξ hh.1.continuous).const_mul s), integral_const_mul]
        ring
      simp only [h1]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (one_mul _)
  smooth := fun n z _ => ⟨(contMDiff_exactForm hξ).comp contMDiff_snd, contMDiff_const⟩
  smooth_sobolev := fun k _ m => extendsContinuously_const_map _ _
    (fun _ _ => Real.sqrt_nonneg _) (pathNormNat_zero_right _)
  continuous_sobolev := fun j _ => extendsContinuously_const_map _ _
    (fun _ _ => Real.sqrt_nonneg _) (pathNormNat_zero_right _)
  derivative_sobolev := fun k _ j _ m => extendsContinuously_const_map _ _
    (Fin.cases (fun _ => Real.sqrt_nonneg _) fun _ _ => Real.sqrt_nonneg _)
    (pathNormNat_zero_right _)
  derivative_sobolev_dual := fun k _ j _ m => extendsContinuously_const_map _ _
    (Fin.cases (dualPathNorm_nonneg _) fun _ _ => Real.sqrt_nonneg _) (dualPathNorm_zero_right _)
  linear_bound := ⟨fieldNorm e 0 (exactForm he ξ, 0), fun x _ =>
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩
  covariant_bound := fun c₀ a₀ _ _ =>
    ⟨fun _ => √(covariantNormSq he u 0 0 fun _ => (exactForm he ξ, 0)), fun c z _ _ => le_of_eq (by
      simp [exactPerturbation, covariantNormSq, SeibergWitten.spinorDeriv,
        SeibergWitten.spinorSMul])⟩
  continuous_slice := fun x _ _ => by
    simp [exactPerturbation, fieldNorm_zero_right]
  derivative_slice := fun x _ => ⟨0, fun h _ => by
    unfold exactPerturbation
    rw [fieldDerivative_const_succ, fieldNorm_zero_right, zero_mul]⟩
  derivative_slice_continuous := fun x _ _ ε hε => Filter.Eventually.of_forall fun p h _ => by
    unfold exactPerturbation
    rw [fieldDerivative_const_succ, fieldDerivative_const_succ, sub_zero, fieldNorm_zero_right]
    exact mul_nonneg hε.le (Real.sqrt_nonneg _)

end FurtherProofs.MonopoleKnot
