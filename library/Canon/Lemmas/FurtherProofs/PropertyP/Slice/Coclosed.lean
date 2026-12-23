/-
Coclosed forms on twisted framed manifolds, and cut-offs with small derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed.Basic

/-!
# Coclosed forms

A form `k` is in the slice through the connection `A` if `d_A^* k = 0`, in the weak sense: it is
orthogonal to the covariant derivatives of the twisted test functions.  On a manifold with cut-offs
of small derivatives in `L²`, for example one with cylindrical ends, it is orthogonal to the
derivatives of all bounded twisted functions whose derivative is square integrable, and estimates
for test functions hold for these functions.

## Main definitions

* `FurtherProofs.PropertyP.IsCoclosed e q A k`: the equation `d_A^* k = 0`.
* `FurtherProofs.PropertyP.IsBoundedSection e q A f`: bounded twisted functions with square
  integrable derivative.
* `FurtherProofs.PropertyP.IsSlowCutoff e G χ`: invariant cut-offs with small derivatives.

## Main results

* `FurtherProofs.PropertyP.IsSlowCutoff.integral_inner_eq_zero`,
  `FurtherProofs.PropertyP.IsSlowCutoff.eLpNorm_le`: bounded functions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [Group G] [MulAction G M] in
/-- The covariant derivative of the product with a real function. -/
theorem covForm_fun_smul {w : M → ℝ} {f : M → ℍ[ℝ]} {x : M} (hw : MDifferentiableAt I 𝓘(ℝ) w x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (A : Fin 4 → M → ℍ[ℝ]) :
    covForm e A (fun y => w y • f y) x =
      w x • covForm e A f x + WithLp.toLp 2 fun i => frameDeriv e i w x • f x := by
  ext i : 1
  simp only [covForm_apply, frameDeriv_fun_smul e i hw hf, PiLp.add_apply,
    PiLp.smul_apply, smul_add, Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc]
  abel

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [IsManifold I ∞ M]

/-- The form `k` is in the slice through `A`: it solves the equation `d_A^* k = 0` weakly. -/
def IsCoclosed (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A : Fin 4 → M → ℍ[ℝ])
    (k : M → FormSpace) : Prop :=
  ∀ f, IsTwistedTest I q f → ∫ x, ⟪k x, covForm e A f x⟫ ∂frameVolume e = 0

/-- The twisted functions with imaginary values, bounded by one, whose covariant derivative is
square integrable. -/
structure IsBoundedSection (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ])
    (A : Fin 4 → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f
  norm_le_one (x : M) : ‖f x‖ ≤ 1
  re_eq_zero (x : M) : (f x).re = 0
  isTwisted : IsTwisted q f
  memLp : MemLp (covForm e A f) 2 (frameVolume e)

namespace IsSlowCutoff

variable {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {A : Fin 4 → M → ℍ[ℝ]} {f : M → ℍ[ℝ]}
  (hf : IsBoundedSection e q A f)

include hχ hf

/-- The cut-offs of a bounded section are test functions. -/
theorem isTwistedTest (n : ℕ) : IsTwistedTest I q fun x => χ n x • f x :=
  ⟨(hχ.contMDiff n).smul hf.contMDiff, (hχ.hasCompactSupport n).smul_right, fun x => by
    simp [hf.re_eq_zero x], hf.isTwisted.smul (hχ.smul n)⟩

/-- **The derivatives of the cut-offs converge.** -/
theorem convergesInMean (he : IsLocalFrameOn I E ∞ e univ) : ConvergesInMean 2 (frameVolume e)
    (fun n => covForm e A fun x => χ n x • f x) (covForm e A f) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : ConvergesInMean 2 (frameVolume e)
      (fun n x => (χ n x • ContinuousLinearMap.id ℝ FormSpace) (covForm e A f x)) (covForm e A f) :=
    convergesInMean_clm_apply ENNReal.ofNat_ne_top (C := 1)
      (fun n => (hχ.contMDiff n).continuous.aestronglyMeasurable.smul_const _)
      (fun n => ae_of_all _ fun x => by
        rw [norm_smul]
        exact mul_le_one₀ (hχ.abs_le_one n x) (norm_nonneg _) ContinuousLinearMap.norm_id_le)
      (.const hf.memLp) (ae_of_all _ fun x => by
        simpa using (hχ.tendsto x).smul_const (covForm e A f x))
  have hdc : ∀ n i, Continuous (frameDeriv e i (χ n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
      (hχ.contMDiff n) (by simp)
  have h2 : ∀ i, ConvergesInMean 2 (frameVolume e) (fun n x => frameDeriv e i (χ n) x • f x)
      fun _ => 0 := fun i => by
    refine ⟨fun n => ((hdc n i).smul hf.contMDiff.continuous).memLp_of_hasCompactSupport
      (hasCompactSupport_frameDeriv e i (hχ.hasCompactSupport n)).smul_right, MemLp.zero, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hχ.tendsto_deriv i)
      (fun _ => zero_le) fun n => eLpNorm_mono fun x => ?_
    simp only [Pi.sub_apply, sub_zero, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf.norm_le_one x)
  refine (h1.add (convergesInMean_toLp h2)).congr (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · rw [covForm_fun_smul ((hχ.contMDiff n).mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp))]
    rfl
  · exact add_zero _

/-- **Coclosed forms are orthogonal to the derivatives of bounded sections.** -/
theorem integral_inner_eq_zero (he : IsLocalFrameOn I E ∞ e univ) {k : M → FormSpace}
    (hk : IsCoclosed e q A k) (hk2 : MemLp k 2 (frameVolume e)) :
    ∫ x, ⟪k x, covForm e A f x⟫ ∂frameVolume e = 0 := by
  refine tendsto_nhds_unique ((ConvergesInMean.const hk2).tendsto_integral_inner
    (hχ.convergesInMean hf he)).2.2 ?_
  exact tendsto_const_nhds.congr fun n => (hk _ (isTwistedTest hχ hf n)).symm

/-- **Estimates for test functions hold for bounded sections.** -/
theorem eLpNorm_le (he : IsLocalFrameOn I E ∞ e univ) {p : ℝ≥0∞} {C : ℝ≥0}
    (hC : ∀ h, IsTwistedTest I q h →
      eLpNorm h p (frameVolume e) ≤ C * eLpNorm (covForm e A h) 2 (frameVolume e)) :
    eLpNorm f p (frameVolume e) ≤ C * eLpNorm (covForm e A f) 2 (frameVolume e) := by
  obtain ⟨h1, -, h2⟩ := hχ.convergesInMean hf he
  have hlim := ENNReal.Tendsto.const_mul (h2.const_add (eLpNorm (covForm e A f) 2 (frameVolume e)))
    (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [add_zero] at hlim
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n =>
    (isTwistedTest hχ hf n).contMDiff.continuous.aestronglyMeasurable) f
      (ae_of_all _ fun x => ?_)).trans ((liminf_le_liminf (Eventually.of_forall fun n =>
        (hC _ (isTwistedTest hχ hf n)).trans ?_)).trans hlim.liminf_eq.le)
  · simpa using (hχ.tendsto x).smul_const (f x)
  · have h3 := eLpNorm_add_le hf.memLp.1 ((h1 n).sub hf.memLp).1 one_le_two
    rw [add_sub_cancel] at h3
    exact mul_le_mul' le_rfl h3

end IsSlowCutoff

end FurtherProofs.PropertyP
