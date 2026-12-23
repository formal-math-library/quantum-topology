/-
The operators of Cauchy-Riemann type on functions of class L²_1 on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends
import Canon.Lemmas.FloerApplications.Taubes.Surface.Leibniz
import Canon.Lemmas.FloerApplications.Taubes.Surface.Potentials
import Canon.Lemmas.FloerApplications.Taubes.Surface.SobolevSpaces
import Canon.Lemmas.Manifold.Divergence.CompactSupport

/-!
# Operators on functions of class `L²_1` on a punctured surface

On smooth functions the operator `f ↦ df(X) + i df(iX) + T f` from `L²_1` to `L²` is the pointwise
one.  Its principal part and `f ↦ df(X) - i df(iX)` have the same norm, because `df̄ ∧ df` is exact.
Potentials which converge at the punctures are bounded, so they have such an operator.

## Main results

* `FarFloer.Taubes.surfaceMap_ae_eq`: the operator on smooth functions.
* `FarFloer.Taubes.norm_dbar_eq_norm_del`: the two halves of the derivative have the same norm.
* `FarFloer.Taubes.IsSurfacePotential.memLp`: potentials are bounded.
-/

universe u

open Complex EmbeddedContact Filter Set Manifold MeasureTheory TopologicalSpace
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology ENNReal InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ}

/-- Derivatives along the frame. -/
theorem frameDeriv_surfaceFrame [T1Space v.Domain] {z : surface v}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (i : Fin 2) :
    frameDeriv (surfaceFrame X) i (fun z : surface v => f z) z =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (![1, I] i * X z) := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) z hf
    ((contMDiff_subtype_val (n := 1) (I := 𝓘(ℝ, ℂ)) z).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val] at h
  exact DFunLike.congr_fun (h.trans (ContinuousLinearMap.comp_id _)) _

/-- The operator by derivatives along the frame. -/
theorem surfaceOperator_eq_frameDeriv [T1Space v.Domain] {z : surface v}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : surface v => f z) z) :
    surfaceOperator v X T f z = frameDeriv (surfaceFrame X) 0 (fun z : surface v => f z) z +
      I * frameDeriv (surfaceFrame X) 1 (fun z : surface v => f z) z + T z (f z) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (contMDiffAt_subtype_iff.1 hf).mdifferentiableAt (by simp)
  rw [surfaceOperator_eq z.2 h1.hasMFDerivAt, frameDeriv_surfaceFrame h1,
    frameDeriv_surfaceFrame h1]
  simp

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- **The operator on smooth functions.** -/
theorem surfaceMap_ae_eq (hT : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hX).volume)
    {K : SobolevField hX}
    (hf : (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet K.1 fun z => f z) :
    surfaceMap hX hT K =ᵐ[(surfaceMetric hX).volume] fun z => surfaceOperator v X T f z := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have h0 : surfaceMap hX hT K = _ := F.diracOperator_eq_add K
  rw [h0]
  filter_upwards [hf.coeFn_diracOperator ![.id ℝ ℂ, mulI], coeFn_fieldMulL hT (F.jetValue K),
    hf.fst_ae_eq, Lp.coeFn_add (F.diracOperator ![.id ℝ ℂ, mulI] 0 K)
      (fieldMulL _ (fun z : surface v => T z) hT (F.jetValue K))] with z h1 h2 h3 h4
  have h5 : F.jetValue K z = f z := h3
  rw [h4, Pi.add_apply, h1, h2, h5, Fin.sum_univ_two, MetricBundle.deriv_trivial,
    MetricBundle.deriv_trivial,
    surfaceOperator_eq_frameDeriv (MetricBundle.isSmooth_trivial.1 hf.isSmooth z)]
  rfl

/-- **The two halves of the derivative have the same norm.** -/
theorem norm_dbar_eq_norm_del (K : SobolevField hX) :
    ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 K‖ =
      ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator ![.id ℝ ℂ, -mulI] 0 K‖ := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  refine MetricBundle.jets_induction (P := fun K => ‖F.diracOperator ![.id ℝ ℂ, mulI] 0 K‖ =
    ‖F.diracOperator ![.id ℝ ℂ, -mulI] 0 K‖)
    (isClosed_eq (F.diracOperator _ 0).continuous.norm (F.diracOperator _ 0).continuous.norm)
    (fun J w hw hJ => ?_) K
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w := MetricBundle.isSmooth_trivial.1 hJ.isSmooth
  have h1 := (integral_const_mul (-4) _).trans (mul_eq_zero_of_right (-4)
    (integral_frameDeriv_mul_sub (isLocalFrameOn_surfaceFrame hX) (u := fun z => (w z).re)
      (w := fun z => (w z).im) (reCLM.contMDiff.comp hs) (imCLM.contMDiff.comp hs)
      (hw.comp_left (g := re) rfl)))
  rw [← real_inner_add_sub_eq_zero_iff, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) h1
  filter_upwards [hJ.coeFn_diracOperator ![.id ℝ ℂ, mulI],
    hJ.coeFn_diracOperator ![.id ℝ ℂ, -mulI],
    Lp.coeFn_add (F.diracOperator ![.id ℝ ℂ, mulI] 0 J) (F.diracOperator ![.id ℝ ℂ, -mulI] 0 J),
    Lp.coeFn_sub (F.diracOperator ![.id ℝ ℂ, mulI] 0 J) (F.diracOperator ![.id ℝ ℂ, -mulI] 0 J)]
    with z h2 h3 h4 h5
  have h6 := (hs z).mdifferentiableAt (by simp)
  have h7 (i : Fin 2) : frameDeriv (surfaceFrame X) i (fun z => (w z).re) z =
      (frameDeriv (surfaceFrame X) i w z).re := frameDeriv_clm_apply (surfaceFrame X) i reCLM h6
  have h8 (i : Fin 2) : frameDeriv (surfaceFrame X) i (fun z => (w z).im) z =
      (frameDeriv (surfaceFrame X) i w z).im := frameDeriv_clm_apply (surfaceFrame X) i imCLM h6
  have h9 (i : Fin 2) : F.deriv i w z = frameDeriv (surfaceFrame X) i w z :=
    MetricBundle.deriv_trivial i w z
  have h10 (p : ℂ) : mulI p = I * p := rfl
  rw [h4, h5, Pi.add_apply, Pi.sub_apply, h2, h3]
  simp only [Fin.sum_univ_two, h7, h8, h9, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.id_apply, neg_apply, h10, Complex.inner]
  simp
  ring

/-- **Potentials are bounded.** -/
theorem IsSurfacePotential.memLp [CompactSpace v.Domain] (hT : IsSurfacePotential v σ l T A) :
    MemLp (fun z : surface v => T z) ∞ (surfaceMetric hX).volume := by
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  have h1 : Continuous fun z : surface v => T z :=
    hT.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  exact memLp_top_of_bound h1.aestronglyMeasurable C (ae_of_all _ fun z => hC z)

end FarFloer.Taubes
