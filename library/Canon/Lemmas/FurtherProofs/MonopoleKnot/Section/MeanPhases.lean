/-
Means of phases of gauge transformations as characters of functions of the fields on a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceExtension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Coordinates

/-!
# Means of phases

A smoothing operator from one-forms to functions changes under gauge transformations by its value at
the form of the gauge transformation.  So the exponentials of its means are equivariant functions of
the fields, and they do not vanish.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isEquivariantFunction_exp`: the exponentials of the means
  are equivariant functions.
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The integral for a smaller measure is continuous. -/
private theorem exists_clm_integral {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] {C : ℝ≥0} (hμ : μ ≤ C • ν) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] :
    ∃ L : Lp ℝ p ν →L[ℝ] ℝ, ∀ f, L f = ∫ y, f y ∂μ := by
  have hμ' : μ.map id ≤ C • ν := by rwa [Measure.map_id]
  obtain ⟨R, hR⟩ := PropertyP.Interior.exists_compLp (p := p) aemeasurable_id hμ' ℝ
  have : p.HolderConjugate p.conjExponent := .conjExponent hp.out
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  refine ⟨((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p p.conjExponent).flip
    (Lp.const _ μ 1) ∘L R, fun f => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hR f, Lp.coeFn_const p.conjExponent μ (1 : ℝ)] with y h1 h2
  rw [h1, h2]
  exact mul_one _

variable {D : SliceDatum} {A : (D.Slice → Fin 3 → ℝ) → D.Slice → ℝ}

private instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Means of a smoothing operator** give equivariant functions without zeros. -/
theorem isEquivariantFunction_exp (hA : IsSmoothing D.frame A) {μ : Measure D.Slice}
    [IsFiniteMeasure μ] {C : ℝ≥0} (hμ : μ ≤ C • D.metric.volume) (r : ℝ) :
    D.IsEquivariantFunction
      (fun g => Complex.exp ((-2 * r * ∫ y, A (gaugeShift D.frame g) y ∂μ : ℝ) * Complex.I))
      fun x => Complex.exp ((r * ∫ y, A x.1 y ∂μ : ℝ) * Complex.I) where
  apply_gaugeField {x g} hx hg := by
    have hb := contMDiff_gaugeShift D.isLocalFrameOn hg
    have h1 : A (gaugeField D.isLocalFrameOn D.field g x).1 = fun y =>
        A x.1 y + -2 * A (gaugeShift D.frame g) y := by
      rw [← hA.map_add_smul D.isLocalFrameOn hx.1 hb]
      refine congrArg A (funext fun y => funext fun i => ?_)
      simp only [gaugeField, gaugeShift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hi {u : D.Slice → Fin 3 → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ u) :
        Integrable (A u) μ :=
      (hA.contMDiff D.isLocalFrameOn hu).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [h1, integral_add (hi hx.1) ((hi hb).const_mul _), integral_const_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  exists_contDiff := by
    obtain ⟨T, hT⟩ := exists_clm_form hA
    obtain ⟨L, hL⟩ := exists_clm_integral hμ (p := 4)
    refine ⟨fun w => Complex.exp ((2 * r * L (T w) : ℝ) * Complex.I), ?_, fun x hx w hw => ?_⟩
    · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (L ∘L T).contDiff)).mul
        contDiff_const).cexp
    · have h1 : A x.1 = fun y => 2 * A (fun y i => x.1 y i / 2) y := by
        rw [← hA.map_smul D.isLocalFrameOn (contMDiff_pi_space.2 fun i =>
          (contMDiff_pi_space.1 hx.1 i).div_const 2) 2]
        exact congrArg A (funext fun y => funext fun i => (mul_div_cancel₀ _ two_ne_zero).symm)
      refine congrArg (fun s : ℝ => Complex.exp (s * Complex.I)) ?_
      rw [h1, integral_const_mul, hL, integral_congr_ae
        (Measure.absolutelyContinuous_of_le_smul hμ (hT x hx w hw)), mul_left_comm, mul_assoc]
  contDiff {k z} hz := by
    have h1 : ContDiff ℝ ∞ fun t => ∫ y, A (z t).1 y ∂μ := by
      have h2 := ParametricManifoldIntegral.contDiffOn_integral (μ := μ) isOpen_univ
        (continuous_const (y := (1 : ℝ)))
        (hA.isSmoothFunctionFamily D.isLocalFrameOn (u := fun t => (z t).1) hz.1).contMDiffOn
      simpa using contDiffOn_univ.1 h2
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h1)).mul contDiff_const).cexp

end FurtherProofs.MonopoleKnot.SliceDatum
