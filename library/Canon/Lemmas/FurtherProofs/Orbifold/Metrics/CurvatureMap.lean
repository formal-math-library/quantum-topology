/-
The curvature on one-forms of class `L²_1` over an orbifold.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Embedded
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CurvatureForm

/-!
# The curvature on forms of class `L²_1`

Over an orbifold the curvature of `A + a` on a compact set is a smooth map of the one-form `a` of
class `L²_1` to the square integrable functions.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_contDiff_curvature`: the smooth map.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (ImaginaryForm toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {C : ℝ≥0} {K : Set X}

/-- The bracket of quaternions. -/
private def lieL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip

/-- One component of a one-form with imaginary values. -/
private def component (i : Fin n) : ImaginaryForm n →L[ℝ] ℍ[ℝ] :=
  PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i ∘L toForm.toContinuousLinearMap

/-- **The curvature on a compact set** is a smooth map on one-forms of class `L²_1`. -/
theorem exists_contDiff_curvature (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C)
    (hK : IsCompact K) (i j : Fin n) : ∃ c : F.imaginaryForms.jets → Lp ℍ[ℝ] 2 T.volume,
      ContDiff ℝ ∞ c ∧ ∀ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm n),
        F.imaginaryForms.IsJet J.1 w → ∀ᵐ x ∂T.volume, x ∈ K →
          c J x = F.curvature (fun y => A y + toForm (w y)) i j x := by
  -- the constant part
  have h0 : MemLp (K.indicator (F.curvature A i j)) 2 T.volume := by
    rw [memLp_indicator_iff_restrict hK.measurableSet]
    have h := (isSmooth_curvatureForm hA.1).memLp_restrict 2 hK
    exact (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j ∘L PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]) i).comp_memLp' h
  -- the linear part
  let R (x : X) : ImaginaryForm n →L[ℝ] ℍ[ℝ] := K.indicator (fun x =>
    lieL (A x i) ∘L component j - lieL (A x j) ∘L component i) x
  have hR : MemLp R ∞ T.volume := by
    let L : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] ImaginaryForm n →L[ℝ] ℍ[ℝ] :=
      (ContinuousLinearMap.compL ℝ _ _ _).flip (component j) ∘L lieL ∘L
          PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i -
        (ContinuousLinearMap.compL ℝ _ _ _).flip (component i) ∘L lieL ∘L
          PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j
    rw [memLp_indicator_iff_restrict hK.measurableSet]
    exact L.comp_memLp' (hA.1.memLp_restrict ∞ hK)
  let D : F.imaginaryForms.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume :=
    (component j ∘L PiLp.proj 2 (fun _ : Fin n => ImaginaryForm n) i -
      component i ∘L PiLp.proj 2 (fun _ : Fin n => ImaginaryForm n) j).compLpL 2 T.volume ∘L
        F.imaginaryForms.jetGradient + fieldMulL T.volume R hR ∘L F.imaginaryForms.jetValue
  -- the quadratic part
  let B := MetricBundle.jetProduct hC (lieL.bilinearComp (component i) (component j))
  refine ⟨fun J => h0.toLp _ + D J + B J J, (contDiff_const.add D.contDiff).add
    (B.contDiff.clm_apply contDiff_id), fun J w hJ => ?_⟩
  have h1 (i : Fin n) (x : X) : F.forms.deriv i (fun y => toForm (w y)) x =
    toForm (F.imaginaryForms.deriv i w x) := isParallel_toForm.deriv (hJ.isSmooth.isDiffAt x) i
  have h2 := isConnection_toForm hJ.isSmooth
  set P : (PiLp 2 fun _ : Fin n => ImaginaryForm n) →L[ℝ] ℍ[ℝ] :=
    component j ∘L PiLp.proj 2 (fun _ : Fin n => ImaginaryForm n) i -
      component i ∘L PiLp.proj 2 (fun _ : Fin n => ImaginaryForm n) j
  filter_upwards [Lp.coeFn_add (h0.toLp _ + D J) (B J J), Lp.coeFn_add (h0.toLp _) (D J),
    h0.coeFn_toLp, Lp.coeFn_add (P.compLpL 2 T.volume (F.imaginaryForms.jetGradient J))
      (fieldMulL T.volume R hR (F.imaginaryForms.jetValue J)),
    P.coeFn_compLpL (F.imaginaryForms.jetGradient J),
    coeFn_fieldMulL hR (F.imaginaryForms.jetValue J), MetricBundle.coeFn_jetProduct hC
      (lieL.bilinearComp (component i) (component j)) J J, hJ.fst_ae_eq, hJ.snd_ae_eq]
    with x h3 h4 h5 h6 h7 h8 h9 h10 h11 hx
  have e1 : F.imaginaryForms.jetValue J x = w x := h10
  have e2 : F.imaginaryForms.jetGradient J x = F.imaginaryForms.gradient w x := h11
  have e3 : R x (w x) = ⁅A x i, toForm (w x) j⁆ - ⁅A x j, toForm (w x) i⁆ := by
    simp only [R, indicator_of_mem hx]
    rfl
  have e4 : P (F.imaginaryForms.gradient w x) =
      F.extDeriv (fun y => toForm (w y)) i j x := by
    rw [MetricBundle.extDeriv, h1, h1]
    rfl
  have e5 : D J x = F.covExtDeriv A (fun y => toForm (w y)) i j x := by
    refine h6.trans ?_
    rw [Pi.add_apply, h7, h8, e1, e2, e3, e4, covExtDeriv, add_sub_assoc]
  rw [h3, Pi.add_apply, h4, Pi.add_apply, h5, indicator_of_mem hx, e5, h9, e1,
    curvature_add (hA.1.isDiffAt x) (h2.1.isDiffAt x)]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle
