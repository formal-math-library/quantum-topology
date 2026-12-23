/-
Derivatives of families of sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# Families of sections of class `L²_1`

A family of smooth sections may be differentiable with values in `L²_1` and at each point.  Then
both derivatives agree.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.jetValue_fderiv_ae_eq`: the values of the derivative.
* `FurtherProofs.InstantonKnot.MetricBundle.isJet_fderiv`: derivatives of smooth families.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {j : P → F.jets} {w : P → M → V} {s v : P}

/-- **The derivative of a family of class `L²_1`** has the derivatives at the points as its
values. -/
theorem jetValue_fderiv_ae_eq (hj : DifferentiableAt ℝ j s)
    (hw : ∀ᶠ q in 𝓝 s, F.IsJet (j q).1 (w q)) (hd : ∀ x, DifferentiableAt ℝ (fun q => w q x) s) :
    F.jetValue (fderiv ℝ j s v) =ᵐ[T.volume] fun x => fderiv ℝ (fun q => w q x) s v := by
  classical
  have h1 : HasDerivAt (fun c : ℝ => F.jetValue (j (s + c • v))) (F.jetValue (fderiv ℝ j s v)) 0 :=
    F.jetValue.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hj.hasFDerivAt.hasLineDerivAt v)
  have h2 : Tendsto (fun c : ℝ => s + c • v) (𝓝 0) (𝓝 s) :=
    (by fun_prop : Continuous fun c : ℝ => s + c • v).tendsto' 0 s (by simp)
  refine ae_eq_of_hasDerivAt h1 (ContinuousLinearMap.id ℝ V)
    (f := fun c => if F.IsJet (j (s + c • v)).1 (w (s + c • v)) then w (s + c • v) else
      F.jetValue (j (s + c • v))) (fun c => ?_) (ae_of_all _ fun x => ?_)
  · split_ifs with hc
    · exact hc.fst_ae_eq
    · exact ae_eq_refl _
  · have h4 : HasDerivAt (fun c : ℝ => w (s + c • v) x) (fderiv ℝ (fun q => w q x) s v) 0 :=
      (hd x).hasFDerivAt.hasLineDerivAt v
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [h2.eventually hw] with c hc
    rw [if_pos hc]

/-- The derivative of a family of class `L²_1` vanishes if it vanishes at each point. -/
theorem fderiv_eq_zero_of_isJet [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (hj : DifferentiableAt ℝ j s) (hw : ∀ᶠ q in 𝓝 s, F.IsJet (j q).1 (w q))
    (hd : ∀ x, DifferentiableAt ℝ (fun q => w q x) s)
    (h : ∀ x, fderiv ℝ (fun q => w q x) s v = 0) : fderiv ℝ j s v = 0 := by
  refine F.injective_jetValue (Lp.ext ?_)
  rw [map_zero]
  filter_upwards [jetValue_fderiv_ae_eq hj hw hd (v := v), Lp.coeFn_zero V 2 T.volume] with x h1 h2
  rw [h1, h2, h x, Pi.zero_apply]

/-- **The derivatives of a smooth family** of class `L²_1` are smooth sections of this class. -/
theorem isJet_fderiv [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {U : Set P}
    (hU : IsOpen U) (hs : s ∈ U) (hj : DifferentiableAt ℝ j s)
    (hw : ∀ q ∈ U, F.IsJet (j q).1 (w q)) (hf : F.IsSmoothFamily U w) (v : P) :
    F.IsJet (fderiv ℝ j s v).1 fun x => fderiv ℝ (fun q => w q x) s v := by
  have h1 := (hf.fderiv hU v).isSmooth hs
  have h2 := jetValue_fderiv_ae_eq hj (Filter.mem_of_superset (hU.mem_nhds hs) hw)
    (fun x => ((hf.contDiffOn x).contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)) (v := v)
  exact ⟨h1, h2, ((F.isLocalJet_jet (fderiv ℝ j s v)).congr h2 (ae_eq_refl _)).ae_eq h1.isLocalJet⟩

end FurtherProofs.InstantonKnot.MetricBundle
