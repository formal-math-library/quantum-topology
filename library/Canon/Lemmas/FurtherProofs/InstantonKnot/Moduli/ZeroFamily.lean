/-
Smooth families of small solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MeanFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.NearSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceZero

/-!
# Smooth families of small solutions

The equation near a solution, with its gauge fixing condition, is an equation between Sobolev
spaces.  A family of zeros which is smooth with values in the Sobolev space `L²_1` consists of
smooth forms, and it is smooth together with all derivatives on the manifold: the derivatives of the
members are locally bounded, and the values in `L²` are a smooth family.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.exists_isSmoothFamily_of_sliceMap`
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} {P : Perturbation F}
  {C : ℝ≥0}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem tendsto_mul_enorm_sub {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    {f : X → Y} {s : X} (hf : ContinuousAt f s) (C : ℝ≥0) :
    Tendsto (fun s' => C * ‖f s' - f s‖ₑ) (𝓝 s) (𝓝 0) := by
  have h := (hf.sub_const (f s)).enorm
  rw [sub_self, enorm_zero] at h
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := C)))

/-- **Families of small solutions** which are smooth in `L²_1` are smooth families. -/
theorem exists_isSmoothFamily_of_sliceMap (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {U : Set X} (hU : IsOpen U)
    {j : X → F.imaginaryForms.jets} (hj : ContDiffOn ℝ ∞ j U)
    (h0 : ∀ s ∈ U, P.sliceMap hA hb hC (j s) = 0) :
    ∃ w : X → M → ImaginaryForm 4, (∀ s ∈ U, F.imaginaryForms.IsJet (j s).1 (w s) ∧
      P.IsNearSolution A (P.toFun A) fun x => toForm (w s x)) ∧
        F.forms.IsSmoothFamily U fun s x => toForm (w s x) := by
  have h1 (s : X) (hs : s ∈ U) : ∃ w : M → ImaginaryForm 4, F.imaginaryForms.IsJet (j s).1 w ∧
      P.IsNearSolution A (P.toFun A) fun x => toForm (w x) := by
    obtain ⟨w, hw, h2⟩ := exists_isJet_of_sliceMap (P := P) hE hA hb hC (J := j s) (h := 0)
      MetricBundle.isSmooth_zero (by
        rw [h0 s hs]
        filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx
        rw [hx, Pi.zero_apply, map_zero, Pi.zero_apply])
    exact ⟨w, hw, QuaternionBundle.isConnection_toForm hw.isSmooth, fun x => by
      simpa using h2 x⟩
  choose! w hw using h1
  refine ⟨w, hw, MetricBundle.isSmoothFamily_of_contDiffOn_Lp F.forms hU
    (fun s hs => (hw s hs).2.isConnection.1) (fun s hs K hK m => ?_) (G := fun s =>
      toForm.toContinuousLinearMap.compLp (F.imaginaryForms.jetValue (j s))) ?_ fun s hs => ?_⟩
  · obtain ⟨ε, hε, D, hD⟩ := exists_orderSize_le_of_isNearSolution (P := P) hE hA
      (hw s hs).2.isConnection (P.isSmooth hA) m hK
    have h1 := tendsto_mul_enorm_sub (hj.continuousOn.continuousAt (hU.mem_nhds hs)) C
    refine ⟨D, ?_⟩
    filter_upwards [hU.mem_nhds hs, h1.eventually_le_const (ENNReal.coe_pos.2 hε)] with s' hs' h2
    refine hD _ (hw s' hs').2 (le_trans (le_of_eq_of_le ?_ (hC (j s' - j s))) h2)
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [(hw s hs).1.fst_ae_eq, (hw s' hs').1.fst_ae_eq,
      Lp.coeFn_sub (F.imaginaryForms.jetValue (j s')) (F.imaginaryForms.jetValue (j s))]
      with x h3 h4 h5
    have h6 : F.imaginaryForms.jetValue (j s' - j s) x = w s' x - w s x := by
      rw [map_sub, h5, Pi.sub_apply]
      exact congrArg₂ (· - ·) h4 h3
    rw [h6, Pi.sub_apply, ← map_sub, toForm.norm_map]
  · exact ((toForm.toContinuousLinearMap.compLpL 2 T.volume).comp
      F.imaginaryForms.jetValue).contDiff.comp_contDiffOn hj
  · filter_upwards [toForm.toContinuousLinearMap.coeFn_compLp (F.imaginaryForms.jetValue (j s)),
      (hw s hs).1.fst_ae_eq] with x h1 h2
    rw [h1]
    exact congrArg toForm h2

end FurtherProofs.InstantonKnot.Perturbation
