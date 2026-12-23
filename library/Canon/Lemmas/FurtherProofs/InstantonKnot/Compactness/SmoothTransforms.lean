/-
Solutions which converge have transforms which converge with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Loud
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.SmoothSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Nearby

/-!
# Transforms which converge with all derivatives

Connections solve the perturbed equation of anti-self-duality on larger and larger sets, up to an
error which tends to zero, and they converge to a solution in `L²` and in `L⁴`.  Then they have
transforms which converge to it with all derivatives on compact sets.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.IsSliceBound.exists_isSmoothLimit`: the transforms.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace IsExhaustion formBracket selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {B : M → FormSpace}

/-- The equation for the sum of a solution and a form in its slice. -/
theorem deformation_eq_of_equation (hB : F.IsSolution P.toFun B) {b : M → FormSpace}
    (hb : F.IsConnection b) {x : M} (h0 : F.deformation B b x 0 = 0)
    (h : P.equation (B + b) x = 0) : F.deformation B b x +
      (1 / 2 : ℝ) • formBracket (b x) (b x) + P.toFun (B + b) x = P.toFun B x := by
  have h1 : selfDualForm (F.selfDualCurvature (B + b)) x = selfDualForm (F.selfDualCurvature B) x +
      (F.deformation B b x + (1 / 2 : ℝ) • formBracket (b x) (b x)) := by
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [h0, selfDualForm, PropertyP.formBracket_apply_zero, Ring.lie_def]
    · exact (F.selfDualCurvature_add (hB.1.1.isDiffAt x) (hb.1.isDiffAt x) i).trans
        (add_assoc _ _ _)
  have h2 : selfDualForm (F.selfDualCurvature B) x + P.toFun B x = 0 :=
    congrFun (isSolution_iff.1 hB).2 x
  have h3 : selfDualForm (F.selfDualCurvature (B + b)) x + P.toFun (B + b) x = 0 := h
  rw [h1] at h3
  have h4 := h3.trans h2.symm
  rw [add_assoc] at h4
  exact add_left_cancel h4

variable [SigmaCompactSpace M] [T2Space M] {K : ℝ≥0} {ι : Type*} {l : Filter ι}
  {A : ι → M → FormSpace}

/-- **Solutions which converge** in `L²` and in `L⁴` have transforms which converge with all
derivatives. -/
theorem IsSliceBound.exists_isSmoothLimit (h : P.IsSliceBound B K) (hE : finrank ℝ E = 4)
    {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hB : F.IsSolution P.toFun B) {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop)
    (hA : ∀ i, F.IsConnection (A i))
    (hAB : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), Tendsto (fun i => eLpNorm (A i - B) p T.volume) l (𝓝 0))
    (h0 : Tendsto (fun i => eLpNorm (P.equation (A i)) 2 T.volume) l (𝓝 0))
    (heq : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, P.equation (A i) x = 0) :
    ∃ g : ι → M → ℍ[ℝ], (∀ i, g i ∈ F.gaugeGroup) ∧
      F.forms.IsSmoothLimit l (fun i => F.gaugeTransform (g i) (A i)) B := by
  have hB0 := (isSolution_iff.1 hB).2
  have key (m : ℕ) : ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup,
      (∀ x, F.deformation B (F.gaugeTransform g (A i) - B) x 0 = 0) ∧
        eLpNorm (F.gaugeTransform g (A i) - B) 4 T.volume ≤ ENNReal.ofReal (1 / (m + 1)) := by
    set η : ℝ≥0 := 1 / ((K + 1) * (m + 1))
    have hη : 0 < η := by positivity
    have hs : 0 < (sliceRadius K η : ℝ≥0∞) := ENNReal.coe_pos.2 (sliceRadius_pos K hη)
    filter_upwards [(hAB 2 (by simp)).eventually_le_const hs,
      (hAB 4 (by simp)).eventually_le_const hs, h0.eventually_le_const hs] with i h2 h4 h0
    obtain ⟨J, w, hJ, hw, ⟨g, hg, hgw⟩, hc⟩ := h.exists_isGaugeEquivalent hE hχ hτ hB.1 (hA i) hη
      (by simp [hB0]) h0 h2 h4
    have h5 : F.gaugeTransform g (A i) - B = fun x => toForm (w x) := by
      rw [hgw]
      exact add_sub_cancel_left _ _
    refine ⟨g, hg, ?_, ?_⟩
    · rw [h5]
      exact (F.isCoclosed_iff hB.1 (QuaternionBundle.isConnection_toForm hw.isSmooth)).1 hc
    · rw [h5]
      have h6 : eLpNorm (fun x => toForm (w x)) 4 T.volume =
          eLpNorm (F.imaginaryForms.jetValue J) 4 T.volume := by
        refine eLpNorm_congr_norm_ae ?_
        filter_upwards [hw.fst_ae_eq] with x hx
        exact (toForm.norm_map _).trans (congrArg norm hx.symm)
      rw [h6]
      refine (h.isEmbedded J).trans ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hJ K.coe_nonneg).trans ?_)
      have hK := K.coe_nonneg
      push_cast [η]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  obtain ⟨m, hm, hmP⟩ := exists_tendsto_forall hρ key
  classical
  let g (i : ι) : M → ℍ[ℝ] := if hi : ∃ g ∈ F.gaugeGroup,
      (∀ x, F.deformation B (F.gaugeTransform g (A i) - B) x 0 = 0) ∧
        eLpNorm (F.gaugeTransform g (A i) - B) 4 T.volume ≤ ENNReal.ofReal (1 / (m i + 1)) then
    hi.choose else 1
  have hg (i : ι) : g i ∈ F.gaugeGroup := by
    unfold g
    split_ifs with hi
    exacts [hi.choose_spec.1, one_mem _]
  have hb (i : ι) : F.IsConnection (F.gaugeTransform (g i) (A i) - B) :=
    ((hA i).gaugeTransform (hg i)).sub hB.1
  have hgm : ∀ᶠ i in l, (∀ x, F.deformation B (F.gaugeTransform (g i) (A i) - B) x 0 = 0) ∧
      eLpNorm (F.gaugeTransform (g i) (A i) - B) 4 T.volume ≤ ENNReal.ofReal (1 / (m i + 1)) :=
    hmP.mono fun i hi => by
      simp only [g, dif_pos hi.2]
      exact hi.2.choose_spec.2
  refine ⟨g, hg, fun K hK n ε hε => ?_⟩
  have h1 := isSmoothLimit_zero (P := P) (l := l) hE hB.1 (P.isSmooth hB.1) hb ?_ (fun K hK => ?_)
    K hK n ε hε
  · simpa only [sub_zero] using h1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun i => ENNReal.ofReal (1 / (m i + 1))) ?_ (.of_forall fun _ => zero_le)
      (hgm.mono fun i hi => hi.2)
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
  · filter_upwards [hgm, heq K hK] with i h2 h3 x hx
    refine deformation_eq_of_equation hB (hb i) (h2.1 x) ?_
    rw [add_sub_cancel]
    refine norm_eq_zero.1 ?_
    rw [P.norm_equation_gaugeTransform (hA i) (hg i), h3 x hx, norm_zero]

end FurtherProofs.InstantonKnot.Perturbation
