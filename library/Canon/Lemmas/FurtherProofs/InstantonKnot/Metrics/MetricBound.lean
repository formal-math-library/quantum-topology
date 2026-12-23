/-
All constants of the estimates near a connection for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Slice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SobolevGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Constants of the estimates for another metric

The estimates near a connection for another metric use the constants of a slice, a gap, the
inequality of Sobolev and the comparison of the two metrics.  On a manifold with cylindrical ends
one constant serves all metrics of a family near a given one.  With this constant the gauge can be
fixed near the connection.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsMetricBound G A C`: the constant.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_eventually_isMetricBound`: the metrics of a family.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsMetricBound.exists_isGaugeEquivalent`:
  approximate solutions near the connection.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {G : T.Stretch}
  {A B : M → FormSpace} {C D : ℝ≥0}

namespace QuaternionBundle

/-- The constant `C` bounds all constants of the estimates near the connection `A` for the metric
`G`. -/
structure IsMetricBound (F : QuaternionBundle T) (G : T.Stretch) (A : M → FormSpace) (C : ℝ≥0) :
    Prop where
  isSliceBound : (F.stretch G).IsSliceBound (G.components A) C
  hasGap : (F.stretch G).HasGap (G.components A) C
  isSobolevPiece : IsSobolevPiece I (T.stretch G).frame univ C
  isJetField : MetricBundle.IsJetField F.forms (F.stretch G).forms (G.componentMap ℍ[ℝ]) C
  isJetField_inv : MetricBundle.IsJetField (F.stretch G).forms F.forms (G.inv.componentMap ℍ[ℝ]) C

/-- Gaps for two metrics. -/
private theorem HasGap.stretch (h : F.HasGap A C)
    (hY : MetricBundle.IsJetField F.forms (F.stretch G).forms (G.componentMap ℍ[ℝ]) D)
    (hZ : MetricBundle.IsJetField (F.stretch G).forms F.forms (G.inv.componentMap ℍ[ℝ]) D) :
    (F.stretch G).HasGap (G.components A) (D * (C * (D * D))) := fun φ hφ => by
  refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le one_le_two _).trans
    ((mul_le_mul_right ((h φ ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩).trans
      (mul_le_mul_right (eLpNorm_covForm_le_of_stretch hZ φ) _)) _).trans_eq ?_)
  push_cast
  ring

theorem IsMetricBound.mono (h : F.IsMetricBound G A C) (hC : C ≤ D) : F.IsMetricBound G A D where
  isSliceBound := h.isSliceBound.mono hC
  hasGap := h.hasGap.mono hC
  isSobolevPiece := h.isSobolevPiece.mono subset_rfl hC
  isJetField := h.isJetField.mono hC
  isJetField_inv := h.isJetField_inv.mono hC

end QuaternionBundle

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε) {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Zero Φ]
  {P : Family F Λ} {c : Λ → (M → FormSpace) → Φ}
include W

/-- **The constants near a solution** with a gap, for the metrics of a family near its parameter. -/
theorem Family.exists_eventually_isMetricBound {z : Λ × (M → FormSpace)}
    (hz : (P.problem c).IsSolution z) (hC : F.HasGap z.2 C) :
    ∃ D, ∀ᶠ l in 𝓝 z.1, F.IsMetricBound (P.metric l) z.2 D := by
  have hτ := W.isEndSystem
  have hG := P.isSmoothFamily_metric
  have hK := P.isCompact_core
  have h1 (l : Λ) (x : M) (hx : x ∉ P.core) : (P.metric l).toFun x = 1 := P.metric_eq_one l hx
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ
  obtain ⟨R, hR⟩ := hτ.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation z.1
  have hL (x : M) : ‖F.theory.equation (P.metric z.1) z.2 x‖ ≤ Q.bound := by
    have h2 : F.theory.equation (P.metric z.1) z.2 x = -Q.toFun z.2 x := by
      rw [hQ]
      exact eq_neg_of_add_eq_zero_left (congrFun hz.equation_eq_zero x)
    rw [h2, norm_neg]
    exact NNReal.coe_le_coe.2 (enorm_le_coe.1 (Q.enorm_le x hz.isField.1))
  obtain ⟨C₁, hC₁⟩ := QuaternionBundle.exists_isSliceBound hK (h1 z.1) hz.isField hR
    (F.imaginaryForms.isEmbedded hS) hC hL
  obtain ⟨C₂, hC₂⟩ := hC₁.exists_eventually_stretch hG hK h1 z.1 hz.isField.1
  obtain ⟨C₃, hC₃⟩ := hS.exists_stretch hG hK h1 z.1
  obtain ⟨B, hB⟩ := MetricBundle.exists_eventually_isJetField_forms hG hK h1 z.1 F.toMetricBundle
  obtain ⟨D, d1, d2, d3, d4⟩ : ∃ D, C₂ ≤ D ∧ C₃ ≤ D ∧ B ≤ D ∧ B * (C * (B * B)) ≤ D :=
    ⟨max (max C₂ C₃) (max B (B * (C * (B * B)))), by simp⟩
  exact ⟨D, (hC₂.and (hC₃.and hB)).mono fun l ⟨h2, h3, h4, h5⟩ => ⟨h2.mono d1,
    (hC.stretch h4 h5).mono d4, h3.mono subset_rfl d2, h4.mono d3, h5.mono d3⟩⟩

end Family

namespace QuaternionBundle

omit [SigmaCompactSpace M] in
/-- The embedding in `L⁴`. -/
theorem IsMetricBound.isEmbedded (h : F.IsMetricBound G A C) :
    F.imaginaryForms.IsEmbedded (C * (C * ((C + 1) * (4 * C ^ 2)))) :=
  (h.isJetField_inv.imaginaryForms (F := F.stretch G) (F' := F) G.inv.toForm_formMap).isEmbedded
    (h.isJetField.imaginaryForms (F := F) (F' := F.stretch G) G.toForm_formMap)
      G.formMap_formMap_inv G.formMap_inv_formMap
        ((F.stretch G).imaginaryForms.isEmbedded h.isSobolevPiece)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
/-- **The covariant derivative bounds test sections in `L⁴`.** -/
theorem IsMetricBound.eLpNorm_four_le (h : F.IsMetricBound G A C) (hA : F.IsConnection A)
    {φ : M → ℍ[ℝ]} (hφ : F.IsTest φ) : eLpNorm φ 4 T.volume ≤
      (C * ((C + 1) * (C ^ 2 + 1) * (C * C)) : ℝ≥0) * eLpNorm (F.covForm A φ) 2 T.volume := by
  have h1 := h.hasGap.eLpNorm_four_le h.isSobolevPiece ((F.isConnection_components G).2 hA).2
    (φ := φ) ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩
  rw [covForm_components] at h1
  refine (PropertyP.eLpNorm_le_mul_of_le_smul h.isJetField_inv.volume_le h.isJetField_inv.one_le
    (by norm_num) _).trans ((mul_le_mul_right (h1.trans (mul_le_mul_right
      (eLpNorm_components_le h.isJetField _ one_le_two) _)) _).trans_eq ?_)
  push_cast
  ring

/-- The radius in which forms in the slice for another metric are unique, if `C` bounds the
constants for this metric. -/
def sliceUniqueRadius (C : ℝ≥0) : ℝ≥0 :=
  uniqueRadius C (C * ((C + 1) * (C ^ 2 + 1) * (C * C))) (C * (C * ((C + 1) * (4 * C ^ 2))))

theorem sliceUniqueRadius_pos (C : ℝ≥0) : 0 < sliceUniqueRadius C := uniqueRadius_pos _ _ _

/-- **Small forms in the slice for another metric** are determined by the class of the sum. -/
theorem IsMetricBound.eq_of_isGaugeEquivalent (h : F.IsMetricBound G A C) {K : Set M}
    (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)
    (hA : F.IsConnection A) {J J' : F.imaginaryForms.jets} {w w' : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsJet J.1 w) (hw' : F.imaginaryForms.IsJet J'.1 w')
    (hJ : ‖J‖ ≤ sliceUniqueRadius C) (hJ' : ‖J'‖ ≤ sliceUniqueRadius C)
    (h2 : F.theory.fixing G A (fun x => toForm (w x)) = 0)
    (h3 : F.theory.fixing G A (fun x => toForm (w' x)) = 0)
    (h4 : F.IsGaugeEquivalent (A + fun x => toForm (w x)) (A + fun x => toForm (w' x))) :
    J = J' :=
  eq_of_isJet_of_stretch hK h1 h.isJetField h.isJetField_inv hχ (fun _ => h.eLpNorm_four_le hA)
    h.isEmbedded hA hw hw' hJ hJ' h2 h3 h4

/-- The radius in which the gauge can be fixed with a form of size `η`, if `C` bounds the constants
for the metric and `L` those of the perturbation. -/
def metricRadius (C L η : ℝ≥0) : ℝ≥0 :=
  sliceRadius (max C (C * (L * (C * C)))) (η / (4 * C ^ 2)) / (C * C)

theorem metricRadius_pos {L η : ℝ≥0} (hC : 0 < C) (hη : 0 < η) : 0 < metricRadius C L η :=
  div_pos (sliceRadius_pos _ (by positivity)) (by positivity)

/-- **Approximate solutions near a connection** for another metric are carried by gauge
transformations to the sum of it and a small form in the slice for this metric. -/
theorem IsMetricBound.exists_isGaugeEquivalent (h : F.IsMetricBound G A C) {K : Set M}
    (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1) {Q : Perturbation F} {L : ℝ≥0}
    (hQ : Q.IntertwinesUpTo L) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ}
    (hτ : IsExhaustion T.frame τ) (hA : F.IsConnection A) (hB : F.IsConnection B) {η r : ℝ≥0}
    (hη : 0 < η) (hr : r ≤ metricRadius C L η)
    (hQA : eLpNorm (fun x => F.theory.equation G A x + Q.toFun A x) 2 T.volume ≤ r)
    (hQB : eLpNorm (fun x => F.theory.equation G B x + Q.toFun B x) 2 T.volume ≤ r)
    (h2 : eLpNorm (B - A) 2 T.volume ≤ r) (h4 : eLpNorm (B - A) 4 T.volume ≤ r) :
    ∃ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), ‖J‖ ≤ η ∧
      F.imaginaryForms.IsJet J.1 w ∧ F.IsGaugeEquivalent B (A + fun x => toForm (w x)) ∧
        F.theory.fixing G A (fun x => toForm (w x)) = 0 := by
  have hC : 0 < C := one_pos.trans_le h.isJetField.one_le
  obtain ⟨J, w, hJ, hw⟩ :=
    (h.isSliceBound.mono (le_max_left _ _)).exists_isGaugeEquivalent_of_stretch hK h1 h.isJetField
      h.isJetField_inv hQ (le_max_right _ _) hχ hτ hA hB (η := η / (4 * C ^ 2)) (by positivity)
        (r := r) (by
          rw [← mul_assoc]
          exact (mul_le_mul_right hr (C * C)).trans_eq (mul_div_cancel₀ _ (by positivity)))
          hQA hQB h2 h4
  refine ⟨J, w, hJ.trans_eq ?_, hw⟩
  push_cast
  field_simp

end QuaternionBundle

end FurtherProofs.InstantonKnot
