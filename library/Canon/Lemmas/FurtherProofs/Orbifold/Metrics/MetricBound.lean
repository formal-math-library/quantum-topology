/-
All constants of the estimates near a connection over an orbifold for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.MetricBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Conditions
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SobolevGap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Constants of the estimates for another metric of an orbifold

The estimates near a connection for another metric use the constants of a slice, a gap, the
inequality of Sobolev and the comparison of the two metrics.  On an orbifold with cylindrical ends
one constant serves all metrics of a family near a given one.  With this constant the gauge can be
fixed near the connection.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsMetricBound G A C`: the constant.

## Main results

* `FurtherProofs.Orbifold.Family.exists_eventually_isMetricBound`: the metrics of a family.
* `FurtherProofs.Orbifold.QuaternionBundle.IsMetricBound.exists_isGaugeEquivalent`:
  approximate solutions near the connection.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm toForm)
open InstantonKnot.QuaternionBundle (metricRadius sliceUniqueRadius)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {G : T.Stretch}
  {A B : X → FormSpace} {C D : ℝ≥0}

namespace QuaternionBundle

/-- The constant `C` bounds all constants of the estimates near the connection `A` for the metric
`G`. -/
structure IsMetricBound (F : QuaternionBundle T) (G : T.Stretch) (A : X → FormSpace) (C : ℝ≥0) :
    Prop where
  isSliceBound : (F.stretch G).IsSliceBound (G.components A) C
  hasGap : (F.stretch G).HasGap (G.components A) C
  isSobolevPiece : (T.stretch G).IsSobolevPiece univ C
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

variable [T2Space X]

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε) {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Zero Φ]
  {P : Family F Λ} {c : Λ → (X → FormSpace) → Φ}
include W

/-- **The constants near a solution** with a gap, for the metrics of a family near its parameter. -/
theorem Family.exists_eventually_isMetricBound {z : Λ × (X → FormSpace)}
    (hz : (P.problem c).IsSolution z) (hC : F.HasGap z.2 C) :
    ∃ D, ∀ᶠ l in 𝓝 z.1, F.IsMetricBound (P.metric l) z.2 D := by
  have hτ := W.isEndSystem
  have hG := P.isSmoothFamily_metric
  have hK := P.isCompact_core
  have h1 (l : Λ) (x : X) (hx : x ∉ P.core) : (P.metric l).toFun x = 1 := P.metric_eq_one l hx
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ
  obtain ⟨R, hR⟩ := hτ.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation z.1
  have hL (x : X) : ‖F.theory.equation (P.metric z.1) z.2 x‖ ≤ Q.bound := by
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

/-- The embedding in `L⁴`. -/
theorem IsMetricBound.isEmbedded (h : F.IsMetricBound G A C) :
    F.imaginaryForms.IsEmbedded (C * (C * ((C + 1) * (4 * C ^ 2)))) :=
  (h.isJetField_inv.imaginaryForms (F := F.stretch G) (F' := F) G.inv.toForm_formMap).isEmbedded
    (h.isJetField.imaginaryForms (F := F) (F' := F.stretch G) G.toForm_formMap)
      G.formMap_formMap_inv G.formMap_inv_formMap
        ((F.stretch G).imaginaryForms.isEmbedded h.isSobolevPiece)

omit [T2Space X] in
/-- **The covariant derivative bounds test sections in `L⁴`.** -/
theorem IsMetricBound.eLpNorm_four_le (h : F.IsMetricBound G A C) (hA : F.IsConnection A)
    {φ : X → ℍ[ℝ]} (hφ : F.IsTest φ) : eLpNorm φ 4 T.volume ≤
      (C * ((C + 1) * (C ^ 2 + 1) * (C * C)) : ℝ≥0) * eLpNorm (F.covForm A φ) 2 T.volume := by
  have h1 := h.hasGap.eLpNorm_four_le h.isSobolevPiece ((F.isConnection_components G).2 hA).2
    (φ := φ) ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩
  rw [covForm_components] at h1
  refine (PropertyP.eLpNorm_le_mul_of_le_smul h.isJetField_inv.volume_le h.isJetField_inv.one_le
    (by norm_num) _).trans ((mul_le_mul_right (h1.trans (mul_le_mul_right
      (eLpNorm_components_le h.isJetField _ one_le_two) _)) _).trans_eq ?_)
  push_cast
  ring

/-- **Small forms in the slice for another metric** are determined by the class of the sum. -/
theorem IsMetricBound.eq_of_isGaugeEquivalent (h : F.IsMetricBound G A C) {K : Set X}
    (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1) {χ : ℕ → X → ℝ} (hχ : T.IsSlowCutoff χ)
    (hA : F.IsConnection A) {J J' : F.imaginaryForms.jets} {w w' : X → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsJet J.1 w) (hw' : F.imaginaryForms.IsJet J'.1 w')
    (hJ : ‖J‖ ≤ sliceUniqueRadius C) (hJ' : ‖J'‖ ≤ sliceUniqueRadius C)
    (h2 : F.theory.fixing G A (fun x => toForm (w x)) = 0)
    (h3 : F.theory.fixing G A (fun x => toForm (w' x)) = 0)
    (h4 : F.IsGaugeEquivalent (A + fun x => toForm (w x)) (A + fun x => toForm (w' x))) :
    J = J' :=
  eq_of_isJet_of_stretch hK h1 h.isJetField h.isJetField_inv hχ (fun _ => h.eLpNorm_four_le hA)
    h.isEmbedded hA hw hw' hJ hJ' h2 h3 h4

/-- **Approximate solutions near a connection** for another metric are carried by gauge
transformations to the sum of it and a small form in the slice for this metric. -/
theorem IsMetricBound.exists_isGaugeEquivalent (h : F.IsMetricBound G A C) {K : Set X}
    (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1) {Q : Perturbation F} {L : ℝ≥0}
    (hQ : Q.IntertwinesUpTo L) {χ : ℕ → X → ℝ} (hχ : T.IsSlowCutoff χ) {τ : X → ℝ}
    (hτ : T.IsExhaustion τ) (hA : F.IsConnection A) (hB : F.IsConnection B) {η r : ℝ≥0}
    (hη : 0 < η) (hr : r ≤ metricRadius C L η)
    (hQA : eLpNorm (fun x => F.theory.equation G A x + Q.toFun A x) 2 T.volume ≤ r)
    (hQB : eLpNorm (fun x => F.theory.equation G B x + Q.toFun B x) 2 T.volume ≤ r)
    (h2 : eLpNorm (B - A) 2 T.volume ≤ r) (h4 : eLpNorm (B - A) 4 T.volume ≤ r) :
    ∃ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4), ‖J‖ ≤ η ∧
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

end FurtherProofs.Orbifold
