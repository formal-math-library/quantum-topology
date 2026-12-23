/-
Slices near a connection for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Slice

/-!
# Slices for the metrics of a family

Let the equations of a family have metrics which differ on a compact set only.  For the parameters
near a given one the approximate solutions near a connection are gauge equivalent to sums of it and
of small forms, which are coclosed for the metric of the parameter, and these forms are unique.

## Main results

* `FurtherProofs.InstantonKnot.Problem.exists_eventually_isGaugeEquivalent`: existence.
* `FurtherProofs.InstantonKnot.Problem.exists_eventually_eq`: uniqueness.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal Quaternion
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P : Problem F.theory Λ Φ} {A : M → FormSpace}
  (hG : MetricFrame.IsSmoothFamily P.metric) {K : Set M} (hK : IsCompact K)
  (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)
  (hA : F.IsConnection A) (l₀ : Λ)
include hG hK h1 hχ hA

/-- **Approximate solutions near a connection** are gauge equivalent to its sums with small forms in
the slice for the metric of the parameter. -/
theorem exists_eventually_isGaugeEquivalent {C D : ℝ≥0} (hC : F.IsSliceBound A C)
    {Q : Λ → Perturbation F} (hQ : ∀ l, (Q l).toFun = P.term l)
    (hD : ∀ᶠ l in 𝓝 l₀, (Q l).majorant.bound ≤ D) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    {η : ℝ≥0} (hη : 0 < η) : ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ l in 𝓝 l₀,
      eLpNorm (P.equation (l, A)) 2 T.volume ≤ r → ∀ B, F.IsConnection B →
        eLpNorm (P.equation (l, B)) 2 T.volume ≤ r → eLpNorm (B - A) 2 T.volume ≤ r →
          eLpNorm (B - A) 4 T.volume ≤ r →
            ∃ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), ‖J‖ ≤ η ∧
              F.imaginaryForms.IsJet J.1 w ∧ F.IsGaugeEquivalent B (A + fun x => toForm (w x)) ∧
                F.theory.fixing (P.metric l) A (fun x => toForm (w x)) = 0 := by
  obtain ⟨B, hB⟩ := MetricBundle.exists_eventually_isJetField_forms hG hK h1 l₀ F.toMetricBundle
  obtain ⟨C', hC'⟩ := hC.exists_eventually_stretch hG hK h1 l₀ hA
  have hB1 : 1 ≤ B := hB.self_of_nhds.1.one_le
  have hB0 : 0 < B := one_pos.trans_le hB1
  set N := max C' (B * (D * (B * B))) with hN
  have hη' : 0 < η / (4 * B ^ 2) := by positivity
  refine ⟨sliceRadius N (η / (4 * B ^ 2)) / (B * B), div_pos (sliceRadius_pos N hη')
    (by positivity), (hB.and (hC'.and hD)).mono fun l ⟨⟨hY, hZ⟩, h2, h3⟩ h4 B' hB' h5 h6 h7 => ?_⟩
  have h8 : B * ((Q l).majorant.bound * (B * B)) ≤ N :=
    le_trans (by gcongr) (le_max_right C' (B * (D * (B * B))))
  have h9 (c : ℝ≥0) : B * (B * (c / (B * B))) ≤ c := by
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨J, w, hJ, h⟩ := (h2.mono (le_max_left _ _)).exists_isGaugeEquivalent_of_stretch hK (h1 l)
    hY hZ (Q l).intertwinesUpTo h8 hχ hτ hA hB' hη' (h9 _) (by rw [hQ]; exact h4)
      (by rw [hQ]; exact h5) h6 h7
  refine ⟨J, w, hJ.trans_eq ?_, h⟩
  push_cast
  field_simp

/-- **Uniqueness in the slices** for the metrics of a family. -/
theorem exists_eventually_eq {C S : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hS : ∀ φ : M → ℍ[ℝ], F.IsTest φ →
      eLpNorm φ 4 T.volume ≤ S * eLpNorm (F.covForm A φ) 2 T.volume) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ l in 𝓝 l₀, ∀ (J J' : F.imaginaryForms.jets) (w w' : M → ImaginaryForm 4),
      F.imaginaryForms.IsJet J.1 w → F.imaginaryForms.IsJet J'.1 w' → ‖J‖ ≤ r → ‖J'‖ ≤ r →
        F.theory.fixing (P.metric l) A (fun x => toForm (w x)) = 0 →
          F.theory.fixing (P.metric l) A (fun x => toForm (w' x)) = 0 →
            F.IsGaugeEquivalent (A + fun x => toForm (w x)) (A + fun x => toForm (w' x)) →
              J = J' := by
  obtain ⟨B, hB⟩ := MetricBundle.exists_eventually_isJetField_forms hG hK h1 l₀ F.toMetricBundle
  exact ⟨_, uniqueRadius_pos B S C, hB.mono fun l ⟨hY, hZ⟩ J J' w w' hw hw' hJ hJ' =>
    eq_of_isJet_of_stretch hK (h1 l) hY hZ hχ hS hC hA hw hw' hJ hJ'⟩

end FurtherProofs.InstantonKnot.Problem
