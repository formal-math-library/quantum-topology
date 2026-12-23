/-
The weighted Sobolev spaces over the charts of a bifold as Banach spaces of sections over the
cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.CompletionOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.TestJets

/-!
# The weighted Sobolev spaces over a bifold as Banach spaces

The one-jets and the sections over the cylinder on a closed bifold of class `L²` are completions of
the smooth sections with compact support, in the norms of the charts.  So they are the weighted
Sobolev spaces.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isCompletion`: the completions.
* `FurtherProofs.Orbifold.Official.exists_realisation`: the Sobolev spaces and the operators on
  them.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis Function InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (imaginary pairsIn valuesIn)
open FurtherProofs.InstantonKnot.Official (IsCompletion sobolevSubmodule sobolevSubmodule_anti
  testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Sections with the same class are equal. -/
private theorem injective_of_ae_eq {ε : ℝ} {c : PairValues g ho hA →ₗ[ℝ] SectionClass A}
    (hc : ∀ (y : PairValues g ho hA) (v : ℝ → FramePair A), Submodule.Quotient.mk v = c y →
      y =ᵐ[(metricFrame g ho hA).cylinder.volume] weightedPair g hA ε v) : Injective c := by
  refine (injective_iff_map_eq_zero c).2 fun y hy => Lp.ext ?_
  filter_upwards [hc y 0 hy.symm, Lp.coeFn_zero (pairsIn imaginary (valuesIn 3 imaginary)) 2
    (metricFrame g ho hA).cylinder.volume] with q h1 h2
  have h0 := toPair_smul g hA 0 (0 : FramePair A) q.2
  rw [zero_smul, zero_smul] at h0
  exact h1.trans ((smul_eq_zero_of_right _ h0).trans h2.symm)

/-- **The sections over the cylinder are completions** of the smooth sections with compact support,
with the classes in the charts. -/
theorem exists_isCompletion (ε : ℝ) :
    ∃ (J : testSubmodule P →ₗ[ℝ] PairJets g ho hA hB)
      (c : PairValues g ho hA →ₗ[ℝ] SectionClass A),
      IsCompletion P ε 0 c
        ((quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue.toLinearMap ∘ₗ J) ∧
      IsCompletion P ε 1
        (c ∘ₗ (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue.toLinearMap) J ∧
      (∀ φ : testSubmodule P, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet (J φ).1
        (weightedPair g hA ε φ)) ∧
      ∀ (y : PairValues g ho hA) (v : ℝ → FramePair A), Submodule.Quotient.mk v = c y →
        y =ᵐ[(metricFrame g ho hA).cylinder.volume] weightedPair g hA ε v := by
  refine (exists_weightedTestJet (P := P) g ho hA hB ε).elim fun J h =>
    (exists_toClass (P := P) g ho hA ε).elim fun c hc => ⟨J, c, ?_⟩
  let F := (quaternionBundle g ho hA hB).imaginaryPairs.cylinder
  have hs {φ : ℕ → testSubmodule P} {y : PairValues g ho hA}
      (hy : Tendsto (fun n => F.jetValue (J (φ n))) atTop (𝓝 y)) : ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ v : ℝ → FramePair A, Submodule.Quotient.mk v = c y ↔ ∀ i, ∀ᵐ p,
          Tendsto (fun n => valueAt (φ (ns n) : ℝ → FramePair A) i p) atTop
            (𝓝 (valueAt v i p)) := by
    obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    refine ⟨ns, hns, fun v => hc.2 (fun n => φ (ns n)) y v ?_⟩
    filter_upwards [h1, ae_all_iff.2 fun n => (h.2.1 (φ (ns n))).fst_ae_eq] with q h2 h3
    exact h2.congr h3
  have h₀ : IsCompletion P ε 0 c (F.jetValue.toLinearMap ∘ₗ J) :=
    { injective := injective_of_ae_eq g ho hA hc.1
      denseRange := F.denseRange_jetValue.comp h.1 F.jetValue.continuous
      normSq_le := fun i C hC hCi => (h.2.2.1 i C hC hCi).imp fun _ h φ => (h φ).2
      le_normSq := h.2.2.2.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
        ⟨h.1, fun φ => (h.2 φ).2⟩
      exists_subseq := hs }
  exact ⟨h₀, h₀.restrict F.injective_jetValue h.1 (fun i C hC hCi =>
    (h.2.2.1 i C hC hCi).imp fun _ h φ => (h φ).1) (h.2.2.2.imp fun _ h => h.imp fun _ h =>
      h.imp fun _ h => ⟨h.1, fun φ => (h.2 φ).1⟩), h.2.1, hc.1⟩

/-- **The Sobolev spaces over the charts are Banach spaces of sections over the cylinder**, and the
operators on them are those over the cylinder. -/
theorem exists_realisation (ε : ℝ) :
    ∃ R : Realisation (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)
        (PairJets g ho hA hB) (PairValues g ho hA),
      Surjective R.emb ∧ Surjective R.tgt ∧
        (∀ (v : ℝ → FramePair A) (h : Submodule.Quotient.mk v ∈ sobolevSubmodule P ε 0),
          R.tgt ⟨_, h⟩ =ᵐ[(metricFrame g ho hA).cylinder.volume] weightedPair g hA ε v) ∧
        (∀ u : sobolevSubmodule P ε 1,
          (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (R.emb u) =
            R.tgt ⟨u, sobolevSubmodule_anti P ε zero_le_one u.2⟩) ∧
        ∀ {D : (ℝ → FramePair A) → ℝ → FramePair A}
          {L : PairJets g ho hA hB →L[ℝ] PairValues g ho hA},
          (∀ φ ∈ testSections P, D φ ∈ testSections P ∧
            ∀ J, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
              (weightedPair g hA ε φ) →
                L J =ᵐ[(metricFrame g ho hA).cylinder.volume] weightedPair g hA ε (D φ)) →
          R.Realises (extend P ε D) L := by
  obtain ⟨J, c, h₀, h₁, hJ, hc⟩ := exists_isCompletion (P := P) g ho hA hB ε
  refine ⟨h₁.realisation h₀, h₁.sections.surjective, h₀.sections.surjective, fun v hv => ?_,
    fun u => ?_, fun {D L} hD => ?_⟩
  · exact hc _ v (h₀.class_sections ⟨_, hv⟩).symm
  · exact h₀.injective ((h₁.class_sections u).trans (h₀.class_sections ⟨u, _⟩).symm)
  · refine h₁.realises h₀ (fun φ hφ => (hD φ hφ).1) fun φ => Lp.ext ?_
    exact ((hD φ φ.2).2 (J φ) (hJ φ)).trans (hJ ⟨D φ, (hD φ φ.2).1⟩).fst_ae_eq.symm

end FurtherProofs.Orbifold.Official
