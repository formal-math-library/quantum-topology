/-
The weighted Sobolev spaces over the charts as Banach spaces of sections over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Classes
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.CompletionOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Norms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections

/-!
# The weighted Sobolev spaces as Banach spaces

The one-jets and the sections over the cylinder of class `L²` are completions of the smooth sections
with compact support, in the norms of the charts.  So they are the weighted Sobolev spaces.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isCompletion`: the completions.
* `FurtherProofs.InstantonKnot.Official.exists_realisation`: the Sobolev spaces and the operators
  on them.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis Function
open InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B)

omit [I.Boundaryless] [T2Space M] in
/-- The pair zero. -/
theorem weightedPair_zero (ε : ℝ) (q : ℝ × M) :
    weightedPair (I := I) g ho hA ε (0 : ℝ → FramePair A) q = 0 := by
  have h1 : toSection (I := I) g ho hA (0 : FrameZeroForm A) = 0 := by
    simpa using toSection_smul (I := I) g ho hA 0 (0 : FrameZeroForm A)
  have h2 : toForm (I := I) g ho hA (0 : FrameOneForm A) = 0 := by
    simpa using toForm_smul (I := I) g ho hA 0 (0 : FrameOneForm A)
  exact smul_eq_zero_of_right _ (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrFun h1 q.2)
    (congrFun h2 q.2))))

/-- **The sections over the cylinder are completions** of the smooth sections with compact support,
with the classes in the charts. -/
theorem exists_isCompletion (ε : ℝ) :
    ∃ (J : testSubmodule P →ₗ[ℝ] PairJets (I := I) g ho hA hB)
      (c : PairValues (I := I) g ho hA →ₗ[ℝ] SectionClass A),
      IsCompletion P ε 0 c
        ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue.toLinearMap ∘ₗ J) ∧
      IsCompletion P ε 1
        (c ∘ₗ (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue.toLinearMap)
          J ∧
      (∀ φ : testSubmodule P, (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsJet
        (J φ).1 (weightedPair (I := I) g ho hA ε φ)) ∧
      ∀ (y : PairValues (I := I) g ho hA) (v : ℝ → FramePair A), Submodule.Quotient.mk v = c y →
        y =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
          weightedPair (I := I) g ho hA ε v := by
  obtain ⟨J, hJd, hJ, hn, s, C, K, hC, hK⟩ := exists_testJet (P := P) (I := I) g ho hA hB ε
  obtain ⟨c, hc, hc'⟩ := exists_toClass (I := I) g ho hA hB ε
  let F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder
  have hci : Injective c := by
    refine (injective_iff_map_eq_zero c).2 fun y hy => Lp.ext ?_
    filter_upwards [hc y 0 hy.symm, Lp.coeFn_zero
      (pairsIn imaginary (valuesIn 3 imaginary)) 2
      (frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume] with q h1 h2
    exact h1.trans ((weightedPair_zero g ho hA ε q).trans h2.symm)
  have hs {φ : ℕ → testSubmodule P} {y : PairValues (I := I) g ho hA}
      (hy : Tendsto (fun n => F.jetValue (J (φ n))) atTop (𝓝 y)) : ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ v : ℝ → FramePair A, Submodule.Quotient.mk v = c y ↔ ∀ i, ∀ᵐ p,
          Tendsto (fun n => valueAt (φ (ns n) : ℝ → FramePair A) i p) atTop
            (𝓝 (valueAt v i p)) := by
    obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    refine ⟨ns, hns, fun v => hc' (fun n => φ (ns n)) y v ?_⟩
    filter_upwards [h1, ae_all_iff.2 fun n => (hJ (φ (ns n))).fst_ae_eq] with q h2 h3
    exact h2.congr h3
  have h₀ : IsCompletion P ε 0 c (F.jetValue.toLinearMap ∘ₗ J) :=
    { injective := hci
      denseRange := F.denseRange_jetValue.comp hJd F.jetValue.continuous
      normSq_le := fun i C hC hCi => (hn i C hC hCi).imp fun _ h φ => (h φ).2
      le_normSq := ⟨s, C, K, hC, fun φ => (hK φ).2⟩
      exists_subseq := hs }
  exact ⟨J, c, h₀, h₀.restrict F.injective_jetValue hJd (fun i C hC hCi =>
    (hn i C hC hCi).imp fun _ h φ => (h φ).1) ⟨s, C, K, hC, fun φ => (hK φ).1⟩, hJ, hc⟩

/-- **The Sobolev spaces over the charts are Banach spaces of sections over the cylinder**, and the
operators on them are those over the cylinder. -/
theorem exists_realisation (ε : ℝ) :
    ∃ R : Realisation (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)
        (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA),
      Function.Surjective R.emb ∧ Function.Surjective R.tgt ∧
        (∀ (v : ℝ → FramePair A) (h : Submodule.Quotient.mk v ∈ sobolevSubmodule P ε 0),
          R.tgt ⟨_, h⟩ =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
            weightedPair (I := I) g ho hA ε v) ∧
        (∀ u : sobolevSubmodule P ε 1,
          (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue (R.emb u) =
            R.tgt ⟨u, sobolevSubmodule_anti P ε zero_le_one u.2⟩) ∧
        ∀ {D : (ℝ → FramePair A) → ℝ → FramePair A}
          {L : PairJets (I := I) g ho hA hB →L[ℝ] PairValues (I := I) g ho hA},
          (∀ φ ∈ testSections P, D φ ∈ testSections P ∧
            ∀ J, (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
              (weightedPair (I := I) g ho hA ε φ) →
                L J =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
                  weightedPair (I := I) g ho hA ε (D φ)) →
          R.Realises (InstantonFloer.Admissible.extend P ε D) L := by
  obtain ⟨J, c, h₀, h₁, hJ, hc⟩ := exists_isCompletion (P := P) (I := I) g ho hA hB ε
  refine ⟨h₁.realisation h₀, h₁.sections.surjective, h₀.sections.surjective, fun v hv => ?_,
    fun u => ?_, fun {D L} hD => ?_⟩
  · exact hc _ v (h₀.class_sections ⟨_, hv⟩).symm
  · exact h₀.injective ((h₁.class_sections u).trans (h₀.class_sections ⟨u, _⟩).symm)
  · refine h₁.realises h₀ (fun φ hφ => (hD φ hφ).1) fun φ => Lp.ext ?_
    exact ((hD φ φ.2).2 (J φ) (hJ φ)).trans (hJ ⟨D φ, (hD φ φ.2).1⟩).fst_ae_eq.symm

end FurtherProofs.InstantonKnot.Official
