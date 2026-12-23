/-
Smooth sections with compact support over a cylinder as paths which decay fast.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestSections

/-!
# Sections which decay faster than an exponential

The sections of the orientation operators that decay faster than `exp (-δ t)` are, after the weight
`exp (δ t)`, square integrable over the cylinder.  The smooth sections with compact support are
among them and approximate them, also at each time.

## Main results

* `FurtherProofs.InstantonKnot.Official.testSections_subset_fasterPart`: compact support.
* `FurtherProofs.InstantonKnot.Official.exists_tendsto_testSections`: approximation.
* `FurtherProofs.InstantonKnot.Official.jetValue_testSection`: the jet of a smooth section.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open FarTopology.InstantonClosed.Cylinder (weightExponent contDiff_weightExponent)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

section Test

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {u : ℝ → FramePair A}

/-- Products with functions of the time that vanish for large times. -/
theorem smul_mem_testSections (hu : u ∈ weightedSections P) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (h : ∃ R : ℝ, ∀ t, R < |t| → θ t • u t = 0) : (fun t => θ t • u t) ∈ testSections P := by
  refine ⟨fun t => (pairForms P).smul_mem (θ t) (hu.1 t), fun i => ?_, h⟩
  exact (hθ.comp contDiff_fst).contDiffOn.smul
    ((hu.2.1 i).1.prodMk (contDiffOn_pi.2 (hu.2.1 i).2))

end Test

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B}

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g ho hA hB) in
/-- Products with functions of the time as paths. -/
private theorem sectionPath_smul {u v : weightedSubmodule (P := P)} {c t : ℝ}
    (h : v.1 t = c • u.1 t) :
    sectionPath (I := I) g ho hA hB v t = c • sectionPath (I := I) g ho hA hB u t :=
  (congrArg (pairEquiv (I := I) g ho hA hB) (Subtype.ext h : atTime P t v = c • atTime P t u)).trans
    (map_smul _ _ _)

variable {T : End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
  {hT : SolvableOperator T} (hΦ : IsSlowSpace hT (sectionPath (I := I) g ho hA hB) 0) {δ : ℝ}

include hΦ

/-- **Smooth sections with compact support** decay faster than each exponential. -/
theorem testSections_subset_fasterPart :
    testSections P ≤ fasterPart hT (sectionPath (I := I) g ho hA hB) δ := fun u hu => by
  refine ⟨⟨u, testSections_subset hu⟩, rfl, δ + 1, lt_add_one δ, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hu.2.2
  have h1 := smul_mem_testSections (testSections_subset hu)
    ((contDiff_weightExponent ε (δ + 1)).sub (contDiff_weightExponent ε 0)).exp
    ⟨R, fun t ht => (congrArg _ (hR t ht)).trans (smul_zero _)⟩
  obtain ⟨r, hr⟩ := (hΦ.mem_range_iff _).1 ⟨⟨_, testSections_subset h1⟩, rfl⟩
  have h2 := mem_weightedPaths.1 (weightedPaths_mono le_rfl r.2.le (hr ⟨ε, hε⟩))
  refine mem_weightedPaths.2 (Eq.mp (congrArg _ (funext fun t => ?_)) h2)
  have h3 := sectionPath_smul (I := I) g ho hA hB (u := ⟨u, testSections_subset hu⟩)
    (v := ⟨_, testSections_subset h1⟩) (t := t) rfl
  rw [h3, smul_smul, ← Real.exp_add, add_sub_cancel]

variable (hδ : 0 < δ)

/-- **Sections with compact support** which agree with a section for long times. -/
theorem exists_tendsto_testSections (u : fasterPart hT (sectionPath (I := I) g ho hA hB) δ) :
    ∃ φ : ℕ → testSubmodule P, (∀ t, ∀ᶠ n in atTop, (φ n).1 t = u.1 t) ∧
      Tendsto (fun n => (hΦ.fasterSpaces hδ).value
        ⟨φ n, testSections_subset_fasterPart hΦ (φ n).2⟩) atTop
          (𝓝 ((hΦ.fasterSpaces hδ).value u)) := by
  let θ : ℕ → ℝ → ℝ := fun n t => Real.smoothTransition (n + 1 - t ^ 2)
  have hθ (n : ℕ) : ContDiff ℝ ∞ (θ n) := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 (n : ℕ) : (fun t => θ n t • u.1 t) ∈ testSections P :=
    smul_mem_testSections (fasterPart_le u.2) (hθ n) ⟨n + 1, fun t ht => by
      have h2 : (n : ℝ) + 1 - t ^ 2 ≤ 0 := by
        rw [← sq_abs]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [show θ n t = 0 from Real.smoothTransition.zero_of_nonpos h2, zero_smul]⟩
  have h2 (t : ℝ) : ∀ᶠ n in atTop, θ n t = 1 :=
    (eventually_ge_atTop ⌈t ^ 2⌉₊).mono fun n hn => Real.smoothTransition.one_of_one_le (by
      have := Nat.ceil_le.1 hn
      linarith)
  refine ⟨fun n => ⟨_, h1 n⟩, fun t => (h2 t).mono fun n hn => ?_, ?_⟩
  · exact (congrArg (· • u.1 t) hn).trans (one_smul _ _)
  · have h3 := (hΦ.faster hδ.le).memLp hδ (hasRates_mul δ) u
    have h4 (v : fasterPart hT (sectionPath (I := I) g ho hA hB) δ) :=
      ((hΦ.faster hδ.le).isSquareSpace hδ (hasRates_mul δ)).coeFn_sliceEquiv_value
        (hasRates_mul δ).contDiff v
    refine ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.sliceEquiv.isometry
      ).isUniformInducing.isInducing.tendsto_nhds_iff.2
        ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_)
    refine (FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero
      ENNReal.ofNat_ne_top h3.norm (F := fun n t => (θ n t - 1) • Real.exp (δ * t) •
        (fasterPaths hT (sectionPath (I := I) g ho hA hB) δ u t : Completion _))
      (.of_forall fun n => ((hθ n).continuous.sub continuous_const).aestronglyMeasurable.smul h3.1)
      (.of_forall fun n => .of_forall fun t => ?_) (.of_forall fun t => ?_)).congr
        fun n => eLpNorm_congr_ae ?_
    · rw [norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [Real.smoothTransition.nonneg (n + 1 - t ^ 2)]
      · linarith [Real.smoothTransition.le_one (n + 1 - t ^ 2)]
    · refine tendsto_const_nhds.congr' ((h2 t).mono fun n hn => ?_)
      beta_reduce
      rw [hn, sub_self, zero_smul]
    · filter_upwards [h4 u, h4 ⟨_, testSections_subset_fasterPart hΦ (h1 n)⟩] with t h5 h6
      have h7 : fasterPaths hT (sectionPath (I := I) g ho hA hB) δ
          ⟨_, testSections_subset_fasterPart hΦ (h1 n)⟩ t =
            θ n t • fasterPaths hT (sectionPath (I := I) g ho hA hB) δ u t :=
        sectionPath_smul (I := I) g ho hA hB (u := ⟨u.1, fasterPart_le u.2⟩)
          (v := ⟨_, testSections_subset (h1 n)⟩) rfl
      have h8 := h6.trans (congrArg (Real.exp (δ * t) • ·)
        ((congrArg _ h7).trans (Completion.coe_smul _ _)))
      exact (sub_smul _ _ _).trans (congrArg₂ (· - ·) (h8.trans (smul_comm _ _ _)).symm
        ((one_smul ℝ _).trans h5.symm))

/-- The jets of smooth sections with compact support. -/
theorem jetValue_testSection {φ : testSubmodule P} {J : PairJets (I := I) g ho hA hB}
    (hJ : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
      (weightedPair (I := I) g ho hA δ φ)) :
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue J =
      (hΦ.fasterSpaces hδ).value ⟨φ, testSections_subset_fasterPart hΦ φ.2⟩ := by
  refine (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.sliceEquiv.injective (Lp.ext
    ((hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq).trans (EventuallyEq.trans (.of_forall fun t => ?_)
      (((hΦ.faster hδ.le).isSquareSpace hδ (hasRates_mul δ)).coeFn_sliceEquiv_value
        (hasRates_mul δ).contDiff _).symm)))
  exact (congrArg _ (DFunLike.ext _ _ fun x => rfl)).trans (Completion.coe_smul (Real.exp (δ * t))
    (fasterPaths hT (sectionPath (I := I) g ho hA hB) δ
      ⟨φ, testSections_subset_fasterPart hΦ φ.2⟩ t))

end FurtherProofs.InstantonKnot.Official
