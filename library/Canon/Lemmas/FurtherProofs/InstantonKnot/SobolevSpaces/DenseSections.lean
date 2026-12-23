/-
Smooth sections with compact support determine the forms on weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Operators

/-!
# Forms on smooth sections with compact support

The framings of operators on weighted Sobolev spaces use integrals against smooth functions with
compact support.  Such a form sees a section over a bounded time only, and it is continuous on the
Sobolev spaces.  So if it vanishes on the smooth sections with compact support, then it vanishes on
all smooth sections and on the Sobolev spaces.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_testForms_eq`: a bounded time.
* `FurtherProofs.InstantonKnot.Official.denseRange_emb_testClass`: the sections are dense.
* `FurtherProofs.InstantonKnot.Official.testForms_eq_zero_iff`: forms which vanish.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory Metric InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

section Time

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {q : FramePairPath A → ℝ} {u : FramePairPath A}

/-- **A form sees a section over a bounded time only.** -/
theorem exists_testForms_eq (hq : q ∈ testForms A) : ∃ R : ℝ, ∀ u v : FramePairPath A,
    (∀ t, |t| ≤ R → u t = v t) → q u = q v := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, η, -, hη, -, rfl⟩ := hq
    obtain ⟨R, hR⟩ := hη.isCompact.isBounded.subset_closedBall 0
    refine ⟨R, fun u v h => integral_congr_ae (.of_forall fun p => ?_)⟩
    by_cases hp : |p.1| ≤ R
    · simp only [valueAt, h _ hp]
    · have h1 : η p = 0 := image_eq_zero_of_notMem_tsupport fun h2 =>
        hp ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 (hR h2)))
      have h2 (a : End3) : innerEnd a 0 = 0 := by simpa using innerEnd_smul_right 0 a 0
      simp only [h1, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, h2]
  | zero => exact ⟨0, fun _ _ _ => rfl⟩
  | add q r _ _ hq hr =>
    obtain ⟨R, hR⟩ := hq
    obtain ⟨S, hS⟩ := hr
    exact ⟨max R S, fun u v h => congrArg₂ (· + ·)
      (hR u v fun t ht => h t (ht.trans (le_max_left _ _)))
      (hS u v fun t ht => h t (ht.trans (le_max_right _ _)))⟩
  | smul c q _ hq =>
    obtain ⟨R, hR⟩ := hq
    exact ⟨R, fun u v h => congrArg (c • ·) (hR u v h)⟩

/-- **Cutting off in time.** -/
theorem exists_testSections_eq (hu : u ∈ weightedSections P) (R : ℝ) :
    ∃ φ ∈ testSections P, ∀ t, |t| ≤ R → φ t = u t := by
  let χ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun t => χ t • u t, ⟨fun t => (pairForms P).smul_mem _ (hu.1 t), fun i => ?_, |R| + 2,
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · exact (χ.contDiff.comp contDiff_fst).contDiffOn.smul
      ((hu.2.1 i).1.prodMk (contDiffOn_pi.2 fun μ => (hu.2.1 i).2 μ))
  · exact (congrArg (· • u t) (χ.zero_of_le_dist (by simpa using ht.le))).trans (zero_smul ℝ _)
  · exact (congrArg (· • u t) (χ.one_of_mem_closedBall (by
      simpa using ht.trans ((le_abs_self R).trans (by linarith))))).trans (one_smul ℝ _)

end Time

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B) (ε : ℝ)

/-- **Smooth sections with compact support are dense** in the Sobolev space. -/
theorem denseRange_emb_testClass : DenseRange fun φ : testSubmodule P =>
    (sobolevRealisation (I := I) g ho hA hB ε).emb (testClass P ε 1 φ) := by
  obtain ⟨J, hJ, hJ', -⟩ := exists_testJet (I := I) g ho hA hB ε
  obtain ⟨-, -, h1, h2, -⟩ := (exists_realisation (I := I) g ho hA hB ε).choose_spec
  convert hJ using 2 with φ
  refine MetricBundle.injective_jetValue _ ((h2 _).trans (Lp.ext ((h1 φ _).trans ?_)))
  exact (hJ' φ).fst_ae_eq.symm

include g ho hA hB in
/-- **Forms which vanish** on the Sobolev space are those which vanish on smooth sections. -/
theorem testForms_eq_zero_iff {q : FramePairPath A → ℝ} (hq : q ∈ testForms A) :
    (∀ u ∈ sobolevSpace P ε 1, q u.out = 0) ↔ ∀ u ∈ weightedSections P, q u = 0 := by
  constructor
  · intro h u hu
    obtain ⟨R, hR⟩ := exists_testForms_eq hq
    obtain ⟨φ, hφ, h1⟩ := exists_testSections_eq hu R
    rw [hR u φ fun t ht => (h1 t ht).symm, ← h _ (testClass P ε 1 ⟨φ, hφ⟩).2]
    exact testForms_congr hq ((Submodule.Quotient.eq _).1 (Quotient.out_eq _).symm)
  · intro h u hu
    obtain ⟨ℓ, hℓ⟩ := (sobolevRealisation (I := I) g ho hA hB ε).exists_form _ ⟨q, hq, rfl⟩
    have h1 : ⇑ℓ = 0 := (denseRange_emb_testClass (I := I) g ho hA hB ε).equalizer ℓ.continuous
      continuous_const (funext fun φ => (hℓ _).symm.trans
        ((testForms_congr hq ((Submodule.Quotient.eq _).1 (Quotient.out_eq _))).trans
          (h φ (testSections_subset φ.2))))
    exact (hℓ ⟨u, hu⟩).trans (congrFun h1 _)

end FurtherProofs.InstantonKnot.Official
