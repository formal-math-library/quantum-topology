/-
Operators on the weighted Sobolev spaces over the cylinder on a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.DenseSections
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.SlowSections

/-!
# Operators on the weighted Sobolev spaces

An operator which acts on smooth sections over the cylinder, and is realised there by an operator on
the sections of class `L²_1`, is realised by the same operator on the weighted Sobolev spaces.  The
smooth sections with compact support are dense in these, so they determine the forms that frame the
operators.

## Main definition

* `FurtherProofs.Orbifold.Official.sobolevRealisation`: the weighted Sobolev spaces as Banach
  spaces of sections over the cylinder.

## Main results

* `FurtherProofs.Orbifold.Official.realises_extend`: operators on them.
* `FurtherProofs.Orbifold.Official.denseRange_emb_testClass`: the sections are dense.
* `FurtherProofs.Orbifold.Official.testForms_eq_zero_iff`: forms which vanish.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Module InstantonWeb InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (IsSlowSpace)
open FurtherProofs.InstantonKnot.Official (exists_testForms_eq exists_testSections_eq
  sobolevSubmodule testClass testForms_congr testSections_subset testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B) (ε : ℝ)

section Realisation

variable [MeasurableSpace M] [BorelSpace M]

/-- The weighted Sobolev spaces as Banach spaces of sections over the cylinder. -/
def sobolevRealisation :
    Realisation (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)
      (PairJets g ho hA hB) (PairValues g ho hA) :=
  (exists_realisation g ho hA hB ε).choose

/-- **Smooth sections with compact support are dense** in the Sobolev space. -/
theorem denseRange_emb_testClass : DenseRange fun φ : testSubmodule P =>
    (sobolevRealisation g ho hA hB ε).emb (testClass P ε 1 φ) := by
  obtain ⟨J, hJ, hJ', -⟩ := exists_weightedTestJet g ho hA hB ε
  obtain ⟨-, -, h1, h2, -⟩ := (exists_realisation g ho hA hB ε).choose_spec
  convert hJ using 2 with φ
  refine MetricBundle.injective_jetValue _ ((h2 _).trans (Lp.ext ((h1 φ _).trans ?_)))
  exact (hJ' φ).fst_ae_eq.symm

end Realisation

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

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
    obtain ⟨ℓ, hℓ⟩ := (sobolevRealisation g ho hA hB ε).exists_form _ ⟨q, hq, rfl⟩
    have h1 : ⇑ℓ = 0 := (denseRange_emb_testClass g ho hA hB ε).equalizer ℓ.continuous
      continuous_const (funext fun φ => (hℓ _).symm.trans
        ((testForms_congr hq ((Submodule.Quotient.eq _).1 (Quotient.out_eq _))).trans
          (h φ (testSections_subset φ.2))))
    exact (hℓ ⟨u, hu⟩).trans (congrFun h1 _)

variable {T : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
  {hT : SolvableOperator T} (hΦ : IsSlowSpace hT (orientingPath g ho hA hB) 0) {δ : ℝ}
  (hδ : 0 < δ)

include hΦ hδ

/-- **Operators on smooth sections** which are realised over the cylinder are realised on the
Sobolev spaces. -/
theorem realises_extend {D : (ℝ → FramePair A) → ℝ → FramePair A}
    {L : PairJets g ho hA hB →L[ℝ] PairValues g ho hA}
    (hD : (IsSlowSpace.fasterSpaces hΦ hδ).Realises D L)
    (hD' : ∀ φ ∈ testSections P, D φ ∈ testSections P) :
    (sobolevRealisation g ho hA hB δ).Realises (extend P δ D) L := by
  obtain ⟨J, -, hJ, -⟩ := exists_weightedTestJet (P := P) g ho hA hB δ
  refine (exists_realisation (P := P) g ho hA hB δ).choose_spec.2.2.2.2 (D := D) (L := L)
    fun φ hφ => ⟨hD' φ hφ, fun K hK => ?_⟩
  have h1 := hJ ⟨_, hD' φ hφ⟩
  have h2 := ((hD.eq_iff (jetValue_testSection hΦ hδ (φ := ⟨φ, hφ⟩) hK)
    ⟨D φ, testSections_subset_fasterPart hΦ (hD' φ hφ)⟩).1 rfl).trans
      (jetValue_testSection hΦ hδ h1).symm
  exact h2 ▸ h1.fst_ae_eq

end FurtherProofs.Orbifold.Official
