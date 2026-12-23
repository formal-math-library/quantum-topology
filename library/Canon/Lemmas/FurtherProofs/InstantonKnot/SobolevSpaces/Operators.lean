/-
Operators on the weighted Sobolev spaces over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Realisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SlowSections

/-!
# Operators on the weighted Sobolev spaces

An operator which acts on smooth sections over the cylinder, and is realised there by an operator on
the sections of class `L²_1`, is realised by the same operator on the weighted Sobolev spaces.

## Main definition and result

* `FurtherProofs.InstantonKnot.Official.sobolevRealisation`: the weighted Sobolev spaces as Banach
  spaces of sections over the cylinder.
* `FurtherProofs.InstantonKnot.Official.realises_extend`: operators on them.
-/

open scoped Manifold ContDiff
open Manifold Module InstantonWeb InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The weighted Sobolev spaces as Banach spaces of sections over the cylinder. -/
def sobolevRealisation (ε : ℝ) :
    Realisation (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)
      (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA) :=
  (exists_realisation (I := I) g ho hA hB ε).choose

variable {T : End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
  {hT : SolvableOperator T} (hΦ : IsSlowSpace hT (sectionPath (I := I) g ho hA hB) 0) {δ : ℝ}
  (hδ : 0 < δ)

include hΦ hδ

/-- **Operators on smooth sections** which are realised over the cylinder are realised on the
Sobolev spaces. -/
theorem realises_extend {D : (ℝ → FramePair A) → ℝ → FramePair A}
    {L : PairJets (I := I) g ho hA hB →L[ℝ] PairValues (I := I) g ho hA}
    (hD : (hΦ.fasterSpaces hδ).Realises D L)
    (hD' : ∀ φ ∈ testSections P, D φ ∈ testSections P) :
    (sobolevRealisation (I := I) g ho hA hB δ).Realises (extend P δ D) L := by
  obtain ⟨J, -, hJ, -⟩ := exists_testJet (P := P) (I := I) g ho hA hB δ
  refine (exists_realisation (P := P) (I := I) g ho hA hB δ).choose_spec.2.2.2.2 (D := D) (L := L)
    fun φ hφ => ⟨hD' φ hφ, fun K hK => ?_⟩
  have h1 := hJ ⟨_, hD' φ hφ⟩
  have h2 := ((hD.eq_iff (jetValue_testSection hΦ hδ (φ := ⟨φ, hφ⟩) hK)
    ⟨D φ, testSections_subset_fasterPart hΦ (hD' φ hφ)⟩).1 rfl).trans
      (jetValue_testSection hΦ hδ h1).symm
  exact h2 ▸ h1.fst_ae_eq

end FurtherProofs.InstantonKnot.Official
