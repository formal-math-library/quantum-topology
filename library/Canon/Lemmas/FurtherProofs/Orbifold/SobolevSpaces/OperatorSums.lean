/-
Sums of operators on the weighted Sobolev spaces over the cylinder on a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Operators

/-!
# Operators between two operators on the weighted Sobolev spaces

Two operators on smooth sections over the cylinder on a closed bifold which are realised by
operators on the sections of class `L²_1` extend to the weighted Sobolev spaces.  So do the
operators on the line through them.

## Main result

* `FurtherProofs.Orbifold.Official.realises_extend_add_smul`
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Module InstantonWeb InstantonFloer.Admissible
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (IsSlowSpace)
open FurtherProofs.InstantonKnot.Official (testSections_subset testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

private theorem add_smul_sub_apply_eq {V W E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L L' : W →L[ℝ] E} (f : V →ₗ[ℝ] E) {w : W} {u v : V} (h : L w = f u) (h' : L' w = f v) (r : ℝ) :
    (L + r • (L' - L)) w = f (u + r • (v - u)) := by
  simp [h, h']

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B)

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable {T : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
  {hT : SolvableOperator T} (hΦ : IsSlowSpace hT (orientingPath g ho hA hB) 0) {δ : ℝ}
  (hδ : 0 < δ)

/-- **The operators on the line** through two operators on smooth sections which are realised over
the cylinder are realised on the Sobolev spaces. -/
theorem realises_extend_add_smul {D D' : (ℝ → FramePair A) → ℝ → FramePair A}
    {L L' : PairJets g ho hA hB →L[ℝ] PairValues g ho hA}
    (h : (IsSlowSpace.fasterSpaces hΦ hδ).Realises D L)
    (h' : (IsSlowSpace.fasterSpaces hΦ hδ).Realises D' L')
    (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hD' : ∀ φ ∈ testSections P, D' φ ∈ testSections P) (r : ℝ) :
    (sobolevRealisation g ho hA hB δ).Realises (extend P δ fun u => D u + r • (D' u - D u))
      (L + r • (L' - L)) := by
  obtain ⟨J, -, hJ, -⟩ := exists_weightedTestJet (P := P) g ho hA hB δ
  refine (exists_realisation (P := P) g ho hA hB δ).choose_spec.2.2.2.2 fun φ hφ => ?_
  let u : testSubmodule P := ⟨D φ, hD φ hφ⟩
  let v : testSubmodule P := ⟨D' φ, hD' φ hφ⟩
  refine ⟨(u + r • (v - u)).2, fun K hK => ?_⟩
  have key {D : (ℝ → FramePair A) → ℝ → FramePair A}
      {L : PairJets g ho hA hB →L[ℝ] PairValues g ho hA}
      (h : (IsSlowSpace.fasterSpaces hΦ hδ).Realises D L) (hD : D φ ∈ testSections P) :
      L K = (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (J ⟨D φ, hD⟩) :=
    ((h.eq_iff (jetValue_testSection hΦ hδ (φ := ⟨φ, hφ⟩) hK)
      ⟨D φ, testSections_subset_fasterPart hΦ hD⟩).1 rfl).trans
        (jetValue_testSection hΦ hδ (hJ ⟨_, hD⟩)).symm
  have h1 := add_smul_sub_apply_eq
    ((quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue.toLinearMap ∘ₗ J)
    (u := u) (v := v) (key h u.2) (key h' v.2) r
  exact h1 ▸ (hJ (u + r • (v - u))).fst_ae_eq

end FurtherProofs.Orbifold.Official
