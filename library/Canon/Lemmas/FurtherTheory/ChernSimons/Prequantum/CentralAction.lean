/-
The action of the locally constant central gauge transformations on the lines of all connections.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.SimplyConnected

/-!
# Locally constant central gauge transformations along segments

The connections form an affine space and a locally constant central gauge transformation fixes
all of them, so the character by which it acts on their lines does not depend on the connection.

## Main results

* `ChernSimons.ActsTrivially.of_isLocallyConstantCentral`
-/

open Bundle MulOpposite Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {φ : P.Gauge}

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- A locally constant central gauge transformation that acts trivially on the line of one
connection acts trivially on the line of every connection. -/
theorem ActsTrivially.of_isLocallyConstantCentral (hφ : P.IsLocallyConstantCentral φ)
    {B : P.Connection} (hB : ActsTrivially D P φ B) (A : P.Connection) :
    ActsTrivially D P φ A := by
  exact (actsTrivially_iff_apply_comp_eq D (hφ.isPullback A)).2 fun σ F y =>
    apply_comp_eq_of_segment hφ B A y
      (fun s F₀ => (actsTrivially_iff_apply_comp_eq D (hφ.isPullback B)).1 hB s F₀ y) σ F

end ChernSimons
