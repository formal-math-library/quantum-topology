/-
The stabilisers of the connections of a surface bundle and their lines.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Families
import Canon.Lemmas.ChernSimons.Prequantum.Gauge
import Canon.Lemmas.ChernSimons.Prequantum.TrivialBundle
import Canon.Lemmas.ChernSimons.Variations
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.SimplyConnected
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Stabilisers

/-!
# The stabilisers of connections

The action of the stabilisers of the connections on a surface bundle on the Chern–Simons lines.

## Main results

* `ChernSimons.actsTrivially_of_simplyConnectedSpace`, `ChernSimons.stabiliser_clauses`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (P : SurfaceBundle I G)

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- For a simply connected group a connection with the smallest stabiliser has a stabiliser that
acts trivially on its line. -/
theorem actsTrivially_of_simplyConnectedSpace [SimplyConnectedSpace G] (A : P.Connection)
    (hA : ∀ φ, P.IsPullback φ A A ↔ P.IsLocallyConstantCentral φ) (φ : P.Gauge)
    (hφ : P.IsPullback φ A A) : ActsTrivially D P φ A :=
  let ⟨_, hs, hsec⟩ := P.exists_smooth_section
  actsTrivially_of_section D hs hsec ((hA φ).1 hφ) A

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- The stabilisers: a flat connection has a character of its stabiliser that is trivial on the
transformations homotopic to the identity, the locally constant central transformations fix every
connection, and the connections with the smallest stabiliser acting trivially are gauge
invariant. -/
theorem stabiliser_clauses :
    (∀ A : P.Connection, A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
        ∃ χ : P.Gauge → Circle,
          (∀ φ, P.IsPullback φ A A →
            IsGaugeLift D P φ (A' := A) (A := A) ((χ φ : ℂ) • LinearMap.id)) ∧
          (∀ φ ψ θ : P.Gauge, P.IsPullback φ A A → P.IsPullback ψ A A →
            (∀ q, θ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) →
              χ θ = χ φ * χ ψ) ∧
          ∀ φ, P.IsStabiliserHomotopic A φ → χ φ = 1) ∧
      (∀ φ : P.Gauge, P.IsLocallyConstantCentral φ → ∀ A, P.IsPullback φ A A) ∧
      (SimplyConnectedSpace G → ∀ A : P.Connection,
        A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
        (∀ φ, P.IsPullback φ A A ↔ P.IsLocallyConstantCentral φ) →
          ∀ φ, P.IsPullback φ A A → ActsTrivially D P φ A) ∧
      ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ flatStar D P → A' ∈ flatStar D P :=
  ⟨fun A hA => exists_stabiliserPhase D A hA, fun _ hφ A => hφ.isPullback A,
    fun _ A _ hA => actsTrivially_of_simplyConnectedSpace D P A hA,
    fun _ _ _ h hA => SurfaceBundle.mem_flatStar_of_isPullback h hA⟩

end ChernSimons
