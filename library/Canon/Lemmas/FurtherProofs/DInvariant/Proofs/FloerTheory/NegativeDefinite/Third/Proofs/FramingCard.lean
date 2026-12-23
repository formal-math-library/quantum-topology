import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.FramingOrder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.SpinClassCard

/-!
# The framing and the numbers of structures

A positive rational framing of a tube in a rational homology sphere `M` whose surgery with
coefficient `0 / 1` is a rational homology sphere `N` is the number of `Spin^c` structures of `N`
over that of `M`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.framing_mul_natCard`: the ratio.
-/

open scoped Manifold ContDiff

open Manifold3 AlgebraicTopology SingularSimplex

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

/-- **The framing and the structures.** -/
theorem framing_mul_natCard (hM : IsRationalHomologySphere (𝓡 3) M)
    (hN : IsRationalHomologySphere (𝓡 3) N)
    (h₀ : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN)
    (hT : T.PreservesOrientation oM) {a : ℚ} (hpos : 0 < a)
    (ha : ∀ g ∈ SingularCochain.oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = T 0 (2 * Real.pi * t, 1)) →
      (∀ t : unitInterval,
        (m t : M) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      g (ofPath l) = a * g (ofPath m)) :
    a * (Nat.card (Manifold.VectorFieldClass (𝓡 3) M) : ℚ) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N) := by
  rw [(finite_and_natCard_vectorFieldClass oM hM).2, (finite_and_natCard_vectorFieldClass oN hN).2,
    ← abs_framing_mul_order hM hN h₀ hT ha, abs_of_pos hpos]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
