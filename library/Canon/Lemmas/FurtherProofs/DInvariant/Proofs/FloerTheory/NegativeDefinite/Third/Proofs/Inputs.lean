import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Count
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.SpinClassCard

/-!
# The structures of the third manifold

Let `N` and `Y` be the surgeries with coefficients `0 / 1` and `1 / 1` along a knot of negative
rational framing in a rational homology sphere `M`, with `|H₁(M)| < |H₁(N)|`.  Then `Y` is a
rational homology sphere and the numbers of `Spin^c` structures add.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.natCard_vectorFieldClass_add`: the sum.
-/

open scoped Manifold ContDiff

open Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The structures of the third manifold.**  For a knot of negative rational framing along which
the order of the first homology rises, the surgery with coefficient one is a rational homology
sphere, and its structures and those of `M` are as many as those of `N`. -/
theorem natCard_vectorFieldClass_add (hM : IsRationalHomologySphere (𝓡 3) M)
    (hN : IsRationalHomologySphere (𝓡 3) N)
    (h₀ : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN)
    (h₁ : IsOrientedDehnSurgery oM T (fun _ => 1) (fun _ => 1) oY)
    (hlt : firstHomologyOrder M < firstHomologyOrder N)
    (hsign : ∀ π : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℤ,
      π (torusClass T 0 1) * π (torusClass T 1 0) ≤ 0) :
    IsRationalHomologySphere (𝓡 3) Y ∧
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N) =
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M) +
          Nat.card (Manifold.VectorFieldClass (𝓡 3) Y) := by
  obtain ⟨hY, hsum⟩ := isRationalHomologySphere_and_order_add hM hN h₀ h₁ hlt hsign
  refine ⟨hY, ?_⟩
  rw [(finite_and_natCard_vectorFieldClass oN hN).2, (finite_and_natCard_vectorFieldClass oM hM).2,
    (finite_and_natCard_vectorFieldClass oY hY).2, hsum]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
