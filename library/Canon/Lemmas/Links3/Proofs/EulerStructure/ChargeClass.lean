/-
The Chern classes of Euler structures that are presented by charges on surgery links.
-/
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup

/-!
# Chern classes presented by charges

For a surgery presentation of a three-manifold with a charge, `Manifold3.IsChargeChernClass` says
that the charge presents a given Euler structure and that a given class of first homology is the
Chern class of this structure. The proofs use the same relation without the presentation
(`ConjectureProofs.GPPV.HasChargeClass`).

## Main results

* `Published3.Links.hasChargeClass_iff`: the relation holds if some surgery presentation with some
  charge satisfies `Manifold3.IsChargeChernClass`.
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- The class `h` is presented as the Chern class of the Euler structure `σ` if this is so for some
charge `k` on some framed link, given by its tube `Tb`, and some surgery `φ` along this link. -/
theorem hasChargeClass_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M)
    (h : ConjectureProofs.GPPV.H1 M) :
    ConjectureProofs.GPPV.HasChargeClass o σ h ↔
      ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (k : Fin n → ℤ), Manifold3.IsChargeChernClass o Tb φ k σ h :=
  Iff.rfl

end Published3.Links
