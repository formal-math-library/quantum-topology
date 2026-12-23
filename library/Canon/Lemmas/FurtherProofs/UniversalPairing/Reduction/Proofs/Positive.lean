/-
Positivity of the universal pairing from functions which decide blocks.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.GroupTier
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Blocks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.KernelOfBundles

/-!
# Positivity from blocks

A chain of functions of closed three-manifolds which decides the blocks that no finite group tells
apart makes the universal pairing along every surface positive.

## Main results

* `UniversalPairing.self_ne_zero_of_blocks`.
-/

open BordismB Function Metric FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

/-- **Positivity from blocks**: it is enough that functions which do not see the orientation decide
connected irreducible manifolds with the same flat bundles that are bounded by the same
incompressible surface without spheres. -/
theorem self_ne_zero_of_blocks {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    {c : ι → DiffeoClass 3 → ℝ} (hc : ∀ i P, c i P.reverse = c i P)
    (H : ∀ {S : BordismB.ClosedOrientedManifold 2} (A B : SigmaManifold S), Nonempty S.carrier →
      ConnectedSpace A.carrier → ConnectedSpace B.carrier →
      Manifold3.IsIrreducible A.carrier → Manifold3.IsIrreducible B.carrier →
      (∀ p : S.carrier,
        IsEmpty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      (∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p)) →
      (∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) →
      SameBundles (.mk A) (.mk B) → Decides c A B)
    {S : BordismB.ClosedOrientedManifold 2} {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ)}
    (hf : IsUniversalPairing S f) {x : SigmaManifold.Class S →₀ ℂ} (hx : x ≠ 0) : f x x ≠ 0 := by
  obtain ⟨κ, _, _, c', hc', h'⟩ := exists_decides_of_sameBundles c hc
  refine self_ne_zero_of_leadsNegative (blockChain c') hf (fun P Q h => ?_) hx
  obtain ⟨A, rfl⟩ := Quotient.exists_rep P
  obtain ⟨B, rfl⟩ := Quotient.exists_rep Q
  have key : Decides (blockChain c') A B := decides_blockChain hc'
    (fun A B h1 h2 h3 h4 h5 h6 h7 h8 => h' A B (H A B h1 h2 h3 h4 h5 h6 h7 h8))
    (sameKernel_of_sameBundles h)
  exact ⟨key.1, fun h0 => Quotient.sound (key.2 h0)⟩

end UniversalPairing
