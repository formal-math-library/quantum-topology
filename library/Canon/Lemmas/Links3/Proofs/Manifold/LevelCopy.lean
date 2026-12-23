import Canon.Published3.Manifold.OrientedLevelSet
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue

/-!
# Levels of handle calculus as oriented level sets

The proofs on invariants of four-manifolds say when a closed oriented three-manifold is the level of
a node of the handle calculus, oriented as the boundary of the lower side. For the nodes with a
regular level this is the official notion of an oriented level set of the cut.
-/

open Module HandleCalculus
open scoped Manifold ContDiff

namespace Published3.Links.LevelCopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- **Levels of nodes.** A closed oriented three-manifold is, by a map `j`, the level of a regular
node in the sense of the proofs exactly when it is the official oriented level set of the cut at the
value `0`. -/
theorem isLevelCopy_iff {N : Cerf.Node M} (hN : N.IsRegular) (o : Manifold.Orientation (𝓡 4) M)
    (Y : Canon.ClosedOrientedManifold 3) (j : Y.carrier → M) :
    IsLevelCopy N o Y j ↔
      IsOrientedLevelSet (Manifold.Orientation.ofOther Y.orientation) j o N.cut 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hs (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (hL : L ≠ 0) : Function.Surjective L :=
      LinearMap.surjective fun h => hL (ContinuousLinearMap.coe_injective h)
    exact ⟨hN.contMDiff_cut, fun x _ hx => ⟨(hN.contMDiff_cut x).mdifferentiableAt (by simp),
      hs _ (hN.mfderiv_ne_zero x hx)⟩, h1, h2, h4, h3, h5, h6⟩
  · intro h
    exact ⟨h.contMDiff, h.isEmbedding, h.range_eq, h.injective_mfderiv, h.finrank_eq,
      h.orientation_iff⟩

end Published3.Links.LevelCopy
