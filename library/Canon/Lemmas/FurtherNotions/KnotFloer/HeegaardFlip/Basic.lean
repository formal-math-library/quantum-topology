/-
The map that Heegaard moves induce between the two models of `CF⁺` of a doubly pointed diagram.
-/
import Canon.Manifold.CompactIsotopy
import Canon.StatementNotions.ChainNaturality

/-!
# The flip of Heegaard moves

A Heegaard diagram `(Σ, α, β, w, z)` with two basepoints gives a knot complex, whose quotients
`C{i ≥ 0}` and `C{j ≥ 0}` are the complexes `CF⁺` of the one three-manifold for the diagrams
`(Σ, α, β, w)` and `(Σ, α, β, z)`.  Heegaard moves lead from the second diagram to the first, and
their maps give a homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}`.

## Main definitions

* `FurtherNotions.KnotFloer.IsSecondReading m n`: the vertices `m` and `n` are one diagram, read with
  two basepoints.
* `FurtherNotions.KnotFloer.IsHeegaardFlip m n φ`: `φ` is a map that Heegaard moves from `m` to `n`
  induce.
-/

open FloerAnalysis HeegaardFloer StatementNotions
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

variable {X : BasedThreeManifold} {s : X.SpinClass} {p : X.carrier}

/-- The vertex `m` is the diagram of the vertex `n` *read with a second basepoint*: the surface, the
circles, the analytic data and the path of almost complex structures are those of `n`, and only the
basepoint is another point of the surface. -/
def IsSecondReading (m : FloerVertex { X with basepoint := p } .plus s)
    (n : FloerVertex X .plus s) : Prop :=
  ∃ z hz hm, (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
    ⟨{ n.diagram with basepoint := z, isDiagram := hz, basepoint_mem_marked := hm }, n.path⟩

/-- The map `φ` from `CF⁺(Σ, α, β, z)` to `CF⁺(Σ, α, β, w)`, that is from `C{j ≥ 0}` to `C{i ≥ 0}`,
is *induced by Heegaard moves*: an isotopy of the three-manifold carries the diagram to one that has
`w` in the place of `z`, Heegaard moves lead from there back to `(Σ, α, β, w)`, and `φ` is chain
homotopic to the identification of the generators followed by the map of the moves. -/
def IsHeegaardFlip (m : FloerVertex { X with basepoint := p } .plus s) (n : FloerVertex X .plus s)
    (φ : m.Chains →ₗ[ZMod 2] n.Chains) : Prop :=
  IsSecondReading m n ∧
    ∃ (ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (k : FloerVertex X .plus s)
      (h : m.diagram.Surface ≃ₜ k.diagram.Surface) (Φ : k.Chains →ₗ[ZMod 2] n.Chains),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
        IsTransport (X := { X with basepoint := p }) (ψ 1) m.diagram m.path k.diagram k.path h ∧
        IsNaturalityMap k n Φ ∧ m.AreHomotopic n φ (Φ ∘ₗ levelMap (pointCoefficient
          fun (x : m.diagram.spinGenerators s) (y : k.diagram.spinGenerators s) =>
            Carries h x.1.1 y.1.1) Flavour.plus.levels)

/-- The three-sphere with a basepoint. -/
noncomputable abbrev sphereAt (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    BasedThreeManifold where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  connectedSpace := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  orientation := Manifold.sphereOrientation 3
  basepoint := w

end FurtherNotions.KnotFloer
