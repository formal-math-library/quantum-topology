/-
The image of a maximal cut system of smooth curves under a diffeomorphism.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap

/-!
# Cut systems under diffeomorphisms

A maximal cut system of smooth curves on a closed connected oriented surface gives a cut system,
the set of the isotopy classes of its curves.  A diffeomorphism acts on both.

## Main result

* `Published2.Links.Surface.toCutSystem_map`: the two actions agree.
-/

open Set Surface
open scoped Manifold ContDiff

namespace Published2.Links.Surface

variable {F F' : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] [TopologicalSpace F'] [T2Space F']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F'] [CompactSpace F']
  [ConnectedSpace F'] {n : ℕ}

/-- **The image of a cut system.**  For every diffeomorphism `φ` of closed connected oriented
surfaces and every maximal cut system `x` of smooth curves the cut system of the image
`Canon.CutVertex.map x φ` is the official image `Surface.CutSystem.map` of the cut system of
`x`. -/
theorem toCutSystem_map (o : Canon.ManifoldOrientation (𝓡 2) F)
    (o' : Canon.ManifoldOrientation (𝓡 2) F') (x : Canon.CutVertex n F) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    (x.map φ).toCutSystem o' = (x.toCutSystem o).map φ.toHomeomorph := by
  have h (i : Fin n) : ((x.map φ).curve i).curveClass =
      CurveClass.map φ.toHomeomorph (x.curve i).curveClass :=
    CurveClass.mk_eq_mk_iff.2 (Canon.CutVertex.range_map_curve x φ i ▸ .refl _)
  exact CutSystem.ext ((congrArg range (funext h)).trans (range_comp _ _))

end Published2.Links.Surface
