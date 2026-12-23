/-
Images of doubly primitive knots under diffeomorphisms of the 3-sphere.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold3.StabilisationImage

/-!
# Images of doubly primitive knots

A homeomorphism carries a primitive curve of a subset to a primitive curve of its image, so a
diffeomorphism of the 3-sphere, for instance a reflection, carries doubly primitive knots to
doubly primitive knots.

## Main results

* `Manifold3.IsPrimitiveCurve.mapDiffeo`: the image of a primitive curve is a primitive curve.
* `Knot.IsDoublyPrimitive.mapDiffeo`: the image of a doubly primitive knot is doubly primitive.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A diffeomorphism carries a primitive curve of a subset to a primitive curve of its image. -/
theorem IsPrimitiveCurve.mapDiffeo {H : Set M} {k : Knot.Link (𝓡 3) M 1}
    (h : IsPrimitiveCurve H k) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsPrimitiveCurve (Φ '' H) (k.mapDiffeo Φ) := by
  obtain ⟨hk, ι, b, i, hb⟩ := h
  let e : H ≃ₜ (Φ '' H : Set N) := Φ.toHomeomorph.image H
  refine ⟨fun t => ⟨k 0 t, hk t, rfl⟩, ι, b.map (MulEquiv.ofBijective
    (FundamentalGroup.map (e : C(H, (Φ '' H : Set N))) ⟨k 0 0, hk 0⟩)
    (FundamentalGroup.map_homeomorph_bijective e _)), i, ?_⟩
  rw [FreeGroupBasis.map_apply, hb]
  rfl

end Manifold3

namespace Knot

/-- A diffeomorphism of the 3-sphere carries a doubly primitive knot to a doubly primitive
knot. -/
theorem IsDoublyPrimitive.mapDiffeo
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsDoublyPrimitive K)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsDoublyPrimitive (K.mapDiffeo Φ) := by
  obtain ⟨H₁, H₂, k, hH, hKk, h₁, h₂⟩ := hK
  exact ⟨Φ '' H₁, Φ '' H₂, k.mapDiffeo Φ, hH.image Φ, hKk.map _ _ _ _, h₁.mapDiffeo Φ,
    h₂.mapDiffeo Φ⟩

end Knot

end
