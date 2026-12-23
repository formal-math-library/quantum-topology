/-
The product of a closed surface with the circle, with given circles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MarkedTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Rotation

/-!
# Products of a surface with the circle

The product of a closed surface with the circle is a mapping torus.  An odd number of circles over
points of the surface marks a bundle which is odd on the surface.

## Main result

* `FurtherProofs.InstantonKnot.exists_isProductOf`: the product.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.InstantonKnot

/-- **The product of a surface with the circle**, with the circles over the points of `F`. -/
theorem exists_isProductOf {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) {F : Set S}
    (hF : F.Finite) (hF' : Odd F.ncard) : ∃ (P : Marked) (q : S × ℝ → P.Y),
      Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) P.orientation q ∧
        (∀ p t, P.surface (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) ∧
          P.curve = q '' (F ×ˢ univ) ∧ P.IsProductOf g := by
  obtain ⟨P, q, hq, h1, -, h2, -, h3⟩ := exists_marked_of_diffeomorph hS
    (f := Diffeomorph.refl (𝓡 2) S ∞) (o.preserves_diffeomorph_refl) hF hF' (fun _ _ => rfl)
      (e := fun _ => 1) contMDiff_const (fun _ => norm_one) (fun _ => rfl) (.inl rfl)
  rw [union_empty] at h2
  have h4 : univ ×ˢ Ico (0 : ℝ) 1 = {a : S × ℝ | a.2 ∈ Ico (0 : ℝ) (0 + 1)} := by
    ext a
    simp
  refine ⟨P, q, hq, h1, h2, h3, Marked.exists_isRotation ⟨q, hq.isLocalDiffeomorph,
    hq.apply_apply_add_one, ⟨mapsTo_univ _ _, ?_, ?_⟩, h1⟩⟩
  · exact h4 ▸ hq.isPresentation.injOn_Ico 0
  · exact h4 ▸ (hq.isPresentation.image_Ico 0).ge

end FurtherProofs.InstantonKnot
