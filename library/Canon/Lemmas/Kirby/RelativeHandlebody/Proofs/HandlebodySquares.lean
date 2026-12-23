/-
The squares of the intersection form of a 2-handlebody.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Matrix
import Canon.Lemmas.Kirby.HandlebodyForm
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The signature of a 2-handlebody

The intersection form of the 2-handlebody of a framed link has as many positive and negative squares
as the linking matrix has positive and negative eigenvalues.  Points of the boundary may be left
out.

## Main results

* `Kirby.IsTwoHandlebody.hasSquares`
-/

open AlgebraicTopology Metric Set Topology TopManifold HandleCalculus.Wall
open FarTopology.Rho MixedLemmas MixedLemmas.HalfSolvable
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- **The squares of the intersection form of a 2-handlebody**, some points of the boundary left
out, are those of the linking matrix. -/
theorem IsTwoHandlebody.hasSquares {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) 1 Y]
    {oY : Manifold.Orientation (𝓡∂ 4) Y} (h : IsTwoHandlebody L Y oY) {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {μ : TopManifold.Orientation (2 + 2) X}
    (hμ : Published3.IsTopologicalOrientation oX μ) {g : X → Y}
    (hg : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g) (hgi : Function.Injective g)
    (hgr : (𝓡∂ 4).interior Y ⊆ range g) (ho : oX.Preserves oY g)
    {Q : LinearMap.BilinForm ℤ (H₂ X)} (hQ : ∀ x y, IsIntersectionNumber μ x y (Q x y)) :
    HasSquares Q ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  have hY := h.isTopologicalManifold
  have := hY.2.1
  let f : C(X, Y) := ⟨g, hg.contMDiff.continuous⟩
  obtain ⟨hX, hfi, hf⟩ := h.bijective_push (g := f) hg hgi hgr
  obtain ⟨μY, hμY⟩ := Published3.exists_isTopologicalOrientation oY
  obtain ⟨e, he⟩ := h.exists_linearEquiv_isIntersectionNumber hμY
  refine hasSquares_of_linearEquiv ((LinearEquiv.ofBijective (push₂ f) hf).trans e)
    (L.toLink.linkingMatrix_isSymm L.framing) fun x y => ?_
  exact IsIntersectionNumber.eq hY two_pos (isIntersectionNumber_push hμY hμ hY hX hgi hfi
    (fun p _ => (hg p).mdifferentiableAt (by simp)) (fun p _ => ho p) (hQ x y)) (he _ _)

end Kirby
