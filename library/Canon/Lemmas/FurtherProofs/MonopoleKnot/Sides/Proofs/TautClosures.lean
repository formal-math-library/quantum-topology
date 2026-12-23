/-
Sutured instanton and monopole homology of taut sutured manifolds, from the laws of both theories.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Exists
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.PlanarClosures

/-!
# Taut sutured manifolds have non-trivial sutured homology

The theorem for both homologies of a taut balanced sutured manifold, from the laws of instanton and
of monopole homology.

## Main result

* `FurtherProofs.MonopoleKnot.Sides.nontrivial_of_isTaut_of_laws`
-/

open scoped Manifold ContDiff
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

/-- **Taut sutured manifolds have non-trivial homology**, if both theories obey their laws. -/
theorem nontrivial_of_isTaut_of_laws (L : InstantonKnot.Laws) (L' : Laws)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    (γ : Sutured.SuturedManifold o) (hγ : γ.IsBalanced) (hT : γ.IsTaut) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
        (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY),
        2 ≤ C.genus →
          (¬ ∃ D : Set Y, Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ (∀ y ∈ D, C.dual y = 1) ∧
            C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ D) →
          (∀ w, IsOddCurve C w →
            (∃ a : FloerData oY w, Nonempty (OrientationData a)) ∧
              ∀ (a : FloerData oY w) (d : OrientationData a),
                d.suturedHomology C.fibreSurface ≠ ⊥) ∧
          ((∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V) ∧
            ∀ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V → Nontrivial V) := by
  refine ⟨GaugeAnalysis.Closure.exists_closure_genus_curve γ hγ, fun Y _ _ _ _ _ oY C hg hD => ?_⟩
  have := InstantonKnot.connectedSpace_of_isBalanced C hγ
  exact ⟨fun w h => have hw := h.meetsOddly
      ⟨L.exists_data (.ofClosure C hw InstantonKnot.isCircleMap_neg_one),
        fun a d => suturedHomology_ne_bot_of_isTaut L hT hγ C hg hD hw d⟩,
    L'.exists_isMonopoleHomology C hg (C.isConnected_surface hγ.2.2),
    fun V hV => nontrivial_monopoleHomology_of_isTaut L' hT hγ C hg hD hV⟩

end FurtherProofs.MonopoleKnot.Sides
