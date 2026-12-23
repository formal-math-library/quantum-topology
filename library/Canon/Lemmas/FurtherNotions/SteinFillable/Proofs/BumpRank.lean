/-
The hat homologies of all diagrams of a longitude that winds forth and back have one dimension.
-/
import Canon.Lemmas.FloerTheory.HatInvariance.Proofs.Closed
import Canon.Lemmas.FurtherNotions.SteinFillable.Proofs.BumpPosition

/-!
# The hat rank of the diagrams of a bump

On the surface of a tube frame the lower circles and the longitude that winds `n` times forth and
back are a diagram of the surgered manifold, for every `n` and every basepoint between the turns.
So the hat homologies of those that are admissible have one dimension, whatever `n` is.

## Main results

* `FurtherNotions.SteinFillable.exists_finrank_eq`: the hat rank of a closed manifold.
* `FurtherNotions.SteinFillable.isDiagramOf_bumpPair`: the diagrams of the surgered manifold.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SteinFillable

/-- **The hat rank of a closed manifold.**  For every admissible diagram with one basepoint the hat
differential has square zero and homology of one dimension, for generic paths. -/
theorem exists_finrank_eq {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ r : ℕ, ∀ D : PointedDiagram, D.k = 1 → D.IsDiagramOf o → D.IsAdmissible →
      ∀ A : AnalyticData D, A.HoldsForGenericPath fun J =>
        D.hatDifferential J ∘ₗ D.hatDifferential J = 0 ∧
          Module.finrank (ZMod 2) (differentialHomology (D.hatDifferential J)) = r := by
  obtain ⟨V, _, _, -, hV⟩ := FloerTheory.HatInvariance.exists_homology_hatBoundaryMap o
  refine ⟨Module.finrank (ZMod 2) V, fun D hk hD hadm A => ?_⟩
  obtain ⟨G, hG, hd, hJ⟩ := hV D hk hD hadm A
  exact ⟨G, hG, hd, fun J hJ' => ⟨(hJ J hJ').1, (hJ J hJ').2.some.finrank_eq⟩⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T T' : Knot.Tube K}
  {t : ℕ} {φ : Fin t → E3 → X.carrier} {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z] [IsManifold (𝓡 2) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 2) Z} {C : Z × ℝ → X.carrier}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Z} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- **The diagrams of a bump** are diagrams of the surgered manifold for the opposite
orientation. -/
theorem isDiagramOf_bumpPair (E : DualTube X X₀ T) {v : ℂ} (hv : v ≠ 0)
    (hT : ∀ s w, T' 0 (s, w) = T 0 (s, v * starRingEnd ℂ w))
    (W : IsTubeFrame T' φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar (-X.orientation) T' φ oZ C) (hφ : IsTunnelCharts T'.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T' φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oZ Φ) {n : ℕ} {w : S}
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core) :
    ((F.bumpTriple n hw).pair 0 1 (by decide)).IsDiagramOf (-X₀.orientation) :=
  ⟨_, _, _, isComplexHeegaardDiagram_wound E hv hT W h hφ hH hoS hΦ (F.isWoundProfile_bumpShift n)
    (fun _ => bumpShift_eq_zero) fun hm => hw (Or.inl hm)⟩

end FurtherNotions.SteinFillable

end
