/-
The smooth diagrams of the fillings of a knot.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.OneBasepoint
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.SurfaceCollar

/-!
# Diagrams of fillings

The surface of a tube with tunnels, lower circles which bound singular discs of the exterior and
upper circles which bound discs of the upper piece of a filling give a smooth diagram of that
filling with one basepoint.  One family of lower circles serves in every filling.

## Main results

* `FloerAnalysis.Surgery.SurfaceCollar.exists_lowerCircles`.
* `FloerAnalysis.Surgery.SurfaceCollar.isSmoothDiagram`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.SurfaceCollar

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} (h : SurfaceCollar oY T φ oX C)

include h

/-- **Lower circles of all fillings.**  The meridians of the exterior, moved off given points and
across given circles. -/
theorem exists_lowerCircles (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {ι : Type*} [Finite ι]
    {b : ι → Circle → X} (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b j)) {P : Set X}
    (hP : P.Finite) :
    ∃ a : Fin (t + 1) → Circle → X,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i)) ∧
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      IsConnected (⋃ i, range (a i))ᶜ ∧
      (∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) (level C '' range (a i))) ∧
      (∀ i, Disjoint (range (a i)) P) ∧
      (∀ i j s t, a i s = b j t →
        ((starRingEnd ℂ) (HeegaardFloer.velocity (Φ.symm ∘ a i) s) *
          HeegaardFloer.velocity (Φ.symm ∘ b j) t).im ≠ 0) ∧
      ∀ i j s t, a i s = b j t → ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
        a i s ∈ c.source ∧ c (a i s) = 0 ∧ (∀ᶠ z in 𝓝 (a i s), z ∈ range (a i) ↔ c z 1 = 0) ∧
          ∀ᶠ z in 𝓝 (a i s), z ∈ range (b j) ↔ c z 0 = 0 :=
  exists_lower_circles hH h.isLocalDiffeomorph h.injective h.mem_exterior_iff
    (h.range_level.trans (frontier_tunnelExterior hφ).symm) Φ hb hP

variable {p q r s : ℤ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The diagram of a filling.** -/
theorem isSmoothDiagram (F : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {a b : Fin (t + 1) → Circle → X}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i))
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b j))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hac : IsConnected (⋃ i, range (a i))ᶜ) (hbc : IsConnected (⋃ j, range (b j))ᶜ)
    (haD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) (level C '' range (a i)))
    (hbD : ∀ j, ∃ D : closedBall (0 : ℂ) 1 → M, Continuous D ∧ range D ⊆ F.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = F.extend (level C (b j u)))
    (hchart : ∀ i j s t, a i s = b j t → ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
      a i s ∈ c.source ∧ c (a i s) = 0 ∧ (∀ᶠ z in 𝓝 (a i s), z ∈ range (a i) ↔ c z 1 = 0) ∧
        ∀ᶠ z in 𝓝 (a i s), z ∈ range (b j) ↔ c z 0 = 0)
    {w : X} (hw : w ∉ (⋃ i, range (a i)) ∪ ⋃ j, range (b j)) :
    IsSmoothDiagram oM (t + 1) 1 oX (F.extend ∘ C) (F.lowerBody φ) (F.upperBody φ) a b ![w] := by
  refine isSmoothDiagram_one
    (Bridge.isHeegaardSplitting_of_smooth (F.isSmoothHeegaardSplitting hφ hH))
    (h.isLocalDiffeomorph_comp F) (h.injective_comp F) (h.preserves_comp F)
    (h.mem_lowerBody_iff F) (h.mem_upperBody_iff F hφ) (h.range_level_comp F hφ) ha hb had hbd hac
    hbc (fun i => ?_) hbD hchart hw
  have hι : Topology.IsEmbedding (level C) :=
    (Continuous.isClosedEmbedding (contMDiff_level h.isLocalDiffeomorph).continuous
      fun _ _ e => congrArg Prod.fst (h.injective e)).isEmbedding
  obtain ⟨D, hD, hDT, hDu⟩ := haD i _ (hι.comp (ha i).isEmbedding) (range_comp _ _)
  refine ⟨F.extend ∘ D, continuous_iff_continuousAt.2 fun z =>
    (F.isLocalDiffeomorphAt_extend
      (tunnelExterior_subset_complement (hDT z))).contMDiffAt.continuousAt.comp hD.continuousAt,
    range_subset_iff.2 fun z => mem_image_of_mem _ (hDT z), fun z u hz => ?_⟩
  exact congrArg F.extend (hDu z u hz)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.SurfaceCollar

end
