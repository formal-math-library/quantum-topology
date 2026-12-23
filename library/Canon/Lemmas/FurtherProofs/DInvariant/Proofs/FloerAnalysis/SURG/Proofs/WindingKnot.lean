import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.CoreDiagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TubeFrame

/-!
# The diagram of the knot

The knot is isotopic in its tube to a section over the parallel of the frame that leaves the tube
between the two basepoints and stays inside elsewhere.  The two discs between this section and
the parallel show that the lower circles and the cores of the frame, with the basepoints on the
two sides of the meridian, are a doubly pointed diagram of the knot.

## Main definitions and results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.IsTubeFrame.isDiagramOf_tripleW_core`: the
  diagram of the manifold. -/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

section Manifold

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

omit [Nonempty S] in
/-- The lower circles and the cores with any basepoint off them. -/
theorem IsTubeFrame.isSmoothDiagram_core (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {p : S}
    (hp : p ∉ circleSet F.lower ∪ circleSet F.core) :
    IsSmoothDiagram oY (t + 1) 1 oX C (tunnelExterior T φ)
      (tunnelBody T φ) (fun i => Φ ∘ F.lower i) (fun j => Φ ∘ F.core j)
      ![Φ p] := by
  exact h.isSmoothDiagram_of_cores ho hφ hH
    (fun θ => W.band_notMem_feet a₀ θ (by rw [sub_self, abs_zero]; exact
      (mul_pos two_pos W.pos).le))
    F.lower_isSmoothEmbedding F.lower_disjoint F.lower_isPreconnected W.lower_disc
    F.isSmoothEmbedding_core W.level_core F.crosses_lower_core hp

/-- **The diagram of the manifold**: in the triple with `w` the lower circles and the cores
present the manifold of the knot. -/
theorem IsTubeFrame.isDiagramOf_tripleW_core (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C) (ho : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (a b : ℕ) :
    ((F.tripleW a b).pair 0 2 (by decide)).IsDiagramOf oY := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hd := (W.isSmoothDiagram_core h ho hφ hH (p := F.wPoint) fun hm =>
    hm.elim (F.notMem_lower (by norm_num))
      (F.notMem_core (by norm_num) (by norm_num))).isComplexHeegaardDiagram hoS hΦ
  rw [show level C ∘ ![Φ F.wPoint] = fun _ : Fin 1 => level C (Φ F.wPoint) from
    funext fun m => by rw [Subsingleton.elim m 0]; rfl] at hd
  exact ⟨tunnelExterior T φ, tunnelBody T φ,
    (level (IsSmoothDiagram.pullCollar (S := S) Φ C) : S → Y), hd⟩

end Manifold

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
