/-
The width of the hat homology of an L-space with any number of basepoints.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FloerAnalysis.INV.Proofs.NiceReference
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Assembly
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatBridge
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.HeegaardFloer.Proofs.EulerDiagram
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.MaslovRule
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.TowerWidth

/-!
# The width of an L-space

The hat homology of a diagram of an L-space with one basepoint has dimension one in every
`Spin^c` structure, so its width is zero.  With `k` basepoints the width is at most `k - 1`.

## Main results

* `FurtherProofs.TautFoliation.exists_hasWidth_zero`: one basepoint.
* `FurtherProofs.TautFoliation.holdsForGenericPath_hasWidth`: several basepoints.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BDC Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **An L-space has a diagram with one basepoint of width zero.** -/
theorem exists_hasWidth_zero (o : Manifold.Orientation (𝓡 3) Y)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hL : IsLSpace Y) :
    ∃ (G : PointedDiagram) (B : AnalyticData G), G.k = 1 ∧ G.IsDiagramOf o ∧ G.IsAdmissible ∧
      B.HoldsForGenericPath fun J => HasWidth (G.hatDifferential J) G.HasDegreeDifference 0 := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨D, hg, -⟩ := exists_analyticDiagram_genus_pos o
  have hd : 0 < D.genus + 1 - 1 := hg
  set G := AnalyticBridge.pointed D hd
  have hG : G.IsDiagramOf o := ⟨D.lowerBody, D.upperBody, D.inclusion, D.isDiagram⟩
  have hadm : G.IsAdmissible := hG.isAdmissible_of_isRationalHomologySphere rfl hY
  obtain ⟨gr, hgr⟩ := exists_isMaslovRule hG (Diag.isNull_of_isRationalHomologySphere hY)
  obtain ⟨a, b, u, lab, -, -, hfin, hcard, hlab, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hY D hg
  obtain ⟨-, V, _, _, hV, hrank⟩ := hL
  have hr := Surgery.isHatRank_of_isHatHomology (o := o) moveInputs (areJoinedByAdmissibleMoves Y o)
    countsPolygons_of_nice (fun _ => CodeCells.indexOneDomainsArePolygons) hV G rfl hG hadm
    (AnalyticBridge.data D hd)
  have hs : (AnalyticBridge.data D hd).HoldsForGenericPath fun J =>
      G.hatDifferential J ∘ₗ G.hatDifferential J = 0 := by
    obtain ⟨S, h1, h2, hS⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved G hadm
      (AnalyticBridge.data D hd)
    exact ⟨S, h1, h2, fun J hJ => (hS J hJ).2.2.1⟩
  obtain ⟨S, h1, h2, hS⟩ := Link.holdsForGenericPath_and hs hr
  refine ⟨G, AnalyticBridge.data D hd, rfl, hG, hadm, S, h1, h2, fun J hJ => ?_⟩
  obtain ⟨hsq, hfr⟩ := hS J hJ
  have : Finite G.Generator := G.finite_generator
  refine hasWidth_zero hsq (lab := lab) (gr := gr) hodd (fun x y m h => ?_)
    (fun x y hy => PointedDiagram.hasDegreeDifference_of_mem_support hy) ?_
  · obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := h
    exact ⟨(hlab x y).1 ⟨φ⟩, hgr x y φ μ nw hμ hn⟩
  · rw [hcard, ← hrank, ← hfr]
    exact (congrArg (fun X : ModuleCat (ZMod 2) => finrank (ZMod 2) X)
      (INV.hatFloerHomology_diagram_eq G J.1)).ge

/-- **The width of an L-space**: the hat homology of an admissible diagram of positive genus with
`k` basepoints has width at most `k - 1`. -/
theorem holdsForGenericPath_hasWidth (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hL : IsLSpace Y) {D : PointedDiagram} (hD : D.IsDiagramOf o) (hadm : D.IsAdmissible)
    (hg : 0 < D.genus) (A : AnalyticData D) : A.HoldsForGenericPath fun J =>
      HasWidth (D.hatDifferential J) D.HasDegreeDifference (D.k - 1) := by
  obtain ⟨G₀, B₀, hk₀, hG₀, hA₀, hw₀⟩ := exists_hasWidth_zero o hY hL
  obtain ⟨G, hk, -, hA, hG, hnice⟩ := INV.exists_isNiceDiagram o
  obtain ⟨B⟩ := Diag.nonempty_analyticData G
  obtain ⟨D₁, h1, -, ho, h⟩ := INV.exists_freeTower D hadm hg
  have hD₁ := ho o hD
  have hA₁ := hD₁.isAdmissible_of_isRationalHomologySphere h1 hY
  obtain ⟨F, hF, hFk, hj⟩ := h hA₁
  obtain ⟨A'⟩ := Diag.nonempty_analyticData F
  have key := holdsForGenericPath_hasWidth_of_joined moveInputs hj A A'
    (holdsForGenericPath_hasWidth_of_isFreeTower moveInputs
      (fun D A hD => BP.countsAsNice_proved D hD A) hF
      (areJoinedByAdmissibleMoves Y o D₁ G h1 hk hD₁ hG hA₁ hA) hnice B
      (holdsForGenericPath_hasWidth_of_joined moveInputs
        (areJoinedByAdmissibleMoves Y o G G₀ hk hk₀ hG hG₀ hA hA₀) B B₀ hw₀) A')
  rwa [hFk, h1, zero_add, Nat.cast_one] at key

end FurtherProofs.TautFoliation

end
