/-
In an L-space the operators of the basepoints, one for each, carry cycles to boundaries.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.HatNonzero
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.CoefficientMaps
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.LSpaceWidth
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.SquareVanishes

/-!
# The operators of the basepoints on an L-space

On a diagram with `k` basepoints the discs that pass once over one basepoint and over no other one
give an operator on the hat complex, which raises the degree by one and commutes with the
differential.  The hat homology of an L-space has width `k - 1`, so a composite of `k` of these
operators carries homogeneous cycles to boundaries.

## Main results

* `FurtherProofs.TautFoliation.holdsForGenericPath_exists_cycle`: there is hat homology.
* `FurtherProofs.TautFoliation.holdsForGenericPath_prod_apply_mem_range`: the composites.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BDC FloerAnalysis.Link Module MvPolynomial
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherProofs.TautFoliation

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : PointedDiagram}

/-- **There is hat homology**: on a diagram of positive genus of an L-space some cycle is no
boundary, whatever the number of basepoints. -/
theorem holdsForGenericPath_exists_cycle (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hL : IsLSpace Y) (hD : D.IsDiagramOf o) (hadm : D.IsAdmissible) (hg : 0 < D.genus)
    (A : AnalyticData D) : A.HoldsForGenericPath fun J =>
      ∃ v, D.hatDifferential J v = 0 ∧ v ∉ LinearMap.range (D.hatDifferential J) := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨h0, V₀, _, _, hV₀, hrank⟩ := hL
  obtain ⟨G, hk, -, hA, hG, hnice⟩ := INV.exists_isNiceDiagram o
  obtain ⟨B⟩ := Diag.nonempty_analyticData G
  obtain ⟨V, _, _, hV⟩ := INV.exists_isHomologyOfDiagrams (o := o) moveInputs
    (areJoinedByAdmissibleMoves Y o)
  obtain ⟨J, h1, ⟨e⟩⟩ := INV.exists_and B.toNearlySymmetricData
    (Surgery.isHatRank_of_isHatHomology (o := o) moveInputs (areJoinedByAdmissibleMoves Y o)
      countsPolygons_of_nice (fun _ => CodeCells.indexOneDomainsArePolygons) hV₀ G hk hG hA B)
    (hV G.genus G rfl hk hG hA B)
  have hpos : 0 < finrank (ZMod 2) V := by rwa [← e.finrank_eq, h1, hrank]
  obtain ⟨T, hT, hd, hP⟩ := INV.isHomologyOfDiagrams_tensor
    (INV.towerCount moveInputs fun D A hD => BP.countsAsNice_proved D hD A)
    (INV.towerReduction moveInputs o) (Diag.isNull_of_isRationalHomologySphere hY)
    (areJoinedByAdmissibleMoves Y o) hk hA hG hnice hV hg D rfl rfl hD hadm A
  refine ⟨T, hT, hd, fun J hJ => ?_⟩
  obtain ⟨e⟩ := hP J hJ
  have : Nontrivial (V ⊗[ZMod 2] ((Fin (D.k - 1) → Bool) → ZMod 2)) :=
    Module.nontrivial_of_finrank_pos (R := ZMod 2)
      (by simp [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card, hpos])
  exact INV.exists_cycle_of_nontrivial
    (INV.hatFloerHomology_diagram_eq D J.1 ▸ e.toEquiv.nontrivial)

/-- **The operators of the basepoints on an L-space**: on a diagram of positive genus with at least
two basepoints a composite of as many operators as there are basepoints carries homogeneous cycles
to boundaries. -/
theorem holdsForGenericPath_prod_apply_mem_range
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hL : IsLSpace Y) (hD : D.IsDiagramOf o)
    (hadm : D.IsAdmissible) (hg : 0 < D.genus) (hk : 2 ≤ D.k) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∀ (l : List (Fin D.k)) (u : D.Generator →₀ ZMod 2),
      D.k ≤ l.length → D.hatDifferential J u = 0 →
      (∀ x ∈ u.support, ∀ y ∈ u.support, D.HasDegreeDifference x y 0) →
        (l.map fun i => coefficientMap (minusDifferential (range ∘ D.lower) (range ∘ D.upper) D.w J)
          (Finsupp.single i 1)).prod u ∈ LinearMap.range (D.hatDifferential J) := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : Finite D.Generator := D.finite_generator
  let P : LinkPointed D.k := ⟨D, D.w, D.w, D.w_injective, rfl⟩
  obtain ⟨gr, hgr⟩ := exists_isMaslovRule hD (Diag.isNull_of_isRationalHomologySphere hY)
  obtain ⟨T, hT, hd, hP⟩ := holdsForGenericPath_and (holdsForGenericPath_and
    (P.holdsForGenericPath_isGood A) (holdsForGenericPath_exists_cycle hY hL hD hadm hg A))
    (holdsForGenericPath_hasWidth hY hL hD hadm hg A)
  refine ⟨T, hT, hd, fun J hJ l u hl hu hh => ?_⟩
  obtain ⟨⟨hJ, v, hv, hne⟩, hw⟩ := hP J hJ
  have hhat : D.hatDifferential J.1 = coefficientMap (P.differential J.1) 0 :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
      (hatDifferential_apply (P := P) hgr J.1 x y).trans
        (coefficientMap_single_apply (δ := P.differential J.1) 0 x y).symm)
  rw [hhat] at hw hu ⊢
  refine hw.prod_apply_mem_range (differential_comp_self (P := P) hadm hgr hk hJ hv hne hJ)
    (fun _ _ _ _ _ h h' => h.trans h') (fun i x y h => ?_) hu hh (by omega)
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, h1, ⟨-, hn⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((coeff_minusDifferential_apply (J := J.1) (sub_eq_maslovDifference (P := P) hgr) x y
      (Finsupp.single i 1)).symm.trans_ne h)
  have := PointedDiagram.HasDegreeDifference.symm (D := D) (x := x) (y := y)
    ⟨φ, 1, fun j => (Finsupp.single i 1 : Fin D.k →₀ ℕ) j, h1, fun j => (hn j _).2 rfl, rfl⟩
  simpa [maslovDifference, Finsupp.single_apply] using this

end FurtherProofs.TautFoliation

end
