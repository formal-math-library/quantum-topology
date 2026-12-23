/-
The hat complexes of the admissible diagrams of one closed three-manifold are homotopy equivalent.
-/
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.BorderedFloer.BoxTensor.Dimension
import Canon.Lemmas.FloerTheory.HatBoundary.Link
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartOne
import Canon.Lemmas.FloerAnalysis.LINK.GenusZero

/-!
# One hat complex of a closed three-manifold, up to homotopy

Over the field with two elements a differential vector space is homotopy equivalent to its
homology, so the invariance of the hat homology makes the hat complexes of the admissible
diagrams of a closed connected oriented three-manifold homotopy equivalent for generic paths.
This is the last step of the pairing theorem of bordered Floer homology, which compares the
complex of an admissible diagram with that of a glued diagram.

## Main results

* `FloerTheory.HatInvariance.isChainHomotopyEquivalent_of_linearEquiv`: equal homology suffices.
* `FloerTheory.HatInvariance.exists_homology_hatBoundaryMap`: one homology, with squares zero.
* `FloerTheory.HatInvariance.holdsForGenericPath_isChainHomotopyEquivalent`: the invariance.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.HatInvariance

/-- **Complexes with the same homology are homotopy equivalent**, over the field with two
elements. -/
theorem isChainHomotopyEquivalent_of_linearEquiv {U V W : Type*} [AddCommGroup U]
    [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {dV : V →ₗ[ZMod 2] V} {dW : W →ₗ[ZMod 2] W} (hV : dV ∘ₗ dV = 0) (hW : dW ∘ₗ dW = 0)
    (e : differentialHomology dV ≃ₗ[ZMod 2] U) (f : differentialHomology dW ≃ₗ[ZMod 2] U) :
    BorderedFloer.IsChainHomotopyEquivalent dV dW := by
  refine (BorderedFloer.isChainHomotopyEquivalent_homology dV hV).trans (.trans ?_
    (BorderedFloer.isChainHomotopyEquivalent_homology dW hW).symm)
  let g : (↥(LinearMap.ker dV) ⧸ (LinearMap.range dV).comap (LinearMap.ker dV).subtype)
      ≃ₗ[ZMod 2] (↥(LinearMap.ker dW) ⧸ (LinearMap.range dW).comap (LinearMap.ker dW).subtype) :=
    e.trans f.symm
  exact ⟨g.toLinearMap, g.symm.toLinearMap, 0, 0, by simp, by simp,
    LinearMap.ext fun c => by simp, LinearMap.ext fun c => by simp⟩

/-- Without circles the differential vanishes. -/
private theorem hatFloerDifferential_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) (a b : Fin d → Set S) (w : Fin 1 → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    hatFloerDifferential SymmetricProductSpace.mk a b w w J = 0 := by
  subst hd
  exact Link.hatFloerDifferential_eq_zero_of_genus_zero a b w w J

/-- A square that is zero and a given homology hold together for a generic path. -/
private theorem holdsForGenericPath_square_and {G : PointedDiagram} (A : AnalyticData G)
    (hG : G.IsAdmissible) {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (h : A.HoldsForGenericPath fun J => Nonempty
      (hatFloerHomology (range ∘ G.lower) (range ∘ G.upper) G.w J ≃ₗ[ZMod 2] V)) :
    A.HoldsForGenericPath fun J => G.hatDifferential J ∘ₗ G.hatDifferential J = 0 ∧
      Nonempty (differentialHomology (G.hatDifferential J) ≃ₗ[ZMod 2] V) := by
  obtain ⟨S, hS, hd, hboth⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall
    (P := fun i : Bool => cond i (fun J => G.hatDifferential J ∘ₗ G.hatDifferential J = 0)
      fun J => Nonempty
        (hatFloerHomology (range ∘ G.lower) (range ∘ G.upper) G.w J ≃ₗ[ZMod 2] V))
    (Bool.forall_bool.2 ⟨h, (hatDifferential_finite_comp_self_eq_zero_and_filtered_proved G hG
      A).imp fun T ⟨hT, hTd, h'⟩ => ⟨hT, hTd, fun J hJ => (h' J hJ).2.2.1⟩⟩)
  exact ⟨S, hS, hd, fun J hJ => ⟨hboth J hJ true,
    INV.hatFloerHomology_diagram_eq G J.1 ▸ hboth J hJ false⟩⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- For a generic path the differential squares to zero and has the homology of the manifold, on
every admissible diagram with analytic data. -/
theorem holdsForGenericPath_homology_hatBoundaryMap {V : Type} [AddCommGroup V]
    [Module (ZMod 2) V] (hV : ∀ g, INV.IsHomologyOfDiagrams o g 1 V) (D : AnalyticDiagram o)
    (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J => D.hatBoundaryMap J ∘ₗ D.hatBoundaryMap J = 0 ∧
      Nonempty (differentialHomology (D.hatBoundaryMap J) ≃ₗ[ZMod 2] V) := by
  refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  rw [inter_univ]
  have hadm : Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (range fun _ : Fin 1 => D.inclusion D.basepoint) := by
    rw [range_const]
    exact hD
  have heq := HatBoundary.hatBoundaryMap_eq_hatFloerDifferential D
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · obtain ⟨G, hG, hd, h⟩ := (INV.holdsForGenericPath_onePointed BDC.moveInputs hV D.isDiagram
      (fun _ => hadm) (w' := fun _ => D.basepoint) (fun _ => rfl) (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩).2 D.marked D.nearDiagonal D.metric D.exists_isNearlySymmetric
      D.meetsEveryRegion D.disjoint_closure
    refine ⟨G, hG, hd, fun J hJ => ?_⟩
    beta_reduce
    erw [heq]
    refine ⟨?_, ?_⟩
    · have h0 := hatFloerDifferential_eq_zero (show D.genus + 1 - 1 = 0 by omega)
        (range ∘ D.lower) (range ∘ D.upper) (fun _ => D.basepoint) J.1
      rw [h0]
      exact LinearMap.zero_comp _
    · have h' := h J hJ
      beta_reduce at h'
      erw [HatDifferential.hatFloerHomology_eq] at h'
      exact h'
  · have hd : 0 < D.genus + 1 - 1 := by omega
    let P : PointedDiagram := PointedDiagram.ofComplex (a := D.lower) (b := D.upper)
      (w' := fun _ : Fin 1 => D.basepoint) D.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl
    let A : AnalyticData P :=
      ⟨⟨D.marked, D.nearDiagonal, D.metric, D.exists_isNearlySymmetric.elim fun _ h => h.1,
        D.meetsEveryRegion⟩, D.disjoint_closure, fun _ => D.basepoint_mem_marked⟩
    have hP : P.IsAdmissible := (PointedDiagram.isAdmissible_ofComplex_iff _ _ _ _).2 hadm
    obtain ⟨S, hS, hSd, h⟩ := holdsForGenericPath_square_and A hP
      (hV _ P rfl rfl (PointedDiagram.isDiagramOf_ofComplex _ _ _ _) hP A)
    refine ⟨S, hS, hSd, fun J hJ => ?_⟩
    beta_reduce
    erw [heq]
    exact h J hJ

variable (o) in
/-- **One hat homology for the closed manifold**, with squares zero, for its admissible diagrams
with analytic data and for its admissible pointed diagrams with one basepoint. -/
theorem exists_homology_hatBoundaryMap :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      (∀ D : AnalyticDiagram o, D.IsAdmissible → D.HoldsForGenericPath fun J =>
        D.hatBoundaryMap J ∘ₗ D.hatBoundaryMap J = 0 ∧
          Nonempty (differentialHomology (D.hatBoundaryMap J) ≃ₗ[ZMod 2] V)) ∧
      ∀ G : PointedDiagram, G.k = 1 → G.IsDiagramOf o → G.IsAdmissible → ∀ A : AnalyticData G,
        A.HoldsForGenericPath fun J => G.hatDifferential J ∘ₗ G.hatDifferential J = 0 ∧
          Nonempty (differentialHomology (G.hatDifferential J) ≃ₗ[ZMod 2] V) := by
  obtain ⟨V, _, _, hV⟩ := INV.exists_isHomologyOfDiagrams (o := o) BDC.moveInputs
    (moves_connect_pointed_diagrams_proved o).2.2
  exact ⟨V, _, _, holdsForGenericPath_homology_hatBoundaryMap hV, fun G hk hG hGA A =>
    holdsForGenericPath_square_and A hGA (hV _ G rfl hk hG hGA A)⟩

/-- **The hat complexes of two admissible diagrams of one closed connected manifold are homotopy
equivalent**: for a generic path of a diagram with analytic data and a generic path of any
analytic data of a pointed diagram with one basepoint. -/
theorem holdsForGenericPath_isChainHomotopyEquivalent (D : AnalyticDiagram o)
    (hD : D.IsAdmissible) (G : PointedDiagram) (hk : G.k = 1) (hG : G.IsDiagramOf o)
    (hGA : G.IsAdmissible) (A : AnalyticData G) :
    D.HoldsForGenericPath fun J => A.HoldsForGenericPath fun J' =>
      BorderedFloer.IsChainHomotopyEquivalent (D.hatBoundaryMap J) (G.hatDifferential J') := by
  obtain ⟨V, _, _, hV, hV'⟩ := exists_homology_hatBoundaryMap o
  obtain ⟨U, hUo, hU, S, hS, hSd, h⟩ := hV D hD
  obtain ⟨S', hS', hSd', h'⟩ := hV' G hk hG hGA A
  refine ⟨U, hUo, hU, S, hS, hSd, fun J hJ => ⟨S', hS', hSd', fun J' hJ' => ?_⟩⟩
  obtain ⟨h₁, ⟨e⟩⟩ := h J hJ
  obtain ⟨h₂, ⟨f⟩⟩ := h' J' hJ'
  exact isChainHomotopyEquivalent_of_linearEquiv h₁ h₂ e f

end FloerTheory.HatInvariance

end
