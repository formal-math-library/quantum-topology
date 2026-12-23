/-
Nice admissible diagrams of three-manifolds on Riemann surfaces.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.ManifoldExistence
import Canon.Lemmas.FloerAnalysis.INV.NicePullback
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stabilise

/-!
# Nice reference diagrams

A closed connected oriented three-manifold has a singly pointed diagram on a Riemann surface
which is nice and admissible: a smooth splitting stabilised twice comes from a flow of genus at
least two, the algorithm of Sarkar and Wang makes its smooth diagram nice, and niceness passes
to the Riemann surface.

## Main results

* `FloerAnalysis.INV.exists_isNiceDiagram`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open _root_.FloerAnalysis _root_.FloerAnalysis.INV
open Canon
open FloerAnalysis.Diag (IsSmoothDiagram level exists_generic_complexStructure)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every connected closed oriented manifold of the other part of the library has a flow of genus at least
two. -/
theorem exists_heegaardFlow_two_le (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (o : Manifold.Orientation (𝓡 3) N.carrier) :
    ∃ F : HeegaardFlow N, 2 ≤ (F.zeros 1).card := by
  obtain ⟨g, H₁, H₂, h⟩ := Bridge.exists_isSmoothHeegaardSplitting o
  obtain ⟨K₁, K₂, hs⟩ := Bridge.exists_isStabilisation h
  obtain ⟨S, -, hS, -, -⟩ := Bridge.Stable.exists_node_of_isStabilisation h hs
  have h' := Bridge.isSmoothHeegaardSplitting_node S
  obtain ⟨L₁, L₂, hs'⟩ := Bridge.exists_isStabilisation h'
  obtain ⟨T, -, hT, -, -⟩ := Bridge.Stable.exists_node_of_isStabilisation h' hs'
  exact ⟨T.flow, by change 2 ≤ T.genus; omega⟩

/-- A nice admissible smooth diagram of positive genus gives a nice admissible diagram of the
manifold on a Riemann surface. -/
theorem exists_isNiceDiagram_of_smooth {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {X : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} {H₁ H₂ : Set M}
    {a b : Fin (g + 1 - 1) → Circle → X} {w : Fin 1 → X}
    (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w) (hg : 0 < g)
    (hn : Manifold3.IsNiceDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
      (range (level C ∘ w)))
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (range (level C ∘ w))) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.genus = g ∧ D.IsAdmissible ∧ D.IsDiagramOf o ∧
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) := by
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
  have hd : 0 < g + 1 - 1 := by omega
  refine ⟨h.toPointedDiagram hoS hΦ hd, rfl, rfl, h.isAdmissible hoS hΦ hd hA,
    h.isDiagramOf hoS hΦ hd, ?_⟩
  have hι : IsEmbedding ⇑Φ.symm := Φ.symm.toHomeomorph.isEmbedding
  rw [← h.range_eq, ← image_univ, range_comp] at hn
  have e := (isNiceDiagram_of_image h.isEmbedding_level hn).image hι
  rw [image_univ, (show Surjective ⇑Φ.symm from Φ.symm.surjective).range_eq, ← range_comp] at e
  exact e

/-- **Nice reference diagrams exist.** A closed connected oriented smooth three-manifold has a
singly pointed diagram with at least two circles of each kind which is admissible and nice. -/
theorem exists_isNiceDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ D : PointedDiagram, D.k = 1 ∧ 2 ≤ D.d ∧ D.IsAdmissible ∧ D.IsDiagramOf o ∧
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF⟩ := exists_heegaardFlow_two_le N (Manifold.Orientation.ofOther N.orientation)
  obtain ⟨g, X, _, _, _, _, _, _, oX, C, H₁, H₂, a, b, w, hgF, h, hn, hA⟩ :=
    Diag.exists_smoothDiagram_admissible_of_flow o Φ F
  obtain ⟨D, hk, hg, hA', hD, hn'⟩ := exists_isNiceDiagram_of_smooth h (by omega) hn hA
  exact ⟨D, hk, by have := D.d_add_one; omega, hA', hD, hn'⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.INV

end
