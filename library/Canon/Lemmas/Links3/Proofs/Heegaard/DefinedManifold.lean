import Canon.Bridge.Proofs.Heegaard.Diagram
import Canon.Lemmas.Links3.Proofs.Heegaard.CircleFamily
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClassDegree
import Canon.Other.Proofs.Lemmas.Manifold.HeegaardSplittingManifold

/-!
# Diagrams of a space and pointed Heegaard diagrams on a splitting

`PointedHeegaardDiagram.DefinesManifold` asks for two disc systems that cut the handlebodies into
balls, `Manifold3.IsPointedHeegaardDiagram` for one disc for every circle.  As the base points meet
every piece of the surface cut along one family exactly once, the two say the same.
-/

noncomputable section

open Set Function Metric Topology Canon Canon.Floer.Heegaard
open scoped Manifold ContDiff

namespace Published3.Links.HeegaardDiscs

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable (H : PointedHeegaardDiagram) {M : Type} [TopologicalSpace M] [T2Space M]

/-- Circles of one family of a diagram that bound discs in one side bound a disc system there. -/
theorem boundsDiscSystem_of_family {ι : H.surface → M} {U V : Set M} (hι : IsEmbedding ι)
    (h : Canon.IsHeegaardSplitting H.genus U V) (hr : range ι = U ∩ V)
    {c : Fin (H.genus + H.numBasepoints - 1) → Set H.surface}
    (hc : ∀ i, ∃ f : Circle → H.surface,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c i)
    (hd : Pairwise (Disjoint on c))
    (hw : ∀ z ∈ (⋃ i, c i)ᶜ, ∃! i, H.curves.base i ∈ connectedComponentIn (⋃ i, c i)ᶜ z)
    {γ : Fin (H.genus + H.numBasepoints - 1) → Circle → M} (hγ : ∀ i, IsEmbedding (γ i))
    (hγc : ∀ i, range (γ i) = ι '' c i)
    (hD : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ U ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ V ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u) :
    BoundsDiscSystem U (U ∩ V) fun i => ι '' c i := by
  obtain ⟨_⟩ := h.isClosedTopologicalManifold.exists_chartedSpace
  choose f hf hfc using hc
  obtain rfl : (fun i => range (f i)) = c := funext hfc
  refine boundsDiscSystem_of_circles (S := H.toClosedSurface) H.isSurfaceOfGenus hι h hr hf hd
    (by omega) H.curves.base (fun x hx => (hw x hx).exists) fun i => ?_
  obtain ⟨F, hF, hFU, -, hFγ⟩ := hD i
  exact ⟨γ i, ⟨fun z => ⟨F z, hFU (mem_range_self z)⟩, hF.continuous.subtype_mk _⟩, hγ i,
    (hγc i).symm, hFγ⟩

/-- On a given Heegaard splitting, simple closed parametrisations of the circles form a pointed
Heegaard diagram exactly if the circles bound disc systems on the two sides. -/
theorem isPointedHeegaardDiagram_iff {ι : H.surface → M} {U V : Set M} (hι : IsEmbedding ι)
    (h : Canon.IsHeegaardSplitting H.genus U V) (hr : range ι = U ∩ V)
    {α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M} (hαe : ∀ i, IsEmbedding (α i))
    (hβe : ∀ i, IsEmbedding (β i)) (hα : ∀ i, range (α i) = ι '' H.curves.alpha i)
    (hβ : ∀ i, range (β i) = ι '' H.curves.beta i) :
    Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints U V α β (ι ∘ H.curves.base) ↔
      BoundsDiscSystem U (U ∩ V) (fun i => ι '' H.curves.alpha i) ∧
        BoundsDiscSystem V (U ∩ V) (fun i => ι '' H.curves.beta i) := by
  constructor
  · intro hd
    refine ⟨boundsDiscSystem_of_family H hι h hr H.alpha_circle H.alpha_disjoint
      H.existsUnique_base_alpha hαe hα hd.lower_bounds, ?_⟩
    rw [inter_comm]
    exact boundsDiscSystem_of_family H hι h.symm (hr.trans (inter_comm _ _)) H.beta_circle
      H.beta_disjoint H.existsUnique_base_beta hβe hβ hd.upper_bounds
  · rintro ⟨hU, hV⟩
    choose a hae har ha using PointedHeegaardDiagram.exists_disc_of_boundsDiscSystem hU
    choose b hbe hbr hb using
      PointedHeegaardDiagram.exists_disc_of_boundsDiscSystem (V := U) (inter_comm U V ▸ hV)
    exact (CurveSystem.isPointedHeegaardDiagram_image (Bridge.isHeegaardSplitting_iff_other.2 h) hι
      hr H.isTransverse H.alpha_disjoint H.beta_disjoint H.numBasepoints_pos H.base_mem_complement
      H.existsUnique_base_alpha H.existsUnique_base_beta har hbr hae hbe ha hb).congr hαe hβe
        (fun i => (hα i).trans (har i).symm) fun i => (hβ i).trans (hbr i).symm

/-- A diagram defines a Hausdorff space exactly if an embedding of its surface makes it a pointed
Heegaard diagram on a Heegaard splitting of this space. -/
theorem definesManifold_iff_isPointedHeegaardDiagram :
    H.DefinesManifold M ↔ ∃ (ι : H.surface → M) (H₁ H₂ : Set M)
      (α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M),
      IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
      (∀ i, range (α i) = ι '' H.curves.alpha i) ∧ (∀ i, range (β i) = ι '' H.curves.beta i) ∧
      Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
        (ι ∘ H.curves.base) := by
  constructor
  · intro hM
    obtain ⟨H₁, H₂, α, β, ι, h⟩ := H.exists_isPointedHeegaardDiagram (Homeomorph.refl M) hM
    exact ⟨ι, H₁, H₂, α, β, h⟩
  · rintro ⟨ι, H₁, H₂, α, β, hι, hr, hα, hβ, hd⟩
    have h := Bridge.isHeegaardSplitting_iff_other.1 hd.isHeegaardSplitting
    exact ⟨ι, H₁, H₂, hι, h, hr, (isPointedHeegaardDiagram_iff H hι h hr hd.lower_isEmbedding
      hd.upper_isEmbedding hα hβ).1 hd⟩

end Published3.Links.HeegaardDiscs
