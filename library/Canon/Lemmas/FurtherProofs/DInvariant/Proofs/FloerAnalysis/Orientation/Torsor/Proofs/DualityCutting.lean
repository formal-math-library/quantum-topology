import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.CodeSmoothing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Proofs.CuttingMap

/-!
# The cuts of the two handlebodies of a diagram

The circles of a Heegaard diagram, smoothed, are two cut systems of the surface, and the manifold
of their node is the given one, sides going to sides.  The sides of a node are cut into balls by
discs spanning its systems, so each handlebody of the diagram is a ball with pairs of discs on its
boundary identified.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_cuttingMaps`: the two
  identifications. -/

open Set Function Topology Metric

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Orientation

open FurtherProofs.DInvariant

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Both handlebodies of a Heegaard diagram are cut into balls along discs of their circles.** -/
theorem exists_cuttingMaps (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {H₁ H₂ : Set M}
    {a b : Fin g → Circle → M} {w : M} (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcross : ∀ p ∈ (⋃ i, range (a i)) ∩ ⋃ i, range (b i), ∃ c : OpenPartialHomeomorph
      (H₁ ∩ H₂ : Set M) ℂ, Manifold3.IsCrossingChart (H₁ ∩ H₂) (⋃ i, range (a i))
        (⋃ i, range (b i)) p c)
    (hw : w ∈ (H₁ ∩ H₂) \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i))) :
    Nonempty (CuttingMap H₁ (H₁ ∩ H₂) fun i => range (a i)) ∧
      Nonempty (CuttingMap H₂ (H₁ ∩ H₂) fun i => range (b i)) := by
  have : ConnectedSpace M := h.isHeegaardSplitting.connectedSpace
  obtain ⟨X, _, _, _, _, _, _, oX, C, K₁, K₂, a', b', w', ι, hs, hι, hr, ha, hb, -⟩ :=
    Surgery.exists_isSmoothDiagram_of_isHeegaardDiagram o h hcross hw
  -- the two cut systems
  let S : ClosedOrientedManifold 2 := { carrier := X, orientation := oX.toOther }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace X›
  have hT : IsSurfaceOfType g 0 S.carrier := hs.isOfType.isSurfaceOfType
  have hconn : ∀ {c : Fin g → Circle → M} {c' : Fin g → Circle → X},
      (∀ i, range (ι ∘ c' i) = range (c i)) → IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (c i)) →
      IsConnected (⋃ i, range (c' i))ᶜ := by
    intro c c' hc hC
    have himg : ι '' (⋃ i, range (c' i))ᶜ = (H₁ ∩ H₂) \ ⋃ i, range (c i) := by
      rw [image_compl_eq_range_sdiff_image hι.injective, hr, image_iUnion]
      simp only [← range_comp, hc]
    rw [← himg] at hC
    exact ⟨hC.nonempty.of_image, hι.isInducing.isPreconnected_image.1 hC.isPreconnected⟩
  obtain ⟨cA, hcA⟩ := DInvariant.exists_cutVertex_of_circles hT (Diffeomorph.refl (𝓡 2) X ∞)
    (α := fun i : Fin g => a' i) (fun i => hs.lower_isSmoothEmbedding i)
    (fun i j hij => (disjoint_image_iff hι.injective).1 (by
      rw [← range_comp, ← range_comp, ha, ha]
      exact h.lower_disjoint hij))
    (hconn ha h.lower_connected)
  obtain ⟨cB, hcB⟩ := DInvariant.exists_cutVertex_of_circles hT (Diffeomorph.refl (𝓡 2) X ∞)
    (α := fun i : Fin g => b' i) (fun i => hs.upper_isSmoothEmbedding i)
    (fun i j hij => (disjoint_image_iff hι.injective).1 (by
      rw [← range_comp, ← range_comp, hb, hb]
      exact h.upper_disjoint hij))
    (hconn hb h.upper_connected)
  replace hcA : ∀ i, ι '' (cA.curve i).range = range (a i) := fun i => by
    rw [← ha i, range_comp, hcA i, Diffeomorph.coe_refl, image_id]
  replace hcB : ∀ i, ι '' (cB.curve i).range = range (b i) := fun i => by
    rw [← hb i, range_comp, hcB i, Diffeomorph.coe_refl, image_id]
  -- the small model and the node
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  let e : M ≃ₜ N.carrier := Φ.toHomeomorph.symm
  have h' := h.image e
  obtain ⟨M', Nd, φ, Ψ, -, hsp, hU, hV, hΨ, hΨU, hΨV⟩ :=
    FurtherProofs.DInvariant.exists_node_of_circles (S := S) cA cB (T := N) (ι := e ∘ ι)
      (e.isEmbedding.comp hι) (Bridge.isHeegaardSplitting_toOther h'.isHeegaardSplitting)
      (by rw [range_comp, hr, image_inter e.injective])
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDb⟩ := h'.lower_bounds i
        exact ⟨e ∘ a i, ⟨fun z => ⟨D z, hDU (mem_range_self z)⟩, hD.continuous.subtype_mk _⟩,
          h'.lower_isEmbedding i, by rw [image_comp, hcA, range_comp], hDb⟩)
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDb⟩ := h'.upper_bounds i
        exact ⟨e ∘ b i, ⟨fun z => ⟨D z, hDU (mem_range_self z)⟩, hD.continuous.subtype_mk _⟩,
          h'.upper_isEmbedding i, by rw [image_comp, hcB, range_comp], hDb⟩)
  set j : X → M'.carrier := fun p => Nd.middle.collar (φ p, 0)
  set U := closure Nd.middle.lowSide
  set V := Nd.middle.lowSideᶜ
  let f : M'.carrier → M := e.symm ∘ Ψ
  have hfi : Injective f := e.symm.injective.comp Ψ.injective
  have hfc : Continuous f := e.symm.continuous.comp Ψ.continuous
  have hfU : f '' U = H₁ := by
    rw [image_comp, hΨU, ← image_comp, e.symm_comp_self, image_id]
  have hfV : f '' V = H₂ := by
    rw [image_comp, hΨV, ← image_comp, e.symm_comp_self, image_id]
  have hfj : ∀ s : Set X, f '' (j '' s) = ι '' s := fun s => by
    rw [image_image]
    exact image_congr fun p _ => (congrArg e.symm (hΨ p)).trans (e.symm_apply_apply _)
  have hF : f '' (U ∩ V) = H₁ ∩ H₂ := by rw [image_inter hfi, hfU, hfV]
  have hpre : ∀ {c : Fin g → Set X} {d : Fin g → Circle → M},
      (∀ i, ι '' c i = range (d i)) → IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (d i)) →
      IsPreconnected ((U ∩ V) \ ⋃ i, j '' c i) := fun {c d} hc hC => by
    refine (hfc.isClosedEmbedding hfi).isInducing.isPreconnected_image.1 ?_
    rw [image_sdiff hfi, hF, image_iUnion]
    simp only [hfj, hc]
    exact hC.isPreconnected
  obtain ⟨P⟩ := nonempty_cuttingMap hsp.isHandlebody_left hsp.inter_eq_boundary_left hU
    (hpre hcA h.lower_connected)
  obtain ⟨Q⟩ := nonempty_cuttingMap hsp.isHandlebody_right hsp.inter_eq_boundary_right hV
    (hpre hcB h.upper_connected)
  have hA : (fun i => f '' (j '' (cA.curve i).range)) = fun i => range (a i) :=
    funext fun i => by rw [hfj, hcA]
  have hB : (fun i => f '' (j '' (cB.curve i).range)) = fun i => range (b i) :=
    funext fun i => by rw [hfj, hcB]
  refine ⟨?_, ?_⟩
  · have P' := P.transport hfc.continuousOn hfi.injOn
    rw [hfU, hF, hA] at P'
    exact ⟨P'⟩
  · have Q' := Q.transport hfc.continuousOn hfi.injOn
    rw [hfV, hF, hB] at Q'
    exact ⟨Q'⟩

end FurtherProofs.DInvariant.FloerAnalysis.Orientation

end
