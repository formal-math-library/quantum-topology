/-
The non-integral condition off the tori of an excision is symmetric in the two sides.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.InstantonFloer.SurfaceOrientation

/-!
# The non-integral condition on the two sides of an excision

The identification of the complements of the tori carries the components of one side that miss the
tori to those of the other, and with them the surfaces that meet the link or the curve transversely
in an odd number of points.

## Main results

* `FarTopology.Excision.exists_surface_image`: transverse surfaces and partial homeomorphisms.
* `FarTopology.Excision.TorusExcision.image_uncut_connectedComponent`: the components off the tori.
* `FarTopology.Excision.TorusExcision.IsNonIntegralAway.symm`: the condition is symmetric.
-/

open Set InstantonFloer
open scoped Manifold

noncomputable section

namespace FarTopology.Excision

/-- A partial homeomorphism carries a transverse surface to one, if it is defined on the components
of its points. -/
theorem exists_surface_image {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [T3Space Y]
    (e : OpenPartialHomeomorph Y Y') {K S : Set Y} {K' : Set Y'} {F : Finset S}
    (h : IsTransverseSurface K S F) (hS : ∀ x ∈ S, connectedComponent x ⊆ e.source)
    (hK : ∀ y ∈ e.source, e y ∈ K' ↔ y ∈ K) :
    ∃ F' : Finset (e '' S), IsTransverseSurface K' (e '' S) F' ∧ F'.card = F.card := by
  obtain ⟨hcpt, hν, hplane, c, hc, h0, hpre⟩ := h
  have hsub : S ⊆ e.source := fun x hx => hS x hx mem_connectedComponent
  have hcs : ∀ p, c p ∈ e.source := fun p => hS p.1 p.1.2 <| by
    have hl : IsPreconnected (range fun s => c (p.1, s)) :=
      isPreconnected_range (hc.continuous.comp (by fun_prop))
    exact hl.subset_connectedComponent ⟨0, h0 p.1⟩ ⟨p.2, rfl⟩
  let σ : S ≃ₜ (e '' S) := e.homeomorphOfImageSubsetSource hsub rfl
  refine ⟨F.map σ.toEquiv.toEmbedding, ⟨hcpt.image_of_continuousOn (e.continuousOn.mono hsub),
    nonempty_rOrientation_of_homeomorph σ.symm hν, fun x => ?_,
    fun p => e (c (σ.symm p.1, p.2)), ?_, fun x => ?_, ?_⟩, Finset.card_map _⟩
  · obtain ⟨φ, hφ, u, hu⟩ := hplane (σ.symm x)
    exact ⟨σ ∘ φ, σ.isOpenEmbedding.comp hφ, u, by simp [hu]⟩
  · have he : Topology.IsOpenEmbedding fun p => e (c p) :=
      .of_continuous_injective_isOpenMap (e.continuousOn.comp_continuous hc.continuous hcs)
        (fun p q hpq => hc.injective (e.injOn (hcs p) (hcs q) hpq)) fun V hV => by
          rw [← image_image e c]
          exact e.isOpen_image_of_subset_source (hc.isOpenMap V hV)
            (image_subset_iff.2 fun p _ => hcs p)
    exact he.comp (σ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  · exact (congrArg e (h0 (σ.symm x))).trans (congrArg Subtype.val (σ.apply_symm_apply x))
  · ext ⟨x, s⟩
    show e (c (σ.symm x, s)) ∈ K' ↔ _
    rw [hK _ (hcs _), ← mem_preimage, hpre]
    simp only [mem_prod, mem_univ, and_true, Finset.mem_coe, Finset.mem_map_equiv]
    rfl

namespace TorusExcision

variable {X X' : TwistedLink} (D : TorusExcision X X')

/-- The identification of the complements of the tori. -/
def complements : OpenPartialHomeomorph X.Y X'.Y where
  toFun := D.cut
  invFun := D.uncut
  source := D.toriᶜ
  target := D.symm.toriᶜ
  map_source' _ h := D.mapsTo_cut h
  map_target' _ h := D.mapsTo_uncut h
  left_inv' := D.uncut_cut
  right_inv' := D.cut_uncut
  open_source := (isClosed_tori D).isOpen_compl
  open_target := (isClosed_tori D.symm).isOpen_compl
  continuousOn_toFun := D.contMDiffOn_cut.continuousOn
  continuousOn_invFun := D.contMDiffOn_uncut.continuousOn

/-- The components off the new tori are the components off the tori. -/
theorem image_uncut_connectedComponent {y : X'.Y}
    (hy : Disjoint (connectedComponent y) D.symm.tori) :
    D.uncut '' connectedComponent y = connectedComponent (D.uncut y) := by
  have hsub : connectedComponent y ⊆ D.complements.symm.source := hy.subset_compl_right
  have hcont := D.complements.symm.continuousOn.mono hsub
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X'.Y
  refine ((isPreconnected_connectedComponent.image _ hcont).subset_connectedComponent
    (mem_image_of_mem _ mem_connectedComponent)).antisymm (IsClopen.connectedComponent_subset
      ⟨(isClosed_connectedComponent.isCompact.image_of_continuousOn hcont).isClosed, ?_⟩
      (mem_image_of_mem _ mem_connectedComponent))
  exact D.complements.symm.isOpen_image_of_subset_source isOpen_connectedComponent hsub

/-- Off the tori the identification keeps the link. -/
theorem cut_mem_link_iff {y : X.Y} (hy : y ∉ D.tori) : D.cut y ∈ X'.link ↔ y ∈ X.link := by
  rw [← D.image_link]
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨x, hx, e⟩
  rwa [← D.uncut_cut y hy, ← e,
    D.uncut_cut x (D.isCollarPair.notMem_coreTori_of_mem_link hx)]

/-- **The non-integral condition off the tori is symmetric** in the two sides of an excision. -/
theorem IsNonIntegralAway.symm {D : TorusExcision X X'} (h : D.IsNonIntegralAway) :
    D.symm.IsNonIntegralAway := by
  intro y hy
  have hC := D.image_uncut_connectedComponent hy
  have hsub : connectedComponent (D.uncut y) ⊆ D.complements.source := by
    rw [← hC]
    exact image_subset_iff.2 fun z hz => D.mapsTo_uncut (hy.subset_compl_right hz)
  obtain ⟨S, hS, hodd⟩ := h (D.uncut y) (disjoint_left.2 fun _ hz => hsub hz)
  have hcomp : ∀ x ∈ S, connectedComponent x ⊆ D.complements.source := fun x hx =>
    connectedComponent_eq (hS hx) ▸ hsub
  refine ⟨D.cut '' S, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hC ▸ hS hx
    rwa [D.cut_uncut z (hy.subset_compl_right hz)]
  · rcases hodd with ⟨F, hF, ho⟩ | ⟨hd, G, hG, ho⟩
    · obtain ⟨F', hF', e⟩ := exists_surface_image D.complements (K' := X'.link) hF hcomp
        fun z hz => D.cut_mem_link_iff hz
      exact Or.inl ⟨F', hF', e ▸ ho⟩
    · obtain ⟨G', hG', e⟩ := exists_surface_image D.complements (K' := X'.curve) hG hcomp
        fun z hz => D.cut_mem_curve_iff z hz
      refine Or.inr ⟨disjoint_left.2 ?_, G', hG', e ▸ ho⟩
      rintro _ ⟨x, hx, rfl⟩ hl
      exact disjoint_left.1 hd hx ((D.cut_mem_link_iff (hcomp x hx mem_connectedComponent)).1 hl)

end TorusExcision

end FarTopology.Excision

end
