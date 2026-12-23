import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Skein.Thickening
import Canon.Lemmas.Links2.Proofs.Manifold.SideCollar
import Canon.Lemmas.Links2.Proofs.Manifold3.BoundingDiscs
import Canon.Lemmas.Links2.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Published2.Heegaard.SplittingDiagram

/-!
# Splittings presented by words of twists

In the proofs a word of twists presents one side of a surface in a three-manifold when the lower
curves, moved by the word, bound disjoint discs in it and the upper curves bound disjoint discs
outside it.  Officially these two systems of curves on the surface are a Heegaard diagram; then the
sides are moreover handlebodies and neither system separates the surface.

## Main results

* `Published2.Links.Heegaard.exists_isSplittingDiagram_iff`: the relation of the two notions for all
  surfaces, curves, words and open sets.
* `Published2.Links.Heegaard.presentsSplitting_lowSide_iff`: for cut systems and the middle surfaces
  of flows, as in the proofs, the two notions agree.
-/

open Function Set
open scoped ContDiff Manifold

namespace Published2.Links.Heegaard

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {n : ℕ} {U : Set X}

/-- A Heegaard splitting with a smooth collar of its surface is smooth. -/
theorem isSmoothHeegaardSplitting {C : F × ℝ → X}
    (h : _root_.Manifold3.IsHeegaardSplitting n (closure U) Uᶜ) (hC : Canon.IsSideCollar C U) :
    _root_.Manifold3.IsSmoothHeegaardSplitting n (closure U) Uᶜ := by
  have hfr : closure U ∩ Uᶜ = range fun p => C (p, 0) := by
    rw [← sdiff_eq, ← hC.isOpen.frontier_eq, hC.frontier_eq, prod_singleton, image_image,
      image_univ]
  have h₂ : ∀ p t, C (p, t) ∈ Uᶜ ↔ 0 ≤ t := fun p t => (hC.mem_iff p t).not.trans not_lt
  have h₁ : ∀ p t, C (p, t) ∈ closure U ↔ t ≤ 0 := fun p t => by
    rw [closure_eq_self_union_frontier, mem_union, hC.mem_iff, hC.frontier_eq,
      hC.injective.mem_set_image, le_iff_lt_or_eq]
    simp
  have hfr₁ : frontier (closure U) = closure U ∩ Uᶜ := by
    refine subset_antisymm (fun x hx => ⟨isClosed_closure.frontier_subset hx, fun hU =>
      hx.2 (interior_maximal subset_closure hC.isOpen hU)⟩) fun x hx => ?_
    obtain ⟨p, rfl⟩ := hfr.subset hx
    refine ⟨subset_closure hx.1, fun hi => ?_⟩
    have hc : Continuous fun t : ℝ => C (p, t) :=
      hC.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
    have h0 : (0 : ℝ) ∈ interior (Iic 0) :=
      interior_maximal (fun t ht => (h₁ p t).1 (interior_subset ht))
        (isOpen_interior.preimage hc) hi
    simp at h0
  have hfr₂ : frontier Uᶜ = closure U ∩ Uᶜ := by
    rw [frontier_compl, hC.isOpen.frontier_eq, sdiff_eq]
  have hn : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (C ∘ Prod.map id (fun t : ℝ => -t)) :=
    ((Diffeomorph.refl (𝓡 2) F ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph).isLocalDiffeomorph_comp_diffeomorph_iff.2
        hC.isLocalDiffeomorph
  have hu₁ : Bridge.IsSideBicollar (closure U) C :=
    ⟨isClosed_closure, hC.isLocalDiffeomorph, hC.injective, h₁, hfr₁.trans hfr⟩
  have hu₂ : Bridge.IsSideBicollar Uᶜ (C ∘ Prod.map id (fun t : ℝ => -t)) :=
    ⟨hC.isOpen.isClosed_compl, hn, hC.injective.comp (injective_id.prodMap neg_injective),
      fun p t => by simp [h₂], by rw [hfr₂, hfr]; simp⟩
  have : CompactSpace F := by
    have : CompactSpace X := h.compactSpace
    have he : Topology.IsEmbedding fun p => C (p, 0) :=
      hu₁.isOpenEmbedding.isEmbedding.comp (isEmbedding_graph continuous_const)
    rw [← isCompact_univ_iff, he.isCompact_iff, image_univ, ← hfr]
    exact (h.isClosed_fst.inter h.isClosed_snd).isCompact
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  refine ⟨Bridge.isSmoothHandlebody_of_isSideBicollar hu₁ e₁ fun x => ?_,
    Bridge.isSmoothHandlebody_of_isSideBicollar hu₂ e₂ fun x => ?_,
    h.union_eq_univ, hfr₁.symm, hfr₂.symm⟩
  · rw [hfr₁, ← he₁]
    exact and_iff_right x.2
  · rw [hfr₂, ← he₂]
    exact and_iff_left x.2

/-- Placed in the three-manifold by the bicollar `C`, the surface with the lower curves, moved by a
word of twists, and the upper curves is officially a Heegaard diagram of the splitting along the
frontier of `U` exactly when `C` is an oriented collar of this frontier with which the word presents
`U` in the sense of the proofs, the two sides are handlebodies and neither system separates the
surface. -/
theorem isSplittingDiagram_iff (o : Canon.ManifoldOrientation (𝓡 2) F)
    (x y : Fin n → Canon.SimpleClosedCurve (𝓡 2) F) (w : List (Canon.SignedBand F))
    (oX : Canon.ManifoldOrientation (𝓡 3) X) {C : F × ℝ → X} :
    Published2.Heegaard.IsSplittingDiagram (.ofOther o) (.ofOther oX) C U
      (fun i => Canon.TwistWord.toDiffeomorph w '' (x i).range) (fun i => (y i).range) ↔
      (Canon.IsSideCollar C U ∧
        Canon.IsOrientationPreserving (o.prod Canon.ManifoldOrientation.real) oX C ∧
        Canon.BoundDisjointDiscsIn U
          (fun i => (fun p => C (p, 0)) '' (Canon.TwistWord.toDiffeomorph w '' (x i).range)) ∧
        Canon.BoundDisjointDiscsIn (closure U)ᶜ fun i => (fun p => C (p, 0)) '' (y i).range) ∧
      Canon.IsHeegaardSplitting n (closure U) Uᶜ ∧
        IsConnected (⋃ i, (x i).range)ᶜ ∧ IsConnected (⋃ i, (y i).range)ᶜ := by
  have ho : (Skein.thickenedOrientation (.ofOther o)).Preserves (.ofOther oX) C ↔
      Canon.IsOrientationPreserving (o.prod Canon.ManifoldOrientation.real) oX C := by
    rw [← Manifold.Orientation.preserves_toOther_iff, Skein.thickenedOrientation,
      Manifold.Orientation.toOther_prod, Skein.OtherBridge.toOther_realLine]
    rfl
  have hx : IsConnected (⋃ i, Canon.TwistWord.toDiffeomorph w '' (x i).range)ᶜ ↔
      IsConnected (⋃ i, (x i).range)ᶜ := by
    rw [← image_iUnion]
    exact (congrArg IsConnected (image_compl_eq (Canon.TwistWord.toDiffeomorph w).bijective)).symm ▸
      (Canon.TwistWord.toDiffeomorph w).toHomeomorph.isConnected_image
  constructor
  · intro h
    exact ⟨⟨Manifold.isSideCollar_iff.2 h.isBicollarBounding, ho.1 h.preserves,
      BoundingDiscs.boundDisjointDiscsIn_iff.2 h.lower_bounds,
      BoundingDiscs.boundDisjointDiscsIn_iff.2 h.upper_bounds⟩,
      Manifold3.isHeegaardSplitting_iff.2 (Bridge.isHeegaardSplitting_of_smooth h.1),
      hx.1 h.lower_connected, h.upper_connected⟩
  · rintro ⟨⟨hC, hoC, hl, hu⟩, h, hx', hy⟩
    exact ⟨isSmoothHeegaardSplitting (Manifold3.isHeegaardSplitting_iff.1 h) hC,
      Manifold.isSideCollar_iff.1 hC, ho.2 hoC, BoundingDiscs.boundDisjointDiscsIn_iff.1 hl,
      BoundingDiscs.boundDisjointDiscsIn_iff.1 hu, hx.2 hx', hy⟩

/-- The surface with the lower curves, moved by a word of twists, and the upper curves is officially
a Heegaard diagram of the splitting along the frontier of `U` exactly when the word presents `U` in
the sense of the proofs, the two sides are handlebodies and neither system separates the surface. -/
theorem exists_isSplittingDiagram_iff (o : Canon.ManifoldOrientation (𝓡 2) F)
    (x y : Fin n → Canon.SimpleClosedCurve (𝓡 2) F) (w : List (Canon.SignedBand F))
    (oX : Canon.ManifoldOrientation (𝓡 3) X) :
    (∃ C, Published2.Heegaard.IsSplittingDiagram (.ofOther o) (.ofOther oX) C U
      (fun i => Canon.TwistWord.toDiffeomorph w '' (x i).range) fun i => (y i).range) ↔
      Canon.PresentsSplitting o x y w oX U ∧ Canon.IsHeegaardSplitting n (closure U) Uᶜ ∧
        IsConnected (⋃ i, (x i).range)ᶜ ∧ IsConnected (⋃ i, (y i).range)ᶜ := by
  simp only [isSplittingDiagram_iff, exists_and_right]
  rfl

/-- The lower side of the middle surface of a flow and its complement are a Heegaard splitting. -/
theorem isHeegaardSplitting_lowSide {M : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow M}
    (m : H.MiddleSurface) :
    Canon.IsHeegaardSplitting (H.zeros 1).card (closure m.lowSide) m.lowSideᶜ := by
  have h := m.isHeegaardSplitting 0
  have hl : closure m.lowSide = m.sideBelow 0 := by
    rw [closure_eq_self_union_frontier, m.closure_lowSide.1]
    simp only [Canon.HeegaardFlow.MiddleSurface.lowSide, Canon.HeegaardFlow.MiddleSurface.sideBelow,
      union_assoc, ← image_union, ← prod_union, Iio_union_right]
  have hh : m.lowSideᶜ = m.reverse.sideBelow (-0) := by
    rw [m.reverse_sideBelow, m.compl_lowSide, Canon.HeegaardFlow.MiddleSurface.highSide,
      union_left_comm, ← image_union, ← prod_union, singleton_union, Ioi_insert]
  rwa [hl, hh]

/-- For the lower side of the middle surface of a flow and two cut systems, as in the proofs, the
word presents the side exactly when the two systems are officially a Heegaard diagram of the
splitting. -/
theorem presentsSplitting_lowSide_iff {M : Canon.ClosedOrientedManifold 3}
    {H : Canon.HeegaardFlow M} (m : H.MiddleSurface) (o : Canon.ManifoldOrientation (𝓡 2) F)
    (x y : Canon.CutVertex (H.zeros 1).card F) (w : List (Canon.SignedBand F)) :
    Canon.PresentsSplitting o x.curve y.curve w M.orientation m.lowSide ↔
      ∃ C, Published2.Heegaard.IsSplittingDiagram (.ofOther o) (.ofOther M.orientation) C m.lowSide
        (fun i => Canon.TwistWord.toDiffeomorph w '' (x.curve i).range)
        fun i => (y.curve i).range := by
  rw [exists_isSplittingDiagram_iff]
  exact ⟨fun hw => ⟨hw, isHeegaardSplitting_lowSide m, x.isCutSystem.2, y.isCutSystem.2⟩, And.left⟩

end Published2.Links.Heegaard
