/-
Pointed diagrams on the surface between the graphs of a flow.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.SmoothDiagram
import Canon.Lemmas.Surface.TypeGenus

/-!
# Diagrams read off from a flow

A reading of a flow is a pointed diagram whose surface lies between the two graphs of the flow: the
lower circles are the feet of the saddles of index one, and the upper circles those of the saddles
of index two.  Every flow with branches to extrema and transverse discs has one, on every Riemann
surface which fits.

## Main definitions

* `FurtherProofs.TautFoliation.FlowReading`

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.toReading`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open FloerAnalysis FloerAnalysis.Diag
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- The orientation of a Riemann surface by its complex structure, followed by the direction of the
line, is kept by the collar. -/
def IsPositiveCollar {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    (C : S × ℝ → M.carrier) : Prop :=
  ∃ oS : Manifold.Orientation 𝓘(ℝ, ℂ) S, (∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
    (oS.prod lineOrientation).Preserves (Manifold.Orientation.ofOther M.orientation) C

/-- A pointed diagram on the surface of a collar of a flow, with the feet of the saddles as its
circles. -/
structure FlowReading (H : LinearZeroFlow M) (D : PointedDiagram) where
  /-- The collar. -/
  collar : D.Surface × ℝ → M.carrier
  isFlowCollar : IsFlowCollar ℂ H collar
  isPositive : IsPositiveCollar collar
  /-- The saddle of a lower circle. -/
  lowIndex : Fin D.d ≃ H.zeros 1
  /-- The saddle of an upper circle. -/
  highIndex : Fin D.d ≃ H.zeros 2
  range_lower : ∀ i, range (D.lower i) = comingFrom collar (lowIndex i)
  range_upper : ∀ i, range (D.upper i) = goingTo collar (highIndex i)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : X × ℝ → M.carrier} {N : ℕ} {w : Fin N → X}

/-- The genus of a flow is that of a flow with one source and one sink. -/
theorem exists_genus_eq [ConnectedSpace M.carrier] (hH : H.HasBranchesToExtrema) :
    ∃ g : ℕ, H.genus = g := by
  obtain ⟨H', h⟩ := Canon.exists_heegaardFlow_of_linearZeroFlow H hH
  refine ⟨(H'.zeros 1).card, ?_⟩
  rw [← h, LinearZeroFlow.genus, H'.card_zeros_zero]
  simp

/-- There are as many saddles of either kind as a diagram has circles. -/
theorem IsFlowCollar.exists_numbering [ConnectedSpace M.carrier] [CompactSpace X]
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C) (hH : H.HasBranchesToExtrema)
    (hw : IsBaseSystem H C w) :
    ∃ g : ℕ, Nonempty (Fin (g + N - 1) ≃ H.zeros 1) ∧ Nonempty (Fin (g + N - 1) ≃ H.zeros 2) := by
  have : ConnectedSpace M.reverse.carrier := inferInstanceAs (ConnectedSpace M.carrier)
  have key : ∀ {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {H : LinearZeroFlow M}
      {C : X × ℝ → M.carrier} {g : ℕ}, H.HasBranchesToExtrema → IsBaseSystem H C w → H.genus = g →
      Nonempty (Fin (g + N - 1) ≃ H.zeros 1) := fun {M _ H C g} hH hw hg => by
    have h0 := (LinearZeroFlow.nonempty_zeros_zero hH).card_pos
    rw [LinearZeroFlow.genus, hw.card_eq] at hg
    rw [hw.card_eq] at h0
    exact ⟨(finCongr (by omega)).trans (H.zeros 1).equivFin.symm⟩
  obtain ⟨g, hg⟩ := exists_genus_eq hH
  obtain ⟨g', hg'⟩ := exists_genus_eq hH.reverse
  have h := (hC.isHeegaardSplitting hH hg).isOfType_inter
  have h' := (hC.reverse.isHeegaardSplitting hH.reverse hg').isOfType_inter
  rw [partBelow_reverse, partAbove_reverse, inter_comm] at h'
  obtain rfl := h.genus_unique h'
  have h2 := key hH.reverse hw.reverse hg'
  rw [H.reverse_zeros (by omega)] at h2
  exact ⟨g, key hH hw hg, h2⟩

section Pull

variable [IsManifold (𝓡 2) ∞ X] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)

omit [RiemannSurface S] [IsManifold (𝓡 2) ∞ X] in
/-- The collar of a flow, read on another surface. -/
theorem IsFlowCollar.pull (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C) :
    IsFlowCollar ℂ H (IsSmoothDiagram.pullCollar Φ C) := by
  refine ⟨(Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
    hC.isLocalDiffeomorph, hC.injective.comp (Φ.injective.prodMap injective_id), ?_,
    fun p s t => hC.flow_collar _ _ _⟩
  rw [← hC.range_eq]
  exact (Φ.surjective.prodMap surjective_id).range_comp C

/-- The collar read on a surface with the induced orientation is positive. -/
theorem isPositiveCollar_pull (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oX : Manifold.Orientation (𝓡 2) X}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ)
    (hoX : (oX.prod lineOrientation).Preserves (Manifold.Orientation.ofOther M.orientation) C) :
    IsPositiveCollar (M := M) (IsSmoothDiagram.pullCollar Φ C) := by
  refine ⟨oS, hoS, fun p => Manifold.Orientation.PreservesAt.comp (hoX _) ?_
    (hC.isLocalDiffeomorph.mdifferentiable (by simp) _)
    ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) p)⟩
  exact (hΦ p.1).prodMap (Manifold.Orientation.preservesAt_id _ p.2)
    (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [TopologicalSpace X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The range of a curve read on another surface. -/
private theorem range_symm_comp (Φ : S ≃ X) {c : Circle → X} {A : Set X} (h : range c = A) :
    range (Φ.symm ∘ c) = Φ ⁻¹' A := by
  rw [range_comp, h, Φ.symm.image_eq_preimage_symm, Equiv.symm_symm]

variable [Nonempty S] [T2Space X] [CompactSpace X] [ConnectedSpace M.carrier]
  (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
  {g : ℕ} {a b : Fin (g + N - 1) → Circle → X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {oX : Manifold.Orientation (𝓡 2) X}

variable {Φ} in
/-- The diagram on a Riemann surface which fits is a reading. -/
def IsFlowCollar.toReading
    (h : IsSmoothDiagram (Manifold.Orientation.ofOther M.orientation) g N oX C
      (partBelow H C) (partAbove H C) a b w)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hd : 0 < g + N - 1) (e : Fin (g + N - 1) ≃ H.zeros 1)
    (e' : Fin (g + N - 1) ≃ H.zeros 2) (har : ∀ i, range (a i) = comingFrom C (e i))
    (hbr : ∀ i, range (b i) = goingTo C (e' i)) :
    FlowReading H (h.toPointedDiagram hoS hΦ hd) where
  collar := (IsSmoothDiagram.pullCollar (S := S) Φ C : S × ℝ → M.carrier)
  isFlowCollar := hC.pull Φ
  isPositive := isPositiveCollar_pull Φ hC hoS hΦ h.preserves
  lowIndex := e
  highIndex := e'
  range_lower i := range_symm_comp Φ.toEquiv (har i)
  range_upper i := range_symm_comp Φ.toEquiv (hbr i)

end Pull

end FurtherProofs.TautFoliation

end
