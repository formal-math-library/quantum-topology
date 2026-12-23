/-
Diagrams of a link and a graph depict what a motion of space makes of them.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.MarkLift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.NumberedUnion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Drawn

/-!
# Depicted links and graphs under motions of space

A diagram of a framed link and a coloured graph in its complement is a diagram of every framed
link and graph onto which an ambient isotopy carries them, the framings up to homotopy.

## Main results

* `Published3.Links.depicts_of_motion`
-/

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {D : SurgeryRibbonDiagram r} {L L' : SpatialFramedLink}
  {T T' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) E3}

/-- Two unions of a framed link and a graph in one diagram are isotopic. -/
theorem isIsotopic_of_isUnionGraph {num : Fin L.numComponents ≃ Fin D.numSurgery}
    {G G' : ClosedEmbeddedRibbonGraph (Fin D.numSurgery ⊕ UnrolledWeightModule r)
      (GraphCoupon D.numSurgery (CouponColour (UnrolledWeightModule r))) (𝓡 3) E3}
    (h : D.IsUnionGraph L num T G) (h' : D.IsUnionGraph L num T G') : G.IsIsotopic G' := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  obtain ⟨fL, fE, fC, hl', he', hc', hL', hE', hC'⟩ := h'
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
    ⟨eL.symm.trans fL, eE.symm.trans fE, eC.symm.trans fC, fun i => ?_, fun i => ?_, fun i => ?_,
      fun i t => ?_, fun i t ht => ?_, fun i p hp => ?_⟩)
  · simpa using (hl' (eL.symm i)).trans (hl (eL.symm i)).symm
  · simpa using (he' (eE.symm i)).trans (he (eE.symm i)).symm
  · simpa using (hc' (eC.symm i)).trans (hc (eC.symm i)).symm
  · simpa using (hL' (eL.symm i) t).trans (hL (eL.symm i) t).symm
  · simpa using (hE' (eE.symm i) t ht).trans (hE (eE.symm i) t ht).symm
  · simpa using (hC' (eC.symm i) p hp).trans (hC (eC.symm i) p hp).symm

/-- Closed graphs in space, with any colours, that the end of an ambient isotopy carries onto one
another are isotopic. -/
theorem isIsotopic_of_isCarriedBy_motion {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {G G' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) E3} (Φ : AmbientIsotopy)
    (h : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1) : G.IsIsotopic G' := by
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => Φ.toFun p.1 p.2 := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × E3) (𝓡 3) ∞ fun p : ℝ × E3 => Φ.toFun p.1 p.2 :=
      Φ.smooth.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (Φ.toFun s) x) := fun s x => by
    rw [mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ (Φ.det_fderiv_pos s x).ne').injective
  exact Relation.EqvGen.trans _ _ _
    (G.isIsotopic_map hg (fun s => LeftInverse.injective (Φ.left_inv s)) himm Φ.map_zero)
    (EmbeddedRibbonGraph.IsCarriedBy.isIsotopic (h.map_id
      (hg.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id))
      (LeftInverse.injective (Φ.left_inv 1)) (himm 1)))

/-- **Diagrams depict what a motion makes of a link and a graph.**  An ambient isotopy that
carries a framed link and a graph in its complement onto another link and graph, framings up to
homotopy, takes the diagrams of the one to diagrams of the other. -/
theorem depicts_of_motion {num : Fin L.numComponents ≃ Fin D.numSurgery} (h : D.Depicts L num T)
    (Φ : AmbientIsotopy) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hc : ∀ i t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) t)
    (hf : ∀ i, AreFramingsHomotopic (L'.curve (e i))
      (fun t => fderiv ℝ (Φ.toFun 1) (L.curve i t) (L.framing i t)) (L'.framing (e i)))
    (hT : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) T T') (hT' : T'.numEnds = 0)
    (hd : Disjoint L'.toLink.image T'.image) :
    D.Depicts L' (e.symm.trans num) T' := by
  have hd₀ := h.disjoint
  obtain ⟨h0, G, G', hu, hiso, hdr⟩ := h
  refine ⟨hT', _, G', L'.isUnionGraph_numberedUnion D (e.symm.trans num) ⟨T', hT'⟩ hd,
    .trans _ _ _ (.symm _ _ ?_) (.trans _ _ _ (isIsotopic_of_isUnionGraph
      (L.isUnionGraph_numberedUnion D num ⟨T, h0⟩ hd₀) hu) hiso), hdr⟩
  have hi : ∀ (F : SpatialFramedLink) (c : Fin F.toFramedLink.numComponents → Fin D.numSurgery ⊕
      UnrolledWeightModule r), (F.toFramedLink.toRibbonGraph (Coupon := GraphCoupon D.numSurgery
        (CouponColour (UnrolledWeightModule r))) c).1.image = F.toLink.image := fun F c =>
    (F.toFramedLink.image_toRibbonGraph c).trans F.toFramedLink_image_eq
  exact isIsotopic_of_isCarriedBy_motion Φ
    ((L.isCarriedBy_toRibbonGraph L' e _ (fun i => ⟨CircleReparam.id, hc i, hf i⟩) _).union
      (EmbeddedRibbonGraph.IsCarriedBy.substitute (T := ⟨T, h0⟩) (T' := ⟨T', hT'⟩) hT)
      (hd₀.mono_left (hi L _).le) (hd.mono_left (hi L' _).le))

end Published3.Links

end
