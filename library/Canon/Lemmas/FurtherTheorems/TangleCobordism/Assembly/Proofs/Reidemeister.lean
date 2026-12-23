/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Reidemeister
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Marked
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Proofs.Rest
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Proofs.ClosedStep

/-!
# The maps of Reidemeister moves of tangles

A Reidemeister move of a tangle, closed by the mirror image of the first frame of a movie, is one of
links, up to the numbers of the components: it leads to a tangle with the curves of the second
frame, and there the tangle rests.  The maps assigned to the move have the class of the first part,
and the identity has that of the second one.

## Main results

* `FurtherTheorems.TangleCobordism.areMapsOf_id`: the identity is a map of a rest.
* `FurtherTheorems.TangleCobordism.areMapsOf_of_isReidemeisterStep`: the maps of Reidemeister moves.
-/

open AlgebraicTopology (eulerCharacteristic)
open Set KhovanovRozansky FurtherTheorems.TangleMovie

noncomputable section

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε}
  {u v : Fin G.numArcs ≃ Fin F.numArcs} {u' v' : Fin H.numArcs ≃ Fin F.numArcs}
  {he : EndsAgree F.tangle G.tangle u v} {he' : EndsAgree F.tangle H.tangle u' v'} {k l : ℕ}

/-- Some of the maps of a cobordism are maps of this cobordism. -/
theorem AreMapsOf.mono {hn : 0 < n} {A B : Set (G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n)}
    {E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link}
    (h : AreMapsOf hn he he' E A) (hB : B ⊆ A) (hne : B.Nonempty) : AreMapsOf hn he he' E B :=
  ⟨hne, fun f hf => h.isMorphism f (hB hf), fun f hf => h.hasClass f (hB hf)⟩

/-- Where a tangle rests and only the numbers of its components change, the identity is a map of the
closed cobordism, and its Euler characteristic is zero. -/
theorem areMapsOf_id (hn : 0 < n) {T : TangleB k l}
    (hT : G.IsTangle T ∧ T.width = G.tangle.width ∧ T.height = G.tangle.height)
    {u₂ v₂ : Fin k ≃ Fin F.numArcs}
    (he₂ : EndsAgree F.tangle (onTangle G T hT).tangle u₂ v₂)
    (E : Knot.LinkCobordism (closedFrame he₂).link (closedFrame he).link)
    (h : IsMovedBy (closedFrame he₂) (closedFrame he) E id) :
    AreMapsOf (G := onTangle G T hT) hn he₂ he E {LinearMap.id} ∧
      eulerCharacteristic E.surface = 0 := by
  have hM := isClosedMarks_closedDatum (G := onTangle G T hT) he₂
  have hM' : IsClosedMarks (G := G) _ (closedDatum (G := onTangle G T hT) he₂) :=
    ⟨carrier_eq_of_isTangle hT.1 ▸ hM.carrier_eq, hM.loopMarks_pos, hM.link_mark₀, hM.link_mark₁⟩
  obtain ⟨s, hs, h1, h2⟩ := exists_markedRest hM' (isClosedMarks_closedDatum he) h
  have h3 := isClosedStep_of_isMadeBy hn hs (by decide) h1 h2 fun h => by cases h
  have h4 := IsClosedStep.areMapsOf (G := onTangle G T hT) (R := (Eq : G.diagram.Mark → _))
    (hR := isMarkMatching_eq G.diagram) hn h3
  exact ⟨h4.1.mono (singleton_subset_iff.2
    ((closedDatum he).isAssignedMap_id G.isPlaced.2.2.1)) ⟨_, rfl⟩, h4.2⟩

/-- **The maps assigned to a Reidemeister move** are maps of the closed part of the cobordism that
shows it, and its Euler characteristic is zero. -/
theorem areMapsOf_of_isReidemeisterStep {T₁ : TangleB k l} {S : TangleCobordism F.tangle T₁}
    {r t : ℝ} {E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link} (hn : 0 < n)
    {R : G.diagram.Mark → H.diagram.Mark → Prop} (hs : S.Shows G H (some .reidemeister) R r t)
    (hE : IsClosedPart F.tangle S.carrier r t E) :
    AreMapsOf hn he he' E {f | TangleMovie.IsAssignedMap R n (some .reidemeister) f} ∧
      eulerCharacteristic E.surface = 0 := by
  obtain ⟨hrt, h0, h1, h⟩ := hs
  obtain ⟨T, hT, he₂, c, ρ, E', I, s', hk', h2, h3, h4, hρ, hU, hR, hG, hH⟩ :=
    exists_closedReidemeister hE hrt h0 h1 h
  have hV := openDisc_subset c ρ
  have hM := isClosedMarks_closedDatum he
  have hM₂ := isClosedMarks_closedDatum (G := onTangle H T hT) he₂
  have hR' := isMarkMatching_of_agreeOff (G' := onTangle H T hT) hM hM₂ (hV.trans hU) hR
  have h5 := marksAgreeOff (G' := onTangle H T hT) hM hM₂ hU hV hR hR' hG hH
  rw [image_disc_eq hρ, image_openDisc_eq hρ] at h5
  have h6 := (h2.isClosedStep hn hk' h5 hM.loopMarks_pos hM₂.loopMarks_pos).areMapsOf
    (H := onTangle H T hT) (hR := hR')
  have h7 := areMapsOf_id hn hT he₂ I h3
  refine ⟨by simpa only [image2_singleton_right, LinearMap.id_comp, image_id'] using
    (h6.1.comp h7.1).congr h4.symm, ?_⟩
  rw [Knot.LinkCobordism.eulerCharacteristic_congr h4,
    Knot.LinkCobordism.eulerCharacteristic_surface_stack, h6.2, h7.2]
  rfl

end FurtherTheorems.TangleCobordism
