/-
Events slid along the plane.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedMaps
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.UnionDrawing

/-!
# Events slid along the plane

A move or a flat piece slid along the plane with the placements of its two drawings is an event
of the same cobordism, so events may be had right of the axis.

## Main results

* `FurtherProofs.SplitProduct.exists_shift_event`: a slide putting an event right of the axis.
* `FurtherProofs.SplitProduct.exists_shifted_move`: the slid move.
* `FurtherProofs.SplitProduct.exists_shifted_flat`: the slid flat piece.
-/

open Set GlFoam FoamCat Knot FloerLinks
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Y Y' : DrawnLink} {E : LinkCobordism Y.link Y'.link} {U : Set (ℝ × ℝ)}

/-- A slide puts two drawings and a disc right of the axis. -/
theorem exists_shift_event (Y Y' : DrawnLink) (hU : IsCompact U) :
    ∃ a : ℝ, ∀ p ∈ diagramSupport (shiftedLink Y a).diagram ∪
      diagramSupport (shiftedLink Y' a).diagram ∪ (shift a).map '' U, 0 < p.1 := by
  have hs : ∀ Z : DrawnLink, IsCompact (diagramSupport Z.diagram) := fun Z =>
    isCompact_iUnion fun e => by
      rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨a, ha⟩ := exists_shift_pos (((hs Y).union (hs Y')).union hU)
  have himg : ∀ Z : DrawnLink, diagramSupport (shiftedLink Z a).diagram =
      (shift a).map '' diagramSupport Z.diagram := fun Z => by
    simp only [diagramSupport, image_iUnion, (shift a).image_segment]
  refine ⟨a, ?_⟩
  rw [himg, himg, ← image_union, ← image_union]
  rintro _ ⟨p, hp, rfl⟩
  exact ha p hp

/-- The slid placements agree outside the slid disc. -/
theorem eqOn_shift (a : ℝ) (h : EqOn Y.chart Y'.chart (interior U)ᶜ) :
    EqOn (shiftedLink Y a).chart (shiftedLink Y' a).chart
      (interior ((shift a).map '' U))ᶜ := by
  intro p hp
  refine h fun hq => hp ?_
  rw [(shift a).interior_image]
  exact ⟨_, hq, (shift a).planeHomeo.apply_symm_apply p⟩

/-- The shadow of the slid disc is that of the disc. -/
theorem image_shift (a : ℝ) : (shiftedLink Y a).chart '' ((shift a).map '' U) = Y.chart '' U := by
  rw [image_image]
  exact image_congr fun p _ => congrArg Y.chart ((shift a).planeHomeo.symm_apply_apply p)

/-- **A slid move.** -/
theorem exists_shifted_move (a : ℝ) {F : GradedChainMap N Y.diagram Y'.diagram 0}
    (hF : IsReidemeisterMap U F) (heq : EqOn Y.chart Y'.chart (interior U)ᶜ)
    (hstill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier)) :
    ∃ (V : Set (ℝ × ℝ)) (G : GradedChainMap N (shiftedLink Y a).diagram
        (shiftedLink Y' a).diagram 0), V = (shift a).map '' U ∧ IsReidemeisterMap V G ∧
      EqOn (shiftedLink Y a).chart (shiftedLink Y' a).chart (interior V)ᶜ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ (shiftedLink Y a).chart '' V →
        ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier) :=
  ⟨_, _, rfl, (shift a).isReidemeisterMap_chainMap hF, eqOn_shift a heq,
    fun t ht x hx => hstill t ht x (image_shift a ▸ hx)⟩

/-- **A slid flat piece.** -/
theorem exists_shifted_flat (a : ℝ) {d : ℤ} {T : LocalTerm N}
    {F : GradedChainMap N Y.diagram Y'.diagram d} {z₀ : ℝ} {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hF : IsFlatMap U T F) (heq : EqOn Y.chart Y'.chart (interior U)ᶜ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) Y.chart (interior U)ᶜ)
    (hH₀ : EqOn (H 0) Y.chart (diagramSupport Y.diagram))
    (hH₁ : EqOn (H 1) Y'.chart (diagramSupport Y'.diagram))
    (hstill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier))
    (hpiece : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support)) :
    ∃ (V : Set (ℝ × ℝ)) (T' : LocalTerm N) (G : GradedChainMap N (shiftedLink Y a).diagram
        (shiftedLink Y' a).diagram d) (K : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      V = (shift a).map '' U ∧ IsFlatMap V T' G ∧
      EqOn (shiftedLink Y a).chart (shiftedLink Y' a).chart (interior V)ᶜ ∧
      Continuous (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, EqOn (K t) (shiftedLink Y a).chart (interior V)ᶜ) ∧
      EqOn (K 0) (shiftedLink Y a).chart (diagramSupport (shiftedLink Y a).diagram) ∧
      EqOn (K 1) (shiftedLink Y' a).chart (diagramSupport (shiftedLink Y' a).diagram) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ (shiftedLink Y a).chart '' V →
        ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ (shiftedLink Y a).chart '' V →
        ((x, t) ∈ E.carrier ↔
          x 2 = z₀ ∧ ∃ q ∈ V, K t q = planeProj x ∧ (q, t) ∈ T'.support) := by
  have hsupp : ∀ (Z : DrawnLink), ∀ p ∈ diagramSupport (shiftedLink Z a).diagram,
      (shift a).planeHomeo.symm p ∈ diagramSupport Z.diagram := fun Z p hp => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hp
    rw [← (shift a).image_segment] at he
    obtain ⟨q, hq, rfl⟩ := he
    exact mem_iUnion.2 ⟨e, ((shift a).planeHomeo.symm_apply_apply q).symm ▸ hq⟩
  refine ⟨_, (shift a).term T, _, fun t => (shift a).planeHomeo.symm.trans (H t), rfl,
    MorseFlat.isFlatMap_chainMap (shift a) hF, eqOn_shift a heq,
    hH.comp (continuous_fst.prodMk ((shift a).planeHomeo.symm.continuous.comp continuous_snd)),
    fun t ht p hp => hout t ht fun hq => hp ?_, fun p hp => hH₀ (hsupp Y p hp),
    fun p hp => hH₁ (hsupp Y' p hp), fun t ht x hx => hstill t ht x (image_shift a ▸ hx),
    fun t ht x hx => (hpiece t ht x (image_shift a ▸ hx)).trans
      (and_congr_right fun _ => ?_)⟩
  · rw [(shift a).interior_image]
    exact ⟨_, hq, (shift a).planeHomeo.apply_symm_apply p⟩
  · rw [(shift a).support_term]
    constructor
    · rintro ⟨q, hq, e, hT⟩
      refine ⟨(shift a).map q, mem_image_of_mem _ hq, ?_, ⟨(q, t), hT, rfl⟩⟩
      show H t ((shift a).planeHomeo.symm ((shift a).planeHomeo q)) = _
      rw [Homeomorph.symm_apply_apply]
      exact e
    · rintro ⟨_, ⟨q, hq, rfl⟩, e, ⟨⟨q', t'⟩, hT, e'⟩⟩
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
      obtain rfl : q' = q := (shift a).map.injective e₁
      obtain rfl : t' = t := e₂
      refine ⟨_, hq, ?_, hT⟩
      change H t' ((shift a).planeHomeo.symm ((shift a).planeHomeo q')) = _ at e
      rwa [Homeomorph.symm_apply_apply] at e

end FurtherProofs.SplitProduct

end
