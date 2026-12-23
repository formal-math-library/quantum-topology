/-
Two arcs with exchanged ends redrawn as the two sides of a saddle.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedMaps
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedTangleMaps
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleDiagrams
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleSheet
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.FloerLinks.MoveStep.Placement.BigonMove
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MovedModels
import Canon.Lemmas.FloerLinks.MoveStep.Placement.SaddleOrder

/-!
# Saddles redrawn

Two diagrams that agree outside a disc, inside which each is two arcs without crossings, with the
same entries and the exits exchanged, are redrawn with a standard saddle in a smaller disc, where
they have a flat map by a disc that is a tangle map.

## Main results

* `FloerLinks.MorseFlat.isMoveShape_of_isArcIndex`: numbered arcs without crossings are a shape.
* `FloerLinks.MorseFlat.exists_saddleRedrawing`: the redrawn saddle.
-/

open Set GlFoam GlFoam.Witness FoamCat Jordan
open FloerLinks.MovePlacement
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Numbered arcs in a disc without crossings have the shape of a tangle of arcs. -/
theorem isMoveShape_of_isArcIndex {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a : ℕ} {L : Fin a → ℕ}
    {g : Fin a → ℕ → Fin D.numEdges} (h : IsArcIndex D U L g) (hn : D.numCrossings = m) :
    IsMoveShape D U m a 0 := by
  have hset : {e | InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'} =
      range fun i => g i 0 := by
    ext e
    constructor
    · intro he
      obtain ⟨i, k, hk, rfl⟩ := h.cover e he.1
      exact ⟨i, by rw [h.eq_of_isEntry hk he]⟩
    · rintro ⟨i, rfl⟩
      exact h.isEntry i
  refine ⟨hn, ?_, fun e he => ?_, fun _ x hx => ?_, fun _ x _ hx => ?_⟩
  · rw [hset, ncard_range_of_injective fun i j e =>
      (h.inj i j 0 (h.length_pos i) 0 (h.length_pos j) e).1, Nat.card_fin]
  · obtain ⟨i, k, hk, rfl⟩ := h.cover e he
    exact ⟨g i 0, h.isEntry i, (h.sameArc_iff (h.length_pos i) hk).2 rfl⟩
  all_goals exact absurd hx (by omega)

/-- Where the chart of a disc reads a point of the standard disc that is moved onto it. -/
theorem unitChart_dilation {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (q : ℤ × ℤ) :
    unitChart o hρ ((dilation 0 o standardSquare.r_pos hρ).map (intPoint q)) =
      ⟨(q.1 : ℝ) / 5, (q.2 : ℝ) / 5⟩ := by
  rw [dilation_apply]
  have := hρ.ne'
  apply Complex.ext <;>
    simp [unitChart, planeVector, dilate, intPoint, standardSquare] <;> field_simp

/-- **Two exchanged pairs of arcs redrawn as a saddle.** -/
theorem exists_saddleRedrawing {N m : ℕ} {D D' : DrawnDiagram} {o : ℝ × ℝ} {R : ℝ}
    {L L' : Fin 2 → ℕ} {g : Fin 2 → ℕ → Fin D.numEdges} {g' : Fin 2 → ℕ → Fin D'.numEdges}
    (hR : 0 < R) (hag : AgreeOutside D D' (roundDisc o R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc o R))
    (ht : TouchesRimAtEnds D (roundDisc o R)) (ht' : TouchesRimAtEnds D' (roundDisc o R))
    (hn : D.numCrossings = m) (hn' : D'.numCrossings = m)
    (h : IsArcIndex D (roundDisc o R) L g) (h' : IsArcIndex D' (roundDisc o R) L' g')
    (hrim : ∀ x, h'.rimPoint x = h.rimPoint (exchangeExits x)) :
    ∃ (E E' : DrawnDiagram) (ρ : ℝ) (H H' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      0 < ρ ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      (TouchesRimAtEnds E (roundDisc o ρ) ∧ TouchesRimAtEnds E' (roundDisc o ρ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (H.trans χ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (H'.trans χ)) ∧
      EqOn H H' (interior (roundDisc o ρ))ᶜ ∧ H '' roundDisc o ρ = roundDisc o R ∧
      (E.numCrossings = m ∧ E'.numCrossings = m) ∧
      (IsMoveShape E (roundDisc o ρ) m 2 0 ∧ IsMoveShape E' (roundDisc o ρ) m 2 0) ∧
      ∃ (T : LocalTerm N) (F : GradedChainMap N E E' ((N : ℤ) - 1)),
        IsFlatMap (roundDisc o ρ) T F ∧ T.IsDiscs False ∧
          TangleMaps.IsTangleMap (roundDisc o ρ) m F := by
  have hρ : 0 < R / 2 := half_pos hR
  set ρ := R / 2
  set Φ := dilation 0 o standardSquare.r_pos hρ with hΦ
  have himg : Φ.map '' saddleDisc = roundDisc o ρ := image_dilation _ _
  -- the arcs of the diagrams
  obtain ⟨hγ, hγt⟩ := crossingTimes_eq_empty h two_pos hR hag.2.2.2.2.2.1 ht hn
  obtain ⟨hδ, hδt⟩ := crossingTimes_eq_empty h' two_pos hR hag.2.2.2.2.2.2.1 ht' hn'
  set z := fun x => unitChart o hγ.pos (h.rimPoint x) with hz
  classical
  set b : Bool := decide (0 < chordSide (z (0, false)) (z (0, true)) (z (1, false))) with hb
  -- those of the model
  have hagS := Φ.agreeOutside_diagram (agreeOutside_saddleDiagram b)
  rw [himg] at hagS
  have htS : ∀ u, TouchesRimAtEnds (Φ.diagram (saddleDiagram b u)) (roundDisc o ρ) := fun u =>
    himg ▸ touchesRimAtEnds_diagram Φ (touchesRimAtEnds_saddleDiagram b u)
  have hS : ∀ u, IsArcIndex (Φ.diagram (saddleDiagram b u)) (roundDisc o ρ) (fun _ => 3)
      (saddleArc b u) := fun u => himg ▸ (isArcIndex_saddleDiagram b u).moved Φ
  have hSrim : ∀ u x, (hS u).rimPoint x =
      Φ.map ((isArcIndex_saddleDiagram b u).rimPoint x) := by
    rintro u ⟨i, _ | _⟩ <;> rfl
  have hrimS : ∀ x, (hS true).rimPoint x = (hS false).rimPoint (exchangeExits x) := fun x => by
    rw [hSrim, hSrim, rimPoint_saddleDiagram]
  obtain ⟨hγS, hγSt⟩ := crossingTimes_eq_empty (hS false) two_pos hρ hagS.2.2.2.2.2.1 (htS false)
    (show (0 : ℕ) = 0 + 0 from rfl)
  obtain ⟨hδS, hδSt⟩ := crossingTimes_eq_empty (hS true) two_pos hρ hagS.2.2.2.2.2.2.1 (htS true)
    (show (0 : ℕ) = 0 + 0 from rfl)
  have ends : ∀ {E : DrawnDiagram} {σ : ℝ} {Ls : Fin 2 → ℕ} {gs : Fin 2 → ℕ → Fin E.numEdges}
      (hs : IsArcIndex E (roundDisc o σ) Ls gs) (i : Fin 2),
      (hs.chain i).path 0 = hs.rimPoint (i, false) ∧
        (hs.chain i).path 1 = hs.rimPoint (i, true) := fun hs i =>
    ⟨hs.arcEnd_chain (i, false), hs.arcEnd_chain (i, true)⟩
  -- their order
  have hord : HaveSameOrder o o R ρ h.rimPoint (hS false).rimPoint := by
    refine haveSameOrder_of_exchanged hγ hδ hγS hδS (ends h)
      (fun i => ⟨(ends h' i).1.trans (hrim _), (ends h' i).2.trans (hrim _)⟩) (ends _)
      (fun i => ⟨(ends _ i).1.trans (hrimS _), (ends _ i).2.trans (hrimS _)⟩)
      h.rimPoint_injective (hS false).rimPoint_injective ?_
    show 0 < chordSide (z (0, false)) (z (0, true)) (z (1, false)) ↔ _
    rw [← decide_eq_true_iff (p := 0 < chordSide (z (0, false)) (z (0, true)) (z (1, false))),
      ← hb, hSrim, hSrim, hSrim]
    have hpts : ((saddleEnds b false (saddleEdge (saddleArc b false 0 0))).1,
        (saddleEnds b false (saddleEdge (saddleArc b false 0 2))).2,
        (saddleEnds b false (saddleEdge (saddleArc b false 1 0))).1) =
        (if b then (3, 4) else (-3, 4), if b then (-3, 4) else (3, 4),
          if b then (-3, -4) else (3, -4)) := by
      clear_value b
      cases b <;> decide +kernel
    obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj hpts
    obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
    show b = true ↔ 0 < chordSide (unitChart o hρ (Φ.map (intPoint _)))
      (unitChart o hρ (Φ.map (intPoint _))) (unitChart o hρ (Φ.map (intPoint _)))
    rw [hΦ, unitChart_dilation, unitChart_dilation, unitChart_dilation]
    rw [show (3 : ℕ) - 1 = 2 from rfl, h₁, h₂, h₃]
    clear_value b
    cases b <;> norm_num [chordSide, Complex.mul_im]
  -- the redrawing
  have matching : ∀ {E F : DrawnDiagram} {Le Lf : Fin 2 → ℕ} {ge : Fin 2 → ℕ → Fin E.numEdges}
      {gf : Fin 2 → ℕ → Fin F.numEdges} (he : IsArcIndex E (roundDisc o ρ) Le ge)
      (hf : IsArcIndex F (roundDisc o R) Lf gf), FitsDisc E (roundDisc o ρ) 0 →
      TouchesRimAtEnds E (roundDisc o ρ) → FitsDisc F (roundDisc o R) m →
      TouchesRimAtEnds F (roundDisc o R) → IsArcs o ρ (fun i => (he.chain i).path) ∅ →
      IsArcs o R (fun i => (hf.chain i).path) ∅ → IsChainSystem.crossingTimes he.chain = ∅ →
      IsChainSystem.crossingTimes hf.chain = ∅ → HasMatching he hf :=
    fun he hf fe te ff tf ae af ce cf => hasMatching_of_carries hρ hR fe te ff tf (first := true)
      (by simp [ce]) (by simp [cf]) fun _ hT _ hends => exists_homeomorph_simple ae af hT hends
  obtain ⟨E, E', H, H', hEE', ⟨hin, hin'⟩, hapE, htE, hdraw, hdraw', heq, hH, -⟩ :=
    exists_redrawn_of_matching two_pos hρ (half_lt_self hR) hag hap hap' hclean h h' exchangeExits
      exchangeExits_snd hrim hagS (crossingsApart_diagram Φ (crossingsApart_saddleDiagram b _))
      (crossingsApart_diagram Φ (crossingsApart_saddleDiagram b _)) (htS false) (htS true)
      (hS false) (hS true) hrimS hord
      (matching (hS false) h hagS.2.2.2.2.2.1 (htS false) hag.2.2.2.2.2.1 ht hγS hγ hγSt hγt)
      (matching (hS true) h' hagS.2.2.2.2.2.2.1 (htS true) hag.2.2.2.2.2.2.1 ht' hδS hδ hδSt hδt)
  have hshape : ∀ {u} {F : DrawnDiagram}, SameInside (Φ.diagram (saddleDiagram b u)) F
      (roundDisc o ρ) 0 m → IsMoveShape F (roundDisc o ρ) m 2 0 := fun {u F} hs =>
    isMoveShape_of_sameInside hs (isMoveShape_of_isArcIndex (hS u) rfl)
  have hE : IsMoveShape E (roundDisc o ρ) m 2 0 := hshape hin
  have hE' : IsMoveShape E' (roundDisc o ρ) m 2 0 := hshape hin'
  refine ⟨E, E', ρ, H, H', hρ, hapE, htE, hdraw, hdraw', heq, hH, ⟨hE.1, hE'.1⟩, ⟨hE, hE'⟩, ?_⟩
  -- the map, in the standard disc
  obtain ⟨F, rfl⟩ : ∃ F, Φ.diagram F = E := ⟨Φ.symm.diagram E, Φ.diagram_diagram_symm E⟩
  obtain ⟨F', rfl⟩ : ∃ F', Φ.diagram F' = E' := ⟨Φ.symm.diagram E', Φ.diagram_diagram_symm E'⟩
  have hU : Φ.symm.map '' roundDisc o ρ = saddleDisc := by
    rw [← himg, image_image]
    simp only [OrientedAffine.symm, AffineEquiv.symm_apply_apply, image_id']
  have h₁ := Φ.symm.agreeOutside_diagram hEE'
  have h₂ := Φ.symm.sameInside_diagram hin
  have h₃ := Φ.symm.sameInside_diagram hin'
  rw [hU] at h₁ h₂ h₃
  simp only [Φ.diagram_symm_diagram] at h₁ h₂ h₃
  have hFn : F.numCrossings = m := hE.1
  obtain ⟨T, G, hG, hTd, hT⟩ := standardSquare.exists_isTangleMap_saddle (b := b) (N := N)
    (hFn.symm ▸ h₁) ((show F'.numCrossings = m from hE'.1).trans hFn.symm)
    (h₂.1.symm.trans (discSegments_saddleDiagram b false))
    (h₃.1.symm.trans (discSegments_saddleDiagram b true))
  rw [hFn] at hT
  refine ⟨Φ.term T, Φ.chainMap G, ?_, Φ.isDiscs_term hTd, ?_⟩
  · exact himg ▸ isFlatMap_chainMap Φ hG
  · exact himg ▸ isTangleMap_chainMap Φ hT

end FloerLinks.MorseFlat

end
