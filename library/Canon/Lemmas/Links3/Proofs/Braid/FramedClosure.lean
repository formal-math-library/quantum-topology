import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Lemmas.Braid.FramedClosureVertical
import Canon.Lemmas.Links3.Proofs.Braid.BraidStrands
import Canon.Lemmas.Links3.Proofs.Knot.FramedLinks

/-!
# The closure of a braid as a framed link

In some proofs a framed link with components of period one is a closure of a braid when the
closed-up diagram of a word of the braid represents it with the blackboard framing. Officially it is
isotopic to the closed braid with the vertical field. The two notions agree.

## Main results

* `Published3.Links.isFramedClosure_iff`
-/

namespace Published3.Links

open Bridge.Braid

variable {m n : ℕ} {β : Braid.BraidGroup n}
  {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}

/-- The official closure of a braid with the blackboard framing is one in the sense of the
proofs. -/
theorem isFramedClosure_of_isBlackboardClosure (h : Braid.IsBlackboardClosure β K) :
    Canon.BraidGroup.IsFramedClosure (groupEquiv n β) K.toPeriodOneFramed := by
  obtain ⟨w, K₀, rfl, ⟨f, h₀⟩, hb, hiso⟩ := h
  obtain ⟨v, hv, g, -, hG, hnum⟩ := h₀.exists_isLabelledClosure
  obtain ⟨ε, hε, hK⟩ := K₀.exists_forall_linkingIntegral_pushoff_eq_framingNumber
  have hvia := Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := ⟨K₀.toLink.toPeriodOne, v, hv⟩) (G := K₀.toPeriodOneFramed) (Equiv.refl (Fin m)) .refl
    (fun _ => .id) (fun _ _ => rfl) fun c : Fin m => by
      obtain ⟨δ, hδ, hc⟩ := h₀.exists_pos_linkingIntegral_pushoff_eq hb c
      have e := ((hK _ (lt_min hε hδ) (min_le_left _ _) c).1).symm.trans
        (hc _ (lt_min hε hδ) (min_le_right _ _))
      rw [hnum]
      exact_mod_cast mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) e
  obtain ⟨w', hw', hD⟩ := hG.isFramedClosure
  refine ⟨w', hw'.trans (BraidStrands.ofWord_eq w), ?_⟩
  exact (hD.of_isIsotopic hvia.isIsotopic).of_isIsotopic
    hiso.isIsotopicVia_toPeriodOneFramed.isIsotopic

/-- **Framed closures.** A framed link is a closure of a braid with the blackboard framing in the
sense of the proofs, its components being parametrised with period one, if and only if it is one
officially. -/
theorem isFramedClosure_iff :
    Canon.BraidGroup.IsFramedClosure (groupEquiv n β) K.toPeriodOneFramed ↔
      Braid.IsBlackboardClosure β K := by
  refine ⟨fun h => ?_, isFramedClosure_of_isBlackboardClosure⟩
  obtain ⟨m', K', hK'⟩ := Braid.exists_framedLink_isBlackboardClosure β
  have hiso := (isFramedClosure_of_isBlackboardClosure hK').isIsotopic h
  obtain rfl : m' = m := Fin.equiv_iff_eq.1 ⟨hiso.choose⟩
  exact hK'.of_equivalent ((FramedLinks.isIsotopic_agreement K' K).1 hiso)

end Published3.Links
