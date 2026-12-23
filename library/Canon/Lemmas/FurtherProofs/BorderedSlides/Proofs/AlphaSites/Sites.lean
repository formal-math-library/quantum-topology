/-
Stages of bigons and squares with a place for a slide of a lower circle in a given set.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.DoubleFinger
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.FirstPocket
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Renamed
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.TipSite

/-!
# Places for the slides of lower circles

## Main results

* `FurtherProofs.BorderedSlides.exists_isTipSite_of_isGate`: the place at a gate.
* `FurtherProofs.BorderedSlides.IsFull.exists_isTipSite`: the place that a square of a full stage
  leads to.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedNice Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {Q : Set (Capped C H)}
  {x : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)} {L : LineMap} {t : L.toMap.Dart}

/-- **From a stage with a gate in `Q` fingers lead to a place for a slide in `Q`**, in a stage of
bigons and squares. -/
theorem exists_isTipSite_of_isGate {j : Fin H.alphaCount} (hx : x ≠ .inl (.inr j))
    (hg : IsGate L t) (hL : IsSquareModelled γ w b₀ ρ Q x (.inl (.inr j)) L t) :
    ∃ b, IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ ∧
      ∃ G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation,
        (∀ z, ¬ G.toSquareMap.marked z → G.toSquareMap.half z ≤ 2) ∧
        ∃ t e, IsTipSite (dualCurves G) t e ∧
          dartSign (M := (dualFrame G).toSquareMap) e = -1 ∧ (dualCurves G).beta t = x ∧
          (dualCurves G).beta e = .inl (.inr j) ∧
          (stageSystem γ b (stageBase C H ρ w)).swap.regionSet
            (dartRegion (dualFrame G).isTransverse t) ⊆ Q := by
  obtain ⟨L', t', ⟨hg', b, hb, hp, G, g, d, rfl, hQ, hdx, hdy⟩, hs, hs', hhalf⟩ :=
    isGateClass.exists_half_le_two ⟨hg, hL⟩
  have hd : g.symm.toEquiv (g.toEquiv d) = d := g.toEquiv.symm_apply_apply d
  have hG : ∀ z, ¬ G.toSquareMap.marked z → G.toSquareMap.half z ≤ 2 := fun z hz =>
    (g.half_eq z).symm.trans_le (hhalf _ ((g.marked z).not.2 hz))
  have hgd : IsGate (lineMap G) d := hd ▸ hg'.map g.symm
  have hsd : ∀ f, HasMarkedSide f (lineMap G) d := by
    rintro (_ | _)
    exacts [hd ▸ hs.map g.symm, hd ▸ hs'.map g.symm]
  have hdx' := (stageCurves_alpha_eq_iff G).2 hdx
  obtain ⟨t, e, hte, hsign, ht, he, hR⟩ := hb.exists_isTipSite_of_isGate hp G hG hgd hsd
    ((stageCurves_alpha_eq_iff G).2 hdy) (hdx' ▸ hx)
  exact ⟨b, hb, hp, G, hG, t, e, hte, hsign, ht.trans hdx', he, hR.trans_subset hQ⟩

/-- **From a full stage with a square in `Q` fingers lead to a place for a slide in `Q`**, in a
stage of bigons and squares, if a bigon is beyond the edge of the square on an α-circle. -/
theorem IsFull.exists_isTipSite {b : Fin H.genus → Circle → Capped C H} (h : IsFull γ w b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {t : (stageSystem γ b w).Dart}
    (hQ : (stageSystem γ b w).regionSet (dartRegion G.isTransverse t) ⊆ Q) (ho : Q ⊆ outer C H)
    (hseg : ∀ ρ ∈ Ioo (1 / 2 : ℝ) 1, segPoint C H ρ ∉ Q) {j : Fin H.alphaCount}
    (hx : (t.1 : Capped C H) ∈ range (lowerCircle C H x)) (hxj : x ≠ .inl (.inr j))
    (hj : ((G.toSquareMap.sB t).1 : Capped C H) ∈ range (lowerCircle C H (.inl (.inr j))))
    (hs : HasTip G.toSquareMap t) :
    ∃ ρ b, IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ ∧
      ∃ G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation,
        (∀ z, ¬ G.toSquareMap.marked z → G.toSquareMap.half z ≤ 2) ∧
        ∃ t e, IsTipSite (dualCurves G) t e ∧
          dartSign (M := (dualFrame G).toSquareMap) e = -1 ∧ (dualCurves G).beta t = x ∧
          (dualCurves G).beta e = .inl (.inr j) ∧
          (stageSystem γ b (stageBase C H ρ w)).swap.regionSet
            (dartRegion (dualFrame G).isTransverse t) ⊆ Q := by
  obtain ⟨ρ, L, t, ht, hL⟩ := h.exists_pocket G hQ ho hseg hx hxj hj hs
  obtain ⟨L, t, hL, ht⟩ := isPocketClass.exists_isGate hL ht
  exact ⟨ρ, exists_isTipSite_of_isGate hxj ht hL⟩

end FurtherProofs.BorderedSlides
