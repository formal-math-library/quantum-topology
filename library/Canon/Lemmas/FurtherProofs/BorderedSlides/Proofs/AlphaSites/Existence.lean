/-
Places for the slides of lower circles over α-circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.CapCircles
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Represents
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.FirstGate
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Sites

/-!
# Places for slides in a given set

A connected open set on the side of the diagram joins a lower circle to an α-circle.  Then some
stage of bigons and squares has a place for the slide of the first circle over the second one in
this set.

## Main results

* `FurtherProofs.BorderedSlides.exists_isTipSite`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Manifold3 (circleSet)
open FurtherProofs.BorderedNice Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z}

/-- **A place for the slide of a lower circle over an α-circle** in a given set between them, in a
stage of bigons and squares. -/
theorem exists_isTipSite (hk : 0 < k) {Q : Set (Capped C H)} (hQ : IsOpen Q)
    (hc : IsPreconnected Q) (ho : Q ⊆ outer C H) (hl : Disjoint Q (circleSet (lowerCircle C H)))
    (hseg : ∀ ρ ∈ Ioo (1 / 2 : ℝ) 1, segPoint C H ρ ∉ Q)
    {x : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)} {j : Fin H.alphaCount}
    (hxj : x ≠ .inl (.inr j)) (hx : Borders Q x) (hj : Borders Q (.inl (.inr j))) :
    ∃ (γ : Fin C.genus → Circle → Capped C H) (n : ℕ) (w : Fin n → Capped C H) (ρ : ℝ)
      (b : Fin H.genus → Circle → Capped C H), IsBased γ w (betaFamily C H) b ρ ∧
      IsPolygonal γ w b ρ ∧
      ∃ G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation,
        (∀ z, ¬ G.toSquareMap.marked z → G.toSquareMap.half z ≤ 2) ∧
        ∃ t e, IsTipSite (dualCurves G) t e ∧
          dartSign (M := (dualFrame G).toSquareMap) e = -1 ∧ (dualCurves G).beta t = x ∧
          (dualCurves G).beta e = .inl (.inr j) ∧
          (stageSystem γ b (stageBase C H ρ w)).swap.regionSet
            (dartRegion (dualFrame G).isTransverse t) ⊆ Q := by
  obtain ⟨γ, hγ⟩ := exists_isCapSystem C H hk
  obtain ⟨b₁, hb₁, hc₁⟩ := (isFreeSystem_betaFamily hγ).exists_isCrossed
  obtain ⟨n, w, _, h₁⟩ := hb₁.exists_isBased hc₁
  obtain ⟨b₂, h₂⟩ := exists_isFull hb₁ hc₁ h₁.isCapBase
  obtain ⟨b₃, h₃, G, t, htQ, htx, htj, ht⟩ := h₂.exists_gate hQ hc ho hl hxj hx hj
  exact ⟨γ, n, w, h₃.exists_isTipSite G htQ ho hseg htx hxj htj ht⟩

end FurtherProofs.BorderedSlides
