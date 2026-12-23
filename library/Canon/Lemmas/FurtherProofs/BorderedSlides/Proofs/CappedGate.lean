/-
Places for the slides of arcs over α-circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Existence
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.ArcGate

/-!
# Places for the slides of arcs

## Main results

* `FurtherProofs.BorderedSlides.IsArcAnnulus.exists_isTipSite`: some stage has a place for the
  slide of an arc in its gate.
-/

open scoped Manifold
open Set BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open FloerTheory.BorderedMoves (AlphaCurves)
open FurtherProofs.BorderedNice Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  {H : AnalyticBorderedDiagram Z} {A : AlphaCurves H 1} {b : Bool} {i : Fin (2 * k)}
  {j : Fin H.alphaCount} {U : Set ℂ} {g : ℂ → H.Surface}

/-- **A place for the slide of an arc** in the gate between the arc and the circle. -/
theorem IsArcAnnulus.exists_isTipSite (h : IsArcAnnulus A b i j U g) (hk : 0 < k) :
    ∃ (γ : Fin C.genus → Circle → Capped C H) (n : ℕ) (w : Fin n → Capped C H) (ρ : ℝ)
      (b' : Fin H.genus → Circle → Capped C H), IsBased γ w (betaFamily C H) b' ρ ∧
      IsPolygonal γ w b' ρ ∧
      ∃ G : (stageSystem γ b' (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation,
        (∀ z, ¬ G.toSquareMap.marked z → G.toSquareMap.half z ≤ 2) ∧
        ∃ t e, IsTipSite (dualCurves G) t e ∧
          dartSign (M := (dualFrame G).toSquareMap) e = -1 ∧ (dualCurves G).beta t = .inr i ∧
          (dualCurves G).beta e = .inl (.inr j) ∧
          (stageSystem γ b' (stageBase C H ρ w)).swap.regionSet
            (dartRegion (dualFrame G).isTransverse t) ⊆ right C H '' (g '' slideGate) := by
  obtain ⟨Q, hQ, hc, ho, hl, hseg, hi, hj, hg⟩ := h.exists_gate C
  obtain ⟨γ, n, w, ρ, b', hb, hp, G, hG, t, e, hs, he, hti, hej, hR⟩ :=
    BorderedSlides.exists_isTipSite hk hQ hc ho hl hseg (by simp) hi hj
  exact ⟨γ, n, w, ρ, b', hb, hp, G, hG, t, e, hs, he, hti, hej, hR.trans hg⟩

end FurtherProofs.BorderedSlides
