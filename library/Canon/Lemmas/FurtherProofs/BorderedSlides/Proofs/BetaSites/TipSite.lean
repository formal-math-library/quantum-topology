/-
Sites of slides between free circles of a stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.SideMarks
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CircleDarts
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Sites
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageNice

/-!
# Sites of slides between free circles

A square of a stage between two free circles, with a marked face beyond one of them and an unmarked
bigon beyond the other one, is the site of a slide.

## Main results

* `FurtherProofs.BorderedNice.IsBased.isTipSite`: the site of a slide.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedSlides

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

/-- **The site of a slide** of a free circle over another one: a square between them with a marked
face beyond the first one and an unmarked bigon beyond the second one. -/
theorem IsBased.isTipSite (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    (hside : IsSided G.toSquareMap)
    {t e : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (he : e = G.toSquareMap.sA (G.toSquareMap.sB t))
    (ht : ¬ G.toSquareMap.marked t) (hm : G.toSquareMap.marked (G.toSquareMap.fB t))
    (htip : G.toSquareMap.sA (G.toSquareMap.fB e) = G.toSquareMap.sB (G.toSquareMap.fB e))
    (hmt : ¬ G.toSquareMap.marked (G.toSquareMap.fB e))
    {i j : Fin H.genus} (hij : i ≠ j) (hi : (stageCurves G).beta t = .inr i)
    (hj : (stageCurves G).beta e = .inr j) : IsTipSite (stageCurves G) t e := by
  have hfree : ∀ {x} {l : Fin H.genus}, (stageCurves G).beta x = .inr l →
      x ∈ (stageCurves G).free := fun hx => by
    obtain ⟨s, hs⟩ := (stageCurves_beta_eq_iff G).1 hx
    exact (congrArg (· ∈ outer C H) hs).mp (h.isFreeSystem.mem_outer _ s)
  have hmark : ∀ x, ∃ i : ℤ, G.toSquareMap.marked ((turn G.toSquareMap ^ i) x) := fun x =>
    let ⟨_, hy, hmy⟩ := hside x
    exists_marked_turn_zpow hy hmy
  exact
    { nice := h.isNiceMap G hp hhalf
      eq_sA := he
      not_marked := ht
      marked_beyond := hm
      tip := htip
      not_marked_tip := hmt
      marked_side := hmark e
      marked_side_tip := hmark _
      beta_ne := fun e => hij (Sum.inr_injective (hi.symm.trans (e.trans hj)))
      circle := fun x hx => exists_mem_crossing_turn G ((upperIndex C H).injective hx)
      free := fun x hx => hfree (hx.trans hj)
      free_sA := fun x hx _ => hfree (hx.trans hi)
      full := ⟨j, hj.symm⟩ }

end FurtherProofs.BorderedNice
