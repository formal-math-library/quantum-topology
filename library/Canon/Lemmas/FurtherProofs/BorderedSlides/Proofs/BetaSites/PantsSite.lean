/-
The site of a slide of a β-circle in its pants.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Based
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.PantsSquare
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.SquareStrip
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.StripClass
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.TrackedSite

/-!
# The site of a slide in its pants

An isotopy leads from the β-circles of a diagram to a stage of bigons and squares with a site for a
slide in the moved pants of a slide of a β-circle.  First there is a square between the two circles
in the moved pants.  It grows to a strip, whose faces are tracked up to the site.  With each face of
the strip the outer circle of the pants moves out a little.

## Main results

* `FurtherProofs.BorderedSlides.IsSlidePants.exists_site`: the site.
-/

open scoped Manifold ContDiff
open Set Function BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FloerAnalysis.HS (PantsShape)
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {i j : Fin H.genus}

/-- Faces at a free circle of a full stage are unmarked. -/
theorem IsTrackedStage.not_marked {C : AnalyticBorderedDiagram Z.reverse}
    {γ : Fin C.genus → Circle → Capped C H} {n : ℕ} {w : Fin n → Capped C H}
    {b₀ : Fin H.genus → Circle → Capped C H} {K : Set (Capped C H)} {L : LineMap}
    {p pI pJ : L.toMap.Dart → Prop}
    (hL : IsTrackedStage γ w b₀ (fun b => IsFull γ w b₀ b) K i j L p pI pJ) {x : L.toMap.Dart}
    (hx : pI x) : ¬ L.toMap.marked x := by
  obtain ⟨φ, -, h, G, g, -, hI, -⟩ := hL
  rw [← g.toEquiv.apply_symm_apply x] at hx ⊢
  rw [g.marked]
  exact fun ⟨l, hl⟩ => (h.isCapBase.mem l).1
    (.inl (regionSet_subset_outer_of_free (i := i) h.isFreeSystem G (hI _ hx) hl))

/-- **The site of a slide of a β-circle.**  An isotopy on the side of the diagram leads from the
β-circles to a stage of bigons and squares with a site for the slide in the moved pants. -/
theorem IsSlidePants.exists_site {p : PantsShape} {ψ : ℂ → H.Surface} {O : Set ℂ}
    (hp : IsSlidePants H i j p ψ O) (C : AnalyticBorderedDiagram Z.reverse) (hk : 0 < k) :
    ∃ (γ : Fin C.genus → Circle → Capped C H) (n : ℕ) (w : Fin n → Capped C H) (ρ : ℝ)
      (φ : Capped C H → Capped C H), Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      IsBased γ w (betaFamily C H) (fun l => φ ∘ betaFamily C H l) ρ ∧
      IsPolygonal γ w (fun l => φ ∘ betaFamily C H l) ρ ∧
      ∃ (G : (stageSystem γ (fun l => φ ∘ betaFamily C H l) (stageBase C H ρ w)).CurveFrame
          (cappedFrame C H).orientation) (t e : _),
        (∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2) ∧
        IsTipSite (stageCurves G) t e ∧ (stageCurves G).beta t = .inr i ∧
        (stageCurves G).beta e = .inr j ∧
        (stageSystem γ (fun l => φ ∘ betaFamily C H l) (stageBase C H ρ w)).regionSet
          (dartRegion G.isTransverse t) ⊆ φ '' (right C H '' (ψ '' p.pants)) := by
  obtain ⟨q, hq⟩ := exists_isInner p
  obtain ⟨q', hq', hq'p⟩ := hq.exists_between
  have hcl : ∀ {q : PantsShape}, IsInner q p → IsCompact (right C H '' (ψ '' q.pants)) :=
    fun {q} hq => hp.isCompact_capped C q.isCompact_pants.isClosed hq.pants_subset
  have hin : ∀ {q : PantsShape}, IsInner q p → IsSlidePants H i j q ψ O := fun hq =>
    hp.shrink hq.pants_subset hq.oldLeft hq.oldRight hq.keptLeft hq.keptRight
  -- the first square
  obtain ⟨γ, n, w, φ, hφ, hfull, h3, G, u, hi, hj, hu, hR⟩ := (hin hq).exists_square C hk
  obtain ⟨pI, pJ, hL, hs⟩ := hfull.exists_isStrip hφ hp.ne G hi hj hu hR
  obtain ⟨x, rfl⟩ : ∃ x, u = (lineMap G).toMap.fA x := ⟨_, ((lineMap G).toMap.fA_fA u).symm⟩
  -- a second one
  have hI := (hs.onI_fA x).1 hs.onI_fst
  obtain ⟨hx, hfar⟩ := hs.not_sameFace_of_square hu fun e =>
    turn_turn_ne G h3 hi (((lineMap G).toMap.fA_fA x).symm ▸ e)
  have h := canPush_beyond (hL.not_marked hI)
  have hL' := hL.lengthen isStageClass_full (fun hb => hb.isCrossed) (hcl hq).isClosed hp.ne
    ((hin hq'p).isWider C hq') (fun hxy hx => hx.trans hxy) hs.not_marked h hs.inside_fst hx hfar hI
    ((hs.onJ_fA _).1 ((lineMap G).toMap.sA_fA x ▸ hs.onJ_fst))
  -- a based stage
  obtain ⟨ρ, hρ, L, _, _, _, _, _, hL, hs⟩ :=
    hL'.exists_based (hcl hq'p) ((hin hq'p).capped_subset_outer C) (hs.lengthen hx hfar h)
  -- tracked faces and the site
  obtain ⟨L, T, ⟨_, ⟨r, hr, rfl⟩, hL⟩⟩ := (isStripClass (γ := γ) (w := w) hρ.2 hp.ne
    (𝒦 := (fun q : PantsShape => right C H '' (ψ '' q.pants)) '' {q | IsInner q p})
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact (hcl hq).isClosed)
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q', hq', hq'p⟩ := hq.exists_between
      exact ⟨_, ⟨q', hq'p, rfl⟩, (hin hq'p).isWider C hq'⟩)).exists_tracking
        ⟨_, ⟨q', hq'p, rfl⟩, hL⟩ hs
  obtain ⟨φ, hφ, hb, hpoly, G, t, e, hn, hsite, ht, he, hR⟩ :=
    hL.exists_site (hcl hr).isClosed hp.ne hρ.2
  exact ⟨γ, n, w, ρ, φ, hφ, hb, hpoly, G, t, e, hn, hsite, ht, he,
    hR.trans (image_mono (image_mono (image_mono hr.pants_subset)))⟩

end FurtherProofs.BorderedSlides

end
