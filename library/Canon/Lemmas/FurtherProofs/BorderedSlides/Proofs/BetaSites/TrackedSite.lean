/-
Sites of slides between tracked circles of a stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.LineMaps
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Sites
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.TipSite
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TrackedStage

/-!
# Sites between tracked circles

A tracked square of a stage of bigons and squares, with a marked face beyond its edge of the first
circle and a bigon beyond that of the second one, is the site of a slide in the moved set.  Fingers
lead from tracked faces between two free circles to such a stage.

## Main results

* `FurtherProofs.BorderedSlides.IsTrackedStage.exists_isTipSite`: the site.
* `FurtherProofs.BorderedSlides.IsTrackedStage.exists_site`: fingers lead to a site.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

/-- **The site of a slide between tracked circles** of a stage of bigons and squares. -/
theorem IsTrackedStage.exists_isTipSite {K : Set (Capped C H)} {i j : Fin H.genus} (hij : i ≠ j)
    {L : LineMap} {p pI pJ : L.toMap.Dart → Prop}
    (hL : IsTrackedStage γ (stageBase C H ρ w) b₀
      (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L p pI pJ)
    (hs : IsSided L.toMap) (hn : ∀ x, ¬ L.toMap.marked x → L.toMap.half x ≤ 2)
    {t e : L.toMap.Dart} (he : e = L.toMap.sA (L.toMap.sB t)) (ht : p t) (hI : pI t) (hJ : pJ e)
    (hmt : ¬ L.toMap.marked t) (hm : L.toMap.marked (L.toMap.fB t))
    (htip : L.toMap.sA (L.toMap.fB e) = L.toMap.sB (L.toMap.fB e))
    (hme : ¬ L.toMap.marked (L.toMap.fB e)) :
    ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      IsBased γ w b₀ (fun l => φ ∘ b₀ l) ρ ∧ IsPolygonal γ w (fun l => φ ∘ b₀ l) ρ ∧
      ∃ (G : (stageSystem γ (fun l => φ ∘ b₀ l) (stageBase C H ρ w)).CurveFrame
          (cappedFrame C H).orientation) (t e : _),
        (∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2) ∧
        IsTipSite (stageCurves G) t e ∧ (stageCurves G).beta t = .inr i ∧
        (stageCurves G).beta e = .inr j ∧
        (stageSystem γ (fun l => φ ∘ b₀ l) (stageBase C H ρ w)).regionSet
          (dartRegion G.isTransverse t) ⊆ φ '' K := by
  obtain ⟨φ, hφ, ⟨hb, hpoly⟩, G, g, hK, hi, hj⟩ := hL
  set f := g.symm
  have hgg : ∀ y, g.toEquiv (f.toEquiv y) = y := g.toEquiv.apply_symm_apply
  have hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2 := fun x hx =>
    g.half_eq x ▸ hn _ (mt (g.marked x).1 hx)
  have hside : IsSided G.toSquareMap := fun x =>
    g.toEquiv.symm_apply_apply x ▸ f.marked_side (hs (g.toEquiv x))
  have hi' : (stageCurves G).beta (f.toEquiv t) = .inr i :=
    (stageCurves_beta_eq_iff G).2 (hi _ ((hgg t).symm ▸ hI))
  have hj' : (stageCurves G).beta (f.toEquiv e) = .inr j :=
    (stageCurves_beta_eq_iff G).2 (hj _ ((hgg e).symm ▸ hJ))
  have h₁ : f.toEquiv e = G.toSquareMap.sA (G.toSquareMap.sB (f.toEquiv t)) :=
    he ▸ ((congrArg G.toSquareMap.sA (f.sB t)).trans (f.sA _)).symm
  have h₂ : G.toSquareMap.sA (G.toSquareMap.fB (f.toEquiv e)) =
      G.toSquareMap.sB (G.toSquareMap.fB (f.toEquiv e)) := by
    have h3 := f.fB e
    change G.toSquareMap.fB (f.toEquiv e) = _ at h3
    rw [h3]
    exact (f.sA _).trans ((congrArg f.toEquiv htip).trans (f.sB _).symm)
  exact ⟨φ, hφ, hb, hpoly, G, f.toEquiv t, f.toEquiv e, hhalf,
    hb.isTipSite hpoly G hhalf hside h₁ (mt (f.marked t).1 hmt)
      ((congrArg G.toSquareMap.marked (f.fB t)).mpr ((f.marked _).2 hm)) h₂
      (fun h => hme ((f.marked _).1 ((congrArg G.toSquareMap.marked (f.fB e)).mp h))) hij hi' hj',
    hi', hj', hK _ ((hgg t).symm ▸ ht)⟩

/-- **Fingers lead from tracked faces to a site** between their two circles. -/
theorem IsTrackedStage.exists_site {K : Set (Capped C H)} (hK : IsClosed K) {i j : Fin H.genus}
    (hij : i ≠ j) (hρ : ρ < 1) {L : LineMap} {T : Tracking L.toMap}
    (hL : IsTrackedStage γ (stageBase C H ρ w) b₀
      (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L T.inside T.onI T.onJ) :
    ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      IsBased γ w b₀ (fun l => φ ∘ b₀ l) ρ ∧ IsPolygonal γ w (fun l => φ ∘ b₀ l) ρ ∧
      ∃ (G : (stageSystem γ (fun l => φ ∘ b₀ l) (stageBase C H ρ w)).CurveFrame
          (cappedFrame C H).orientation) (t e : _),
        (∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2) ∧
        IsTipSite (stageCurves G) t e ∧ (stageCurves G).beta t = .inr i ∧
        (stageCurves G).beta e = .inr j ∧
        (stageSystem γ (fun l => φ ∘ b₀ l) (stageBase C H ρ w)).regionSet
          (dartRegion G.isTransverse t) ⊆ φ '' K := by
  have hfree : ∀ {L : LineMap} {T : Tracking L.toMap}, IsTrackedStage γ (stageBase C H ρ w) b₀
      (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L T.inside T.onI T.onJ →
        ∀ x, T.onI x ∨ T.onJ x → ¬ L.fixedB x := by
    rintro L T ⟨φ, -, hb, G, g, -, hI, hJ⟩ x hx hfix
    have key : ∀ l, ((g.symm.toEquiv x).1 : Capped C H) ∉ range (φ ∘ b₀ l) := by
      rintro l ⟨s, hs⟩
      exact Set.disjoint_left.1 hb.1.isFreeSystem.isCapSystem.disjoint_outer
        ((g.symm.fixedB x).2 hfix) (hs ▸ hb.1.isFreeSystem.mem_outer l s)
    have hg := (g.toEquiv.apply_symm_apply x).symm
    exact hx.elim (fun h => key i (hI _ (hg ▸ h))) fun h => key j (hJ _ (hg ▸ h))
  have hmod : IsModelled γ w b₀ ρ L := by
    obtain ⟨φ, -, hb, G, g, -⟩ := hL
    exact ⟨_, hb.1, hb.2, G, ⟨g⟩⟩
  obtain ⟨L', T', t, e, -, hL', hs, hn, he, ht, hI, hJ, hm, htip, hme⟩ :=
    BorderedSlides.exists_site (isFingerClass_isModelled (γ := γ) (w := w) (b₀ := b₀) (ρ := ρ))
      (Q := fun L T => IsTrackedStage γ (stageBase C H ρ w) b₀
        (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L T.inside T.onI T.onJ)
      (fun _ hT _ _ h hs free => hT.poke_tracking (isStageClass_based hρ) hK h hs free)
      (fun _ hT => hfree hT) hmod hL
  exact hL'.exists_isTipSite hij hs hn he ht hI hJ (T'.not_marked t ht) hm htip hme

end FurtherProofs.BorderedSlides

end
