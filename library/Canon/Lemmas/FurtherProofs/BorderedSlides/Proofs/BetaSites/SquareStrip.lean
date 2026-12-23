/-
Squares between two free circles of a full stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.FirstSquare
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.ThreeCrossings

/-!
# The strip of a square of a full stage

A square of a full stage whose edges are on two free circles is a strip between these circles.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_isStrip`: the strip.
-/

open scoped Manifold ContDiff
open Set Function BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ : Fin H.genus → Circle → Capped C H}

/-- **A square between two free circles** of a full stage is a strip. -/
theorem IsFull.exists_isStrip {φ : Capped C H → Capped C H}
    (hφ : Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ) (h : IsFull γ w b₀ fun l => φ ∘ b₀ l)
    {i j : Fin H.genus} (hij : i ≠ j)
    (G : (stageSystem γ (fun l => φ ∘ b₀ l) w).CurveFrame (cappedFrame C H).orientation)
    {u : (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart} (hi : (u.1 : Capped C H) ∈ range (φ ∘ b₀ i))
    (hj : ((G.toSquareMap.sA u).1 : Capped C H) ∈ range (φ ∘ b₀ j))
    (hu : G.toSquareMap.sB (G.toSquareMap.sA u) = G.toSquareMap.sA (G.toSquareMap.sB u))
    {K : Set (Capped C H)} (hR : (stageSystem γ (fun l => φ ∘ b₀ l) w).regionSet
      (dartRegion G.isTransverse u) ⊆ φ '' K) :
    ∃ pI pJ : (lineMap G).toMap.Dart → Prop,
      IsTrackedStage γ w b₀ (fun b => IsFull γ w b₀ b) K i j (lineMap G)
        ((lineMap G).toMap.SameFace u) pI pJ ∧
      IsStrip (lineMap G).toMap ((lineMap G).toMap.SameFace u) pI pJ u
        ((lineMap G).toMap.sB u) := by
  have hside : ∀ {d d' : (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart} {l : Fin H.genus},
      G.sideOf false d = G.sideOf false d' → (d'.1 : Capped C H) ∈ range (φ ∘ b₀ l) →
        (d.1 : Capped C H) ∈ range (φ ∘ b₀ l) := fun {d d' l} e hd =>
    (stageCurves_beta_eq_iff G (j := .inr l)).1 ((congrArg (fun x => upperIndex C H x.1) e).trans
      ((stageCurves_beta_eq_iff G (j := .inr l)).2 hd))
  have hne : ∀ {d : (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart},
      (d.1 : Capped C H) ∈ range (φ ∘ b₀ i) → (d.1 : Capped C H) ∉ range (φ ∘ b₀ j) :=
    fun hd => Set.disjoint_left.1 (h.isFreeSystem.disjoint hij) hd
  have hsB : ∀ s (d : (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart),
      G.sideOf false (G.toSquareMap.sB d) = s ↔ G.sideOf false d = s := fun s d =>
    iff_of_eq (congrArg (· = s) (CurveFrame.sideOf_edgeStep false d))
  have hfA : ∀ s (d : (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart),
      G.sideOf false (G.toSquareMap.fA d) = s ↔ G.sideOf false d = s := fun s d =>
    iff_of_eq (congrArg (· = s) (CurveFrame.sideOf_flipDart false d))
  have hfB : ∀ {s} {d : (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart},
      G.sideOf false d = s → G.sideOf false (G.toSquareMap.fB d) ≠ s := by
    rintro _ d rfl e
    obtain ⟨l, t, σ, v, hd⟩ := G.exists_dartAt false d
    exact Bool.not_ne_self v (congrArg Prod.snd
      (hd.flip_side.sideOf_eq.symm.trans (e.trans hd.sideOf_eq)))
  exact ⟨fun d => G.sideOf false d = G.sideOf false u,
    fun d => G.sideOf false d = G.sideOf false (G.toSquareMap.sA u),
    ⟨φ, hφ, h, G, .refl _, fun d hd =>
      (congrArg _ (Sutured.Nice.dartRegion_eq_of_sameFace G hd)).subset.trans hR,
      fun d hd => hside hd hi, fun d hd => hside hd hj⟩,
    isStrip_of_square (hsB _) (hfA _) (hsB _) (hfA _)
      (fun d hd => ⟨hfB hd, fun e => hne (hside hd hi) (hside (d := G.toSquareMap.fB d) e hj)⟩)
      (fun d hd => ⟨fun e => hne (d := d) (hside (d := G.toSquareMap.fB d) e hi) (hside hd hj),
        hfB hd⟩)
      (fun d hd hd' => hne (hside hd hi) (hside hd' hj)) hu
      (fun ⟨l, hl⟩ => (h.isCapBase.mem l).1
        (.inl (regionSet_subset_outer_of_free (i := i) h.isFreeSystem G hi hl))) rfl rfl⟩

end FurtherProofs.BorderedSlides

end
