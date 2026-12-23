/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Lamination.Flip
import Canon.Lemmas.FockGoncharov.Lamination.TropicalPoint
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Atlas

/-!
# The integral tropical points of the `A`-space are laminations in every chart

An integral tropical point of the `A`-space is a lamination by weighted curves, and its coordinate
at an edge is half the total weight of the curves that cross the edge
(`FockGoncharov.ATropicalPoint.existsUnique_equiv_aLamination`). The charts of the `A`-space belong
to the trivalent graphs that are reached from a given one by flips. Flips of the graph are dual to
diagonal exchanges of an ideal triangulation. Here it is shown that the coordinates of the tropical
point in each of these charts are the coordinates of the same lamination for the dual triangulation.
This is the comparison of the two transformation rules in the proof of Theorem 12.1 of Fock and
Goncharov.

## Main statements

* `FockGoncharov.ALamination.coord_eq_tropAFlip`: the coordinates of a lamination change under a
  diagonal exchange by `FockGoncharov.tropAFlip`.
* `FockGoncharov.ATropicalPoint.existsUnique_equiv_aLamination_chart`: the coordinates of a tropical
  point in all charts are those of one lamination.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherNotions.CrossRatioFlip

open FockGoncharov Surface

variable {S F E : Type*} [TopologicalSpace S] {T T' : IdealTriangulation S F E}
  {Γ : TrivalentRibbonGraph E} {δ : E × Bool ≃ F × Fin 3}

/-- The two sides of an edge are the two ends of the dual edge. -/
theorem IsDual.apply_eq_or (h : IsDual Γ T δ) {p q : F × Fin 3} (hpq : T.IsMate p q) :
    δ (T.side p.1 p.2, false) = p ∧ δ (T.side p.1 p.2, true) = q ∨
      δ (T.side p.1 p.2, false) = q ∧ δ (T.side p.1 p.2, true) = p := by
  obtain ⟨⟨e, b⟩, rfl⟩ := δ.surjective p
  rw [h.1, ← (h.isMate (e, b)).unique hpq]
  cases b
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

/-- The loops of the dual graph are the edges with one face on both sides. -/
theorem IsDual.isLoop_side_iff (h : IsDual Γ T δ) {p q : F × Fin 3} (hpq : T.IsMate p q) :
    Γ.IsLoop (T.side p.1 p.2) ↔ p.1 = q.1 := by
  rw [h.isLoop_iff]
  rcases h.apply_eq_or hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact eq_comm

variable [DecidableEq E] [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **Every diagonal exchange is dual to a flip of the dual graph.** -/
theorem IsDual.exists_isDual_flip (h : IsDual Γ T δ)
    (hx : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) : ∃ δ', IsDual (Γ.flip (T.side f₁ k₁)) T' δ' := by
  have hpq : T.IsMate (f₁, k₁) (f₂, k₂) := ⟨hx.1, hx.2.1⟩
  by_cases hk : Γ.IsLoop (T.side f₁ k₁)
  · have hside : T'.side = T.side := by
      rw [hx.2.2.1]
      exact funext₂ fun _ _ => if_pos ((h.isLoop_side_iff hpq).1 hk)
    rw [TrivalentRibbonGraph.flip, if_pos hk]
    exact ⟨δ, fun d => hside ▸ h.1 d, h.2⟩
  · have h3 := h.flip hk
    have hside : T'.side = (T.diagonalExchange (mt (h.isLoop_iff _).2 hk) (h.side_eq _)).side := by
      rw [hx.2.2.1]
      show _ = flipSide T.side _ _ _ _
      rcases h.apply_eq_or hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> rw [h1, h2]
      exact (flipSide_swap _ _ _ (mt (h.isLoop_side_iff hpq).2 hk)).symm
    exact ⟨_, fun d => hside ▸ h3.1 d, h3.2⟩

end FurtherNotions.CrossRatioFlip

namespace FockGoncharov

open FurtherNotions.CrossRatioFlip WeightedCurves

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam lam' : Surface.IdealTriangulation S F E}
  [BoundarylessManifold (𝓡∂ 2) S] [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}
  [DecidableEq F] [DecidableEq E] {Γ : TrivalentRibbonGraph E} {δ : E × Bool ≃ F × Fin 3}

namespace ALamination

/-- **A diagonal exchange changes the coordinates of a lamination by `tropAFlip`.** -/
theorem coord_eq_tropAFlip (hΓ : IsDual Γ lam δ) (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hx : lam.IsDiagonalExchange lam' f₁ k₁ f₂ k₂) {L L' : WeightedCurves S} (hL : L.IsTaut lam)
    (hL' : L'.IsTaut lam') (he : mk L = mk L') {a : E → ℤ} (ha : ∀ e, L.coord lam e = a e) (e : E) :
    L'.coord lam' e = tropAFlip Γ (lam.side f₁ k₁) a e := by
  have hpq : lam.IsMate (f₁, k₁) (f₂, k₂) := ⟨hx.1, hx.2.1⟩
  by_cases hf : f₁ = f₂
  · rw [tropAFlip, if_pos ((hΓ.isLoop_side_iff hpq).2 hf), ← ha]
    refine coord_eq_of_edgeSet_eq h h' (C := univ) (fun _ _ _ h => absurd trivial h)
      (fun _ _ _ h => absurd trivial h) (fun e _ => ?_) hL hL' he trivial
    by_cases h1 : e = lam.side f₁ k₁
    · exact h1 ▸ hx.2.2.2.2.1 hf
    · exact hx.2.2.2.1 e h1
  · rw [tropAFlip, if_neg (mt (hΓ.isLoop_side_iff hpq).1 hf)]
    by_cases h1 : e = lam.side f₁ k₁
    · subst h1
      have h2 (d : E × Bool) : (Γ.rot d).1 = lam.side (δ d).1 ((δ d).2 + 1) := by
        rw [← hΓ.1, hΓ.2]
      rw [Function.update_self, coord_diagonalExchange h h' hx hf hL hL' he]
      simp only [h2, hΓ.2, Surface.fin_three_add_one_add_one]
      push_cast
      simp only [← ha]
      rcases hΓ.apply_eq_or hpq with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> dsimp only at h4 h5 <;> rw [h4, h5]
      rw [add_comm (L.coord lam (lam.side f₂ _)), add_comm (L.coord lam (lam.side f₂ _))]
    · rw [Function.update_of_ne h1, ← ha]
      exact coord_eq_of_edgeSet_eq h h' (hx.eq_of_side_notMem hf).1 (hx.eq_of_side_notMem hf).2
        hx.2.2.2.1 hL hL' he h1

/-- **The coordinates of a lamination after a sequence of flips.** -/
theorem coord_eq_tropAChart (hΓ : IsDual Γ lam δ) (h : lam.IsSmooth (𝓡∂ 2) o) {w : List E}
    (hw : lam'.IsSmoothlyFlipped o w lam) {L L' : WeightedCurves S} (hL : L.IsTaut lam)
    (hL' : L'.IsTaut lam') (he : mk L = mk L') {a : E → ℤ} (ha : ∀ e, L.coord lam e = a e) (e : E) :
    L'.coord lam' e = tropAChart Γ a w e := by
  induction w generalizing lam Γ δ L a with
  | nil =>
    obtain rfl : lam' = lam := hw
    rw [tropAChart, ← ha]
    exact congrFun (coord_eq_of_mk_eq h hL' hL he.symm) e
  | cons k w ih =>
    obtain ⟨lam₁, f₁, f₂, k₁, k₂, h₁, rfl, hx, hw⟩ := hw
    obtain ⟨L₁, hL₁, he₁⟩ := exists_isTaut h₁ L
    obtain ⟨δ₁, hδ₁⟩ := hΓ.exists_isDual_flip hx
    exact ih hδ₁ h₁ hw hL₁ (he₁.symm.trans he) (coord_eq_tropAFlip hΓ h h₁ hx hL hL₁ he₁ ha)

end ALamination

/-- **The integral tropical points of the `A`-space are the laminations by weighted curves, in every
chart.** -/
theorem ATropicalPoint.existsUnique_equiv_aLamination_chart [Fintype E] (hΓ : IsDual Γ lam δ)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! Φ : ATropicalPoint Γ ≃ {ℓ : ALamination S // ℓ.IsIntegral lam},
      ∀ (l : ATropicalPoint Γ) (w : List E) (lam' : Surface.IdealTriangulation S F E),
        lam'.IsSmoothlyFlipped o w lam → ∀ L : WeightedCurves S, L.IsTaut lam' →
          .mk L = (Φ l).1 → ∀ e, L.coord lam' e = l.chart (∅, w) e := by
  have hchart (l : ATropicalPoint Γ) (w : List E) : l.chart (∅, w) = tropAChart Γ l.coord w := by
    rw [l.chart_eq, show tropTwist Γ ∅ l.coord = l.coord from funext fun e => by simp [tropTwist]]
  obtain ⟨Φ, hΦ, huniq⟩ := existsUnique_equiv_aLamination h Γ
  refine ⟨Φ, fun l w lam' hw L hL he e => ?_, fun Ψ hΨ => huniq Ψ fun l L hL he e => ?_⟩
  · obtain ⟨L₀, hL₀, he₀⟩ := ALamination.exists_isTaut h L
    rw [hchart]
    exact ALamination.coord_eq_tropAChart hΓ h hw hL₀ hL he₀.symm
      (hΦ l L₀ hL₀ (he₀.symm.trans he)) e
  · rw [hΨ l [] lam rfl L hL he, hchart, tropAChart]

end FockGoncharov
