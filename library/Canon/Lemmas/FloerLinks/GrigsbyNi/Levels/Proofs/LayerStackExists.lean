/-
A straight pair with small Euler bounds gives stacks of layers.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.LevelStackRange
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.CrossingArcsJoined
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.CrossingArcs
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.LevelDiscExists

/-!
# Stacks of layers from a straight pair

A straight pair whose Euler bounds add up to at most `2 k (n - 1)` gives over every range of
heights a stack of discs crossed once by every lifted strand, with a square for every strand in
every layer.

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_isLayerStack`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {X : LiftedExterior N n} [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {φ ψ : N → ℂ} {k a b : ℕ} {ε : ℤ}

/-- **Stacks of layers from a straight pair**: for every `R` there is a stack crossed by the
lifted strands whose outer discs are below `-R` and above `R`. -/
theorem IsStraightPair.exists_isLayerStack (hN : IsOrientableManifold 3 N)
    (h : X.IsStraightPair φ ψ k ε) (ha : EulerBound (sheet X.side φ) a)
    (hb : EulerBound (sheet X.side ψ) b) (hab : (a : ℤ) + b ≤ 2 * k * ((n : ℤ) - 1)) (R : ℝ) :
    ∃ τ D M, 0 < M ∧ IsLayerStack (fun i u => X.tube i (u, 0)) τ D M ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (D 0 z).2 < -R ∧ R < (D M z).2 := by
  obtain ⟨φ', ψ', hs, w₀, hw₀, hlev⟩ :=
    h.exists_isDiscLevels hN (fun _ _ _ h' => h'.isJoined) ha hb hab
  obtain ⟨w₁, hw₁, hsquare⟩ := hs.exists_isCrossingSquare
  obtain ⟨w, hw, hw'⟩ := exists_between (lt_min hw₀ hw₁)
  obtain ⟨hwin, hA⟩ := hlev w ⟨hw, hw'.trans_le (min_le_left _ _)⟩
  obtain ⟨G, hG⟩ := hs.exists_isLevelMap hwin
  obtain ⟨c, D, hD⟩ := (hA G hG).exists_isLevelDisc hs.pos
  exact (hA G hG).exists_isLayerStack hG hs.pos (fun m => (hD m).1) (fun m => (hD m).2)
    (fun i m => by
      obtain ⟨E, hE⟩ := hsquare w G hwin (hw'.trans_le (min_le_right _ _)) hG i m
      exact ⟨E, (hA G hG).isLayerSquare (hD m).1 (hD m).2 (hD (m + 1)).1 (hD (m + 1)).2
        hE.contDiff (fun s hs => (hE.rung s (Ioc_subset_Icc_self hs)).deriv_ne_zero)
        (fun s hs => (hE.rung s (Ioc_subset_Icc_self hs)).injOn)
        (fun s hs => (hE.rung s hs).start) (fun s hs => (hE.rung s hs).finish)
        (fun s hs => (hE.rung s hs).between) hE.norm_lt
        (fun s hs => hE.avoid s ⟨hs.1.le, hs.2⟩) hE.line hE.side⟩) R

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
