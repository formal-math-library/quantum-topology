/-
Disc levels give stacks of layers over every bounded range of heights.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.LevelStack

/-!
# Stacks over a range of heights

A whole level stays within bounded distance of the height of its ring, so finitely many consecutive
levels make a stack whose outer discs lie below and above any given range of heights.

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsDiscLevels.exists_isLayerStack`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

namespace LiftedExterior

namespace IsDiscLevels

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {X : LiftedExterior N n} {φ ψ : N → ℂ} {k : ℕ} {w : ℝ} {G : ℂ × ℝ → ℝ}
  {A : ℤ → Set (ℂ × ℝ)} (hA : X.IsDiscLevels k G A)
include hA

/-- **Stacks over every range of heights**: discs of all levels and a square for each core between
consecutive ones give for every `R` a stack whose outer discs are below `-R` and above `R`. -/
theorem exists_isLayerStack (hG : X.IsLevelMap φ ψ k w G) (hk : 0 < k) {c : ℝ}
    {D : ℤ → ℂ → ℂ × ℝ} (hD : ∀ m : ℤ, IsLevelDisc (((m : ℝ) - c) / (2 * k)) (D m))
    (he : ∀ m, D m '' ball 0 1 = A m ∩ {p | ‖p.1‖ < 1})
    (hsq : ∀ i m, ∃ E, IsLayerSquare (fun i u => X.tube i (u, 0)) (D m) (D (m + 1)) i E) (R : ℝ) :
    ∃ τ D' M, 0 < M ∧ IsLayerStack (fun i u => X.tube i (u, 0)) τ D' M ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (D' 0 z).2 < -R ∧ R < (D' M z).2 := by
  obtain ⟨B, hB⟩ := hG.exists_bound_wall 1
  have hk' : (0 : ℝ) < 2 * k := by positivity
  set b := |B| + |c| + 2 * k * |R| + 1
  have hheight : ∀ m : ℤ, ∀ z ∈ closedBall (0 : ℂ) 1,
      |2 * k * (D m z).2 - m| ≤ |B| + |c| := fun m z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
    · obtain ⟨r, hr, hwall⟩ := (hD m).wall
      rw [hwall z (h.symm ▸ hr.le)]
      dsimp only
      rw [mul_div_cancel₀ _ hk'.ne', sub_sub_cancel_left, abs_neg]
      linarith [abs_nonneg B]
    · have hmem := (he m).subset (mem_image_of_mem (D m) (mem_ball_zero_iff.2 h))
      have h1 := hB (D m z).1 (D m z).2 (hA.subset m hmem.1).1
      rw [Prod.mk.eta, (hA.subset m hmem.1).2, abs_sub_comm] at h1
      linarith [le_abs_self B, abs_nonneg c]
  have hτ : StrictMono fun m : ℤ => ((m : ℝ) - c) / (2 * k) := fun m m' h =>
    div_lt_div_of_pos_right (sub_lt_sub_right (Int.cast_lt.2 h) c) hk'
  obtain ⟨M, hM⟩ := exists_nat_gt b
  have hb0 : 0 < b := by positivity
  have hM0 : (0 : ℝ) < M := hb0.trans hM
  refine ⟨_, _, 2 * M, by have := Nat.cast_pos.1 hM0; omega,
    hA.isLayerStack hG hk (-(M : ℤ)) hτ hD he hsq (2 * M), fun z hz => ?_⟩
  have h0 := abs_le.1 (hheight (-(M : ℤ) + ((0 : ℕ) : ℤ)) z hz)
  have h1 := abs_le.1 (hheight (-(M : ℤ) + ((2 * M : ℕ) : ℤ)) z hz)
  push_cast at h0 h1 ⊢
  constructor <;> nlinarith [le_abs_self R, neg_abs_le R]

end IsDiscLevels

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
