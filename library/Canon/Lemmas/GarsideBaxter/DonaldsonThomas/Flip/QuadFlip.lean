import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.MonomialRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadBasic
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadMinor

/-!
# A flip of the quadrilateral carries minors to minors

Where the run of a flip is regular, the monomial point of the minors of four frames before the
flip goes to that of the minors after it.

## Main statements

* `GarsideBaxter.DonaldsonThomas.quadFlip`: the point after the mutations of a flip.
-/

open Cluster Cluster.FlipSeed

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ}

/-- The matrix before a step is skew. -/
theorem quadStage_skew (hm : 2 ≤ m) (i : ℕ) (u v : QuadPoint m) :
    quadStage hm i u v = -quadStage hm i v u := by
  have h := form_seedAfter quadEta_skew (quadSteps hm i) (quadMatrix m) _ quadEta_single
  have h₁ := h u v
  rw [quadEta_skew, h v u] at h₁
  rw [quadStage]
  omega

variable {K : Type*} [Field K]

/-- The exchange relation of the square of a centre. -/
theorem exchangeSum_quadStage (hm : 2 ≤ m) {i : ℕ} (hi : i + 1 ≤ m - 1) {k : QuadPoint m}
    (hk : InStep (m : ℤ) ((i : ℤ) + 1) k.1) (G : Fin 4 → Matrix (Fin m) (Fin m) K) :
    exchangeSum (quadStage hm i) k (fun p => stageMinor G i p.1) = squareSum G i k.1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := inQuad_neighbours hk
  simp only [exchangeSum, quadStage_apply hm hi hk, neg_neg]
  obtain ⟨⟨σ, y⟩, hσ⟩ := k
  rw [squareSum]
  congr 1
  · rw [Fintype.prod_eq_mul ⟨_, h₁⟩ ⟨_, h₂⟩ (by simp; omega)]
    · simp (disch := omega) [squareArrows, ind, if_neg]
    · rintro ⟨⟨τ, x⟩, hx⟩ hne
      simp only [ne_eq, Subtype.ext_iff, Prod.ext_iff] at hne
      have : (-squareArrows (σ, y) (τ, x)).toNat = 0 := by
        simp only [squareArrows, ind]; split_ifs <;> omega
      rw [this, pow_zero]
  · rw [Fintype.prod_eq_mul ⟨_, h₃⟩ ⟨_, h₄⟩ (by simp [Subtype.ext_iff, Prod.ext_iff]; omega)]
    · simp (disch := omega) [squareArrows, ind, if_neg]
    · rintro ⟨⟨τ, x⟩, hx⟩ hne
      simp only [ne_eq, Subtype.ext_iff, Prod.ext_iff] at hne
      have : (squareArrows (σ, y) (τ, x)).toNat = 0 := by
        simp only [squareArrows, ind]; split_ifs <;> omega
      rw [this, pow_zero]

/-- **A flip carries minors to minors**: where its run is regular, no minor after it vanishes and
the point after it is that of these minors. -/
theorem quadFlip (hm : 2 ≤ m) (G : Fin 4 → Matrix (Fin m) (Fin m) K)
    (hG : ∀ p : QuadPoint m, stageMinor G 0 p.1 ≠ 0)
    (hreg : IsRegularRun (quadMatrix m) (quadMutations m)
      (monomialPoint (quadMatrix m) fun p => stageMinor G 0 p.1)) :
    (∀ p : QuadPoint m, stageMinor G (m - 1) p.1 ≠ 0) ∧
      xMutationRun (quadMatrix m) (quadMutations m)
          (monomialPoint (quadMatrix m) fun p => stageMinor G 0 p.1) =
        monomialPoint ((quadMutations m).foldl (matrixMutation id) (quadMatrix m))
          fun p => stageMinor G (m - 1) p.1 := by
  set y := monomialPoint (quadMatrix m) fun p => stageMinor G 0 p.1 with hy
  suffices h : ∀ i, i ≤ m - 1 → IsRegularRun (quadMatrix m) (quadSteps hm i) y →
      (∀ p : QuadPoint m, stageMinor G i p.1 ≠ 0) ∧
        xMutationRun (quadMatrix m) (quadSteps hm i) y =
          monomialPoint (quadStage hm i) fun p => stageMinor G i p.1 by
    rw [quadMutations_eq hm] at hreg ⊢
    exact h _ le_rfl hreg
  intro i
  induction i with
  | zero => exact fun _ _ => ⟨hG, by simp [quadSteps, quadStage, xMutationRun, hy]⟩
  | succ i ih =>
    intro hi hreg
    rw [quadSteps_succ, isRegularRun_append] at hreg
    obtain ⟨hne, hrun⟩ := ih (by omega) hreg.1
    have hstep : ∀ k ∈ quadStep hm i, InStep (m : ℤ) ((i : ℤ) + 1) k.1 :=
      fun k hk => (mem_quadStep hm hi).1 hk
    have hreg' := hreg.2
    rw [hrun] at hreg'
    obtain ⟨h₁, h₂⟩ := xMutationRun_monomialPoint (quadStep hm i) (quadStage hm i)
      (quadStage_skew hm i) (fun p => stageMinor G i p.1)
      (fun p => stageMinor G (i + 1) p.1) hne (nodup_quadStep hm hi)
      (fun k hk k' hk' => by
        rw [quadStage_apply hm hi (hstep k hk)]
        have := hstep k hk
        have := hstep k' hk'
        simp only [InStep, squareArrows, ind] at *
        split_ifs <;> omega)
      hreg'
      (fun p hp => stageMinor_succ G p.2 fun h => hp ((mem_quadStep hm hi).2 h))
      (fun k hk => by
        rw [exchangeSum_quadStage hm hi (hstep k hk)]
        exact stageMinor_exchange G (hstep k hk)
          (hne ⟨_, (inQuad_neighbours (hstep k hk)).2.2.1⟩))
    refine ⟨h₁, ?_⟩
    rw [quadSteps_succ, xMutationRun_append, hrun]
    simp only [quadStage, quadSteps_succ, List.foldl_append] at h₂ ⊢
    exact h₂

end GarsideBaxter.DonaldsonThomas
