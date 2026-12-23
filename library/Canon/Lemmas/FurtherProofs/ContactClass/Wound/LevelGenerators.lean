/-
The generators of the wound family in the class of the least generator.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.ClassLabels
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# The class of the least generator

The least generator of the cores has the smallest label.  So the generators of the wound family that
are joined to the one over it on the falling longitude after no full turn are those over the other
generators of the cores, on the falling and on the returning longitude, after as many full turns as
their labels are greater.

## Main definitions

* `FurtherProofs.ContactClass.levelTurns`: the full turns.

## Main results

* `FurtherProofs.ContactClass.IsFrameAngle.levelTurns_lt`, `levelTurns_eq_zero_iff`: their number.
* `FurtherProofs.ContactClass.IsFrameAngle.exists_levelTurns_of_whitneyClass`: the class.
-/

open Set Function HeegaardFloer Manifold3
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The label of the generator `σ` of the cores less that of `c`. -/
def levelTurns {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
    (Hb : Fin d → ℝ → ℝ) (c σ : Fin d → Circle) : ℕ :=
  (baseTurns F.s₀ F.μ Hb σ - baseTurns F.s₀ F.μ Hb c).toNat

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {Hb : Fin d → ℝ → ℝ}
  {M : Fin d → ℝ × ℝ → ℝ} {n : ℕ} {c σ : Fin d → Circle}

/-- Both generators over `σ` after `k` full turns have its label less `k`. -/
theorem pointSum_turns {Hw : Fin d → ℝ → ℝ} (hM : F.IsBandLifts Hb M)
    (hHw : F.IsWoundLifts n M Hw) (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k < n) {τ : Fin d → Circle} (hτ : τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k) :
    pointSum (F.wound (bumpShift n)) Hw
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j)) =
        (baseTurns F.s₀ F.μ Hb σ - k : ℤ) * (2 * π) := by
  obtain ⟨p, hp⟩ := hσ
  rcases hτ with rfl | rfl
  · obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
    exact hHw.pointSum_eq hM ⟨p, hp⟩ (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) h2
  · obtain ⟨h1, h2⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
    exact hHw.pointSum_eq hM ⟨p, hp⟩ (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) h2

omit [RiemannSurface S] in
/-- Both generators over `σ` are generators. -/
theorem mk_turns_mem (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ} (hk : k < n)
    {τ : Fin d → Circle} (hτ : τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k) :
    (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j)) ∈
      torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)) :=
  ⟨mk_mem_torus_iff.2 (F.isCrossingTuple_wound_iff.2 (Or.inl ⟨σ, k, hσ, hk, hτ⟩)),
    mk_mem_torus _ _⟩

variable (h : IsFrameAngle F i₀ A) (hM : F.IsBandLifts Hb M) (hc : IsLeastTuple F A c)
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
include h hM hc hσ

/-- **The least label.**  The others are greater by fewer turns than there are cores. -/
theorem IsFrameAngle.levelTurns_lt : levelTurns F Hb c σ < d ∧
    levelTurns F Hb c σ = baseTurns F.s₀ F.μ Hb σ - baseTurns F.s₀ F.μ Hb c := by
  obtain ⟨Hw, hHw⟩ := exists_woundLifts hM 0
  obtain ⟨m, h1, -⟩ := h.exists_forall_label_eq hM hHw
  have h2 := Finset.card_le_card (s := Finset.univ.filter fun j => j ≠ F.μ ∧
    (A (F.core j (σ j)) : ℂ).im < 0) (t := Finset.univ.filter fun j => j ≠ F.μ ∧
      (A (F.core j (c j)) : ℂ).im < 0) fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, hc.im_neg j hj.1⟩
  have h3 : (Finset.univ.filter fun j => j ≠ F.μ ∧ (A (F.core j (c j)) : ℂ).im < 0).card < d := by
    have := Finset.card_lt_univ_of_notMem (x := F.μ) (s := Finset.univ.filter fun j => j ≠ F.μ ∧
      (A (F.core j (c j)) : ℂ).im < 0) (by simp)
    rwa [Fintype.card_fin] at this
  rw [levelTurns, h1 σ hσ, h1 c hc.isCrossingTuple]
  omega

/-- Only the least generator itself has its label. -/
theorem IsFrameAngle.levelTurns_eq_zero_iff : levelTurns F Hb c σ = 0 ↔ σ = c := by
  obtain ⟨Hw, hHw⟩ := exists_woundLifts hM 0
  refine ⟨fun h0 => (h.eq_of_label_eq hM hHw hc).1 σ hσ ?_, fun h0 => by
    rw [h0, levelTurns, sub_self, Int.toNat_zero]⟩
  have := (h.levelTurns_lt hM hc hσ).2
  omega

/-- **The class of the least generator.** -/
theorem IsFrameAngle.exists_levelTurns_of_whitneyClass (hn : d ≤ n) {τ : Fin d → Circle}
    (hτ : τ = F.fallTuple n σ (levelTurns F Hb c σ) ∨ τ = F.returnTuple n σ (levelTurns F Hb c σ))
    {y : SymmetricProductSpace S d}
    (hy : y ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)))
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j)) y) :
    ∃ σ', IsCrossingTuple (range ∘ F.lower) F.core σ' ∧ ∃ τ', (τ' = F.fallTuple n σ'
      (levelTurns F Hb c σ') ∨ τ' = F.returnTuple n σ' (levelTurns F Hb c σ')) ∧
        (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ' j)) = y := by
  obtain ⟨Hw, hHw⟩ := exists_woundLifts hM n
  obtain ⟨h1, h2⟩ := h.levelTurns_lt hM hc hσ
  have hx := mk_turns_mem hσ (h1.trans_le hn) hτ
  have hl := pointSum_turns hM hHw hσ (h1.trans_le hn) hτ
  rw [h2, sub_sub_cancel] at hl
  obtain ⟨τ', hτ', h3 | ⟨σ', k, hσ', -, hk, h3⟩⟩ := exists_turns_of_whitneyClass hM hHw hx hy φ hl
  · refine absurd ?_ ((h.eq_of_label_eq hM hHw hc).2 τ' h3)
    rw [hτ', pointSum_eq_of_whitneyClass hHw hx hy φ, hl]
  · rw [← (h.levelTurns_lt hM hc hσ').2, Nat.cast_inj] at hk
    exact ⟨σ', hσ', τ', hk ▸ h3, hτ'⟩

end FurtherProofs.ContactClass

end
