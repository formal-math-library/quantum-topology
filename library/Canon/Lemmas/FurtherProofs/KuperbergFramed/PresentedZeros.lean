/-
The zeros of the combing and the discs of a presented framed diagram.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CircleExtension
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StrictCode

/-!
# Zeros and discs of a presented diagram

A framed diagram presents its framing in a chart. Then the zeros of the combing are base points of
the circles or lie in the unit ball of the chart. A map from a handlebody to the circle has an angle
along the circles which bound discs there.

## Main results

* `mem_of_isCombingZero`: the zeros of the combing.
* `exists_angle_of_isFan`: the angle along a circle.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (IsFan IsPresentedIn modelCombing)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A map from a handlebody to the circle has an angle along the circles which bound discs.** -/
theorem exists_angle_of_isFan [NormalSpace M] {ε : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → M}
    (hΘ : IsFan F H₁ H₂ α ε e Θ) {f : M → Circle} (hf : ContinuousOn f H₁) (i : Fin g) :
    ∃ R : ℝ → ℝ, Continuous R ∧ R (2 * π) = R 0 ∧
      ∀ s, Circle.exp (2 * π * R s) = f (α i (Circle.exp s)) := by
  obtain ⟨-, -, -, -, ⟨d, hd, -⟩, -⟩ := hΘ
  obtain ⟨hemb, hsub, -, hγ, -⟩ := hd i
  obtain ⟨a, ha⟩ := exists_angle_of_isClosedEmbedding
    (hemb.continuous.isClosedEmbedding hemb.injective) (hf.mono hsub)
  let z : ℝ → Metric.closedBall (0 : ℂ) 1 := fun s => ⟨Circle.exp s, by simp⟩
  have hz : ∀ s, d i (z s) = α i (Circle.exp s) := fun s => hγ _ _ rfl
  refine ⟨fun s => a (d i (z s)), a.continuous.comp (hemb.continuous.comp
    ((continuous_subtype_val.comp Circle.exp.continuous).subtype_mk _)), ?_, fun s => ?_⟩
  · beta_reduce
    rw [hz, hz, Circle.exp_two_pi, Circle.exp_zero]
  · rw [ha, hz]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}

/-- The chart of a presented diagram straightens the surface. -/
theorem isSurfaceChart_of_isPresentedIn (h₁ : H₁ = {p | h p ≤ 0}) (h₂ : H₂ = {p | 0 ≤ h p})
    (hP : IsPresentedIn o F H₁ H₂ α β χ) : IsSurfaceChart o h χ := by
  refine ⟨hP.1, hP.2.1, hP.2.2.1, fun v => ?_⟩
  have h1 : h (χ v) ≤ 0 ↔ v 2 ≤ 0 := by simpa [h₁] using (hP.2.2.2.1 v).1
  have h2 : 0 ≤ h (χ v) ↔ 0 ≤ v 2 := by simpa [h₂] using (hP.2.2.2.1 v).2
  rcases lt_trichotomy (v 2) 0 with h3 | h3 | h3
  · rw [sign_neg h3, sign_neg (not_le.1 (h2.not.2 h3.not_ge))]
  · rw [h3, le_antisymm (h1.2 h3.le) (h2.2 h3.ge)]
  · rw [sign_pos h3, sign_pos (not_le.1 (h1.not.2 h3.not_ge))]

/-- **The zeros of the combing of a presented diagram** are base points or lie in the unit ball of
the chart. -/
theorem mem_of_isCombingZero (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (hZ : HasZeroPair o F h α β) (hP : IsPresentedIn o F H₁ H₂ α β χ) {p : M} (hp : h p = 0)
    (hpz : IsCombingZero F h p) :
    (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ '' Metric.closedBall 0 1 := by
  obtain ⟨χ', hχ', -, hzeros⟩ := hZ
  obtain ⟨hχ, -, hpres, hsgn, hoff, hmodel, ⟨Θ, hΘ⟩, Θ', hΘ'⟩ := hP
  have hl : ∀ i, frameGradient F h (α i 1) 0 ≤ 0 := fun i => by
    obtain ⟨ψ₀, -, ⟨-, -, -, -, -, -, -, -, -, -, -, hi⟩, -⟩ := hC.lower i
    linarith
  have hu : ∀ j, 0 ≤ frameGradient F h (β j 1) 0 := fun j => by
    obtain ⟨ψ₀, -, ⟨-, -, -, -, -, -, -, -, -, -, -, hi⟩, -⟩ := hC.upper j
    linarith
  have hsgn' : ∀ v, (h (χ v) ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ h (χ v) ↔ 0 ≤ v 2) := fun v =>
    ⟨by simpa [hC.eq_lower] using (hsgn v).1, by simpa [hC.eq_upper] using (hsgn v).2⟩
  have h0 : frameGradient F h p 0 ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    fin_cases i
    exacts [hi h0, hi hpz.1, hi hpz.2]
  have hside : ∀ {σ : ℝ} {γ : Fin g → Circle → M}, σ = 1 ∨ σ = -1 → p ∈ sideZeros γ χ σ →
      (∃ j, p = γ j 1) ∨ p ∈ χ '' Metric.closedBall 0 1 := fun hσ hp => by
    rcases hp with ⟨j, rfl⟩ | ⟨v, hv, rfl⟩
    · exact .inl ⟨j, rfl⟩
    · exact .inr ⟨v, mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall hσ hv), rfl⟩
  rcases h0.lt_or_gt with h1 | h1
  · have e1 : {p | 0 ≤ (-1 : ℝ) * h p} = H₁ := by simp [hC.eq_lower]
    have e2 : {p | (-1 : ℝ) * h p ≤ 0} = H₂ := by simp [hC.eq_upper]
    rw [← e1, ← e2, ← neg_div] at hΘ'
    obtain ⟨δ, -, hpin⟩ := exists_isSidePinned (γ' := β) hC.isFraming (.inr rfl) hC.contMDiff
      hC.regular (fun j => by
        obtain ⟨ψ₀, -, hr, hθ, -⟩ := hC.lower j
        exact ⟨_, _, _, ψ₀, hr, hθ⟩) (fun i => by linarith [hu i])
      ⟨χ', hχ'.2.2.2, fun p hp hz => or_left_comm.1 (hzeros p hp hz)⟩ hχ hpres hsgn'
      (fun v hv i z => (hoff v hv i z).symm) hmodel hΘ'
    exact (hside (.inr rfl) (hpin.mem p hp hpz (by linarith))).imp_right .inr
  · have e1 : {p | 0 ≤ (1 : ℝ) * h p} = H₂ := by simp [hC.eq_upper]
    have e2 : {p | (1 : ℝ) * h p ≤ 0} = H₁ := by simp [hC.eq_lower]
    rw [← e1, ← e2] at hΘ
    obtain ⟨δ, -, hpin⟩ := exists_isSidePinned (γ' := α) hC.isFraming (.inl rfl) hC.contMDiff
      hC.regular (fun j => by
        obtain ⟨ψ₀, -, hr, hθ, -⟩ := hC.upper j
        exact ⟨_, _, _, ψ₀, hr, hθ⟩) (fun i => by linarith [hl i]) ⟨χ', hχ'.2.2.2, hzeros⟩ hχ hpres
      hsgn' hoff hmodel hΘ
    exact .inr (hside (.inl rfl) (hpin.mem p hp hpz (by linarith)))

end FurtherProofs.KuperbergFramed
