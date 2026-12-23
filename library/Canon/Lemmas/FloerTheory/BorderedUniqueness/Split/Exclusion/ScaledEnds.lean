/-
A family over the triangle scaled by a function that is one near the vertices.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.TriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono

/-!
# Scaling that is one near the vertices

A family over the triangle scaled towards the complex structure by a smooth function of the point
with values in `[0, 1]` is again a family over the triangle with the same paths, of a larger corner
size, when the function is one near the three vertices.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isTriangleFamily_scaled`: the statement.
-/

open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Far out in the incoming end the point is near `-i`. -/
theorem norm_add_I_lt_of_mem_incomingEnd {T : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ∈ incomingEnd T) :
    ‖z + Complex.I‖ < 2 * Real.exp (-(Real.pi * T)) := by
  have h' : Real.exp (Real.pi * T) * ‖1 - Complex.I * z‖ < ‖1 + Complex.I * z‖ := h
  rw [show (1 : ℂ) - Complex.I * z = -Complex.I * (z + Complex.I) by
      linear_combination Complex.I_mul_I, norm_mul, norm_neg, Complex.norm_I, one_mul] at h'
  have h2 : ‖1 + Complex.I * z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, one_mul]
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h'.trans_le h2

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The scaled family is a family over the triangle**, of some larger corner size. -/
theorem exists_isTriangleFamily_scaled
    (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F) {c : ℂ → ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ c puncturedTriangle)
    (hc01 : ∀ z ∈ puncturedTriangle, c z ∈ Icc (0 : ℝ) 1)
    (hends : ∀ v ∈ ({-Complex.I, -1, Complex.I} : Set ℂ),
      ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] v, c z = 1) :
    ∃ T', IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T'
      (fun z => Scaling.scaledPath (fun _ _ => c z) (fun _ => F z) 0) := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  have hball : ∀ v ∈ ({-Complex.I, -1, Complex.I} : Set ℂ), ∃ ε > 0,
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - v‖ < ε → c z = 1 := fun v hv => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hends v hv)
    exact ⟨ε, hε, fun z hz hzv => hsub ⟨mem_ball_iff_norm.2 hzv, hz⟩⟩
  obtain ⟨ε₁, h₁, hb₁⟩ := hball (-Complex.I) (by simp)
  obtain ⟨ε₂, h₂, hb₂⟩ := hball (-1) (by simp)
  obtain ⟨ε₃, h₃, hb₃⟩ := hball Complex.I (by simp)
  have hlim : Tendsto (fun T' => 2 * Real.exp (-(Real.pi * T'))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop Real.pi_pos))).const_mul 2
  obtain ⟨T', hT', he⟩ := ((eventually_ge_atTop T).and
    (hlim.eventually_lt_const (lt_min h₁ (lt_min h₂ h₃)))).exists
  have hend : ∀ {z w : ℂ} {ε : ℝ}, min ε₁ (min ε₂ ε₃) ≤ ε → ‖w‖ ≤ 1 → w ∈ incomingEnd T' →
      ‖z‖ = ‖w + Complex.I‖ → ‖z‖ < ε := fun hε hw hmem heq =>
    heq ▸ (norm_add_I_lt_of_mem_incomingEnd hw hmem).trans (he.trans_le hε)
  obtain ⟨-, -, h2, h3, h4⟩ := hF.mono hT'
  refine ⟨T', ?_, fun z hz => ?_, fun z hz hm => ?_, fun z hz hm => ?_, fun z hz hm => ?_⟩
  · refine (contMDiffOn_scaledFamily Δ hF).comp (f := fun p : ℂ × TangentBundle
      𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) => ((p.1, c p.1), p.2))
      (fun p hp => ?_) fun p hp => ⟨⟨hp.1, hc01 _ hp.1⟩, trivial⟩
    exact ((contMDiffWithinAt_fst).prodMk_space
      ((hc p.1 hp.1).comp p contMDiffWithinAt_fst fun _ h => h.1)).prodMk contMDiffWithinAt_snd
  · obtain ⟨⟨hd₁, hp⟩, hd₂, -⟩ := hF.2.1 z hz
    have := Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hp (ρ := fun _ _ => c z)
      contMDiffOn_const fun _ _ _ => hc01 z hz
    exact ⟨⟨hd₁, this⟩, hd₂, this⟩
  · have hz1 : c z = 1 := hb₁ z hz.1 (by
      rw [sub_neg_eq_add]
      exact hend (min_le_left _ _) (mem_closedBall_zero_iff.1 hz.1) hm rfl)
    simp only [hz1]
    exact (scaledFamily_one Δ hF hz).trans (h2 z hz hm)
  · have hz1 : c z = 1 := hb₂ z hz.1 (hend ((min_le_right _ _).trans (min_le_left _ _))
      (by rw [norm_mul, Complex.norm_I, one_mul]; exact mem_closedBall_zero_iff.1 hz.1) hm (by
        rw [show Complex.I * z + Complex.I = Complex.I * (z - -1) by ring, norm_mul,
          Complex.norm_I, one_mul]))
    simp only [hz1]
    exact (scaledFamily_one Δ hF hz).trans (h3 z hz hm)
  · have hz1 : c z = 1 := hb₃ z hz.1 (hend ((min_le_right _ _).trans (min_le_right _ _))
      (w := -z) (by rw [norm_neg]; exact mem_closedBall_zero_iff.1 hz.1) (by
        simpa [outgoingEnd, incomingEnd, sub_neg_eq_add, ← sub_eq_add_neg] using hm)
      (by rw [← norm_neg]; congr 1; ring))
    simp only [hz1]
    exact (scaledFamily_one Δ hF hz).trans (h4 z hz hm)

end FloerTheory.BorderedUniqueness

end
