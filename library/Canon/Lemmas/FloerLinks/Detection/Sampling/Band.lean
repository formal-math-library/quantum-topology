/-
Lemmas only: a thin band sampled near a vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Sampling.BadVertex

/-!
# A thin band near a vertex

The band of width `δ` consists of the points where a function is less than `δ` in absolute value
and a second one is positive.  Where the first varies by less than `δ` among the centres at a
vertex, the band there is one of two half spaces or empty, so it is unate when both thresholds are.

## Main results

* `FloerLinks.Sampling.isUnateAt_band`
-/

open Grid.Cubical

namespace FloerLinks.Sampling

/-- The cubes of mesh `h` with centres in the band. -/
def band (F R : ℝ × ℝ × ℝ → ℝ) (δ h : ℝ) : Set Vertex :=
  {c | |F (point h c)| < δ ∧ 0 < R (point h c)}

/-- Unate is a property of the cubes at the vertex. -/
theorem isUnateAt_congr {P Q : Set Vertex} {v : Vertex}
    (h : ∀ c, HasCorner c v → (c ∈ P ↔ c ∈ Q)) (hP : IsUnateAt P v) : IsUnateAt Q v :=
  fun p c d hc hc' hd hd' h₁ h₂ h₃ h₄ =>
    hP p c d hc hc' hd hd' ((h c hc).2 h₁) (fun e => h₂ ((h _ hc').1 e))
      (fun e => h₃ ((h d hd).1 e)) ((h _ hd').2 h₄)

variable {F R : ℝ × ℝ × ℝ → ℝ} {δ h : ℝ} {v : Vertex}

/-- **A thin band is unate** where both of its thresholds are. -/
theorem isUnateAt_band (hup : IsUnateAt (sampled (fun x => F x + δ) h) v)
    (hdown : IsUnateAt (sampled (fun x => F x - δ) h) v)
    (hne : ∀ c, HasCorner c v → F (point h c) ≠ δ)
    (hvar : ∀ c d, HasCorner c v → HasCorner d v → |F (point h c) - F (point h d)| < δ)
    (hre : ∀ c d, HasCorner c v → HasCorner d v → c ∈ band F R δ h → 0 < R (point h d)) :
    IsUnateAt (band F R δ h) v := by
  by_cases hex : ∃ c, HasCorner c v ∧ c ∈ band F R δ h
  swap
  · exact fun p c d hc _ _ _ h₁ _ _ _ => hex ⟨c, hc, h₁⟩
  obtain ⟨c₀, hc₀, hb₀⟩ := hex
  by_cases hall : ∀ d, HasCorner d v → -δ < F (point h d)
  · refine isUnateAt_congr (fun d hd => ?_) hdown.compl
    simp only [sampled, band, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, sub_nonpos, abs_lt]
    exact ⟨fun hle => ⟨⟨hall d hd, hle.lt_of_ne (hne d hd)⟩, hre c₀ d hc₀ hd hb₀⟩,
      fun hd' => hd'.1.2.le⟩
  · push Not at hall
    obtain ⟨e, he, hle⟩ := hall
    refine isUnateAt_congr (fun d hd => ?_) hup
    simp only [sampled, band, Set.mem_ofPred_eq, abs_lt]
    refine ⟨fun hlt => ⟨⟨by linarith, ?_⟩, hre c₀ d hc₀ hd hb₀⟩, fun hd' => by linarith [hd'.1.1]⟩
    linarith [(abs_lt.1 (hvar d e hd he)).2, (abs_nonneg (F (point h c₀))).trans_lt hb₀.1]

end FloerLinks.Sampling
