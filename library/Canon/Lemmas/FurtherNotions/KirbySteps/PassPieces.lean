/-
A strand passes under a foot, in framed tangles that are put together from three pieces.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.PassImage
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLink
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Thin

/-!
# Passing under a foot, piece by piece

Two framed tangles above standing 1-handles consist of the same lower and the same upper piece and
of a slab between them, in which a strand passes in front of the legs on a foot in the first one and
behind them in the second.  If the other strands keep away from it, the two framed tangles belong to
isotopic relative 2-handlebodies.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isIsotopic_of_pieces`
-/

open Set Function Metric Filter TangleB FurtherNotions.KirbySteps
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The point `p` of the box of a framed tangle is far from the foot with the number `N`, or near
the legs on it, so that it does not move when a strand passes under the foot. -/
def IsClear (N : ℕ) (p : ℝ × ℝ × ℝ) : Prop :=
  7 / 16 ≤ |p.1 - (N + 1 / 2)| ∨ axisDistBox (N + 1 / 2) p ≤ 1 / 16

variable {s t m N : ℕ} {k : ℕ → ℕ} {a₀ c₀ a₁ c₁ a₁' c₁' a₂ c₂ a₃ c₃ a₃' c₃' a₄ c₄ a₄' c₄' : ℕ}
  {S₀ : FramedTangleB a₀ c₀} {X : FramedTangleB a₁ c₁} {X' : FramedTangleB a₁' c₁'}
  {S₂ : FramedTangleB a₂ c₂} {P : FramedTangleB a₃ c₃} {P' : FramedTangleB a₃' c₃'}
  {S : FramedTangleB a₄ c₄} {S' : FramedTangleB a₄' c₄'}

/-- Whether a point is clear of a foot does not depend on its height. -/
theorem isClear_add {p : ℝ × ℝ × ℝ} {h : ℝ} : IsClear N (p + (0, 0, h)) ↔ IsClear N p := by
  simp [IsClear, axisDistBox]

/-- The framing of a passing strand, lifted. -/
theorem image_passFrames (x₀ : ℝ) (x : ℝ → ℝ) (a b h σ : ℝ) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, h), q.2)) '' passFrames x₀ x a b σ =
      passFrames x₀ (fun z => x (z - h)) (a + h) (b + h) σ := by
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z + h, ⟨by linarith [hz.1], by linarith [hz.2]⟩, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z - h, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩, by simp⟩

/-- **A strand passes under a foot**, in framed tangles that are put together from three pieces. -/
theorem exists_isIsotopic_of_pieces (hP : X.IsProduct S₀ P) (hP' : X'.IsProduct S₀ P')
    (hS : S₂.IsProduct P S) (hS' : S₂.IsProduct P' S') (hpl : IsPlaced s t m k S)
    (hpl' : IsPlaced s t m k S') (hN : 2 * s ≤ N) (hXh : X.height ≤ 1 / 8)
    (hXX : X'.height = X.height) {C : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {x : ℝ → ℝ}
    (hX : X.framing = C ∪ passFrames (N + 1 / 2) x 0 X.height (-1))
    (hX' : X'.framing = C ∪ passFrames (N + 1 / 2) x 0 X.height 1)
    (h₀ : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ S₀.framing ∪ C, IsClear N (q.1 + r • q.2)) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 16) (hηh : η ≤ S₂.height)
    (h₂ : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ S₂.framing, IsClear N (q.1 + r • q.2) ∨
      η ≤ (q.1 + r • q.2).2.2) :
    ∃ W W' : Handlebody s t, W.IsBuiltFrom m k S ∧ W'.IsBuiltFrom m k S' ∧ W.IsIsotopic W' := by
  obtain ⟨ε₁, hε₁, hthin⟩ := exists_isThin hpl.hasBlackboardEnds
  obtain ⟨ε₂, hε₂, hthin'⟩ := exists_isThin hpl'.hasBlackboardEnds
  obtain ⟨ε₃, hε₃, hclear⟩ := Metric.eventually_nhds_iff.1 (h₀.and h₂)
  obtain ⟨ε, hε, he1, he2, he3, he4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε < ε₃ ∧ ε ≤ 1 / 16 := by
    refine ⟨min (min ε₁ ε₂) (min (ε₃ / 2) (1 / 16)), by positivity, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, hW, htr⟩ := hpl.exists_isBuiltFrom (hthin ε hε he1)
  have hPh : P.height = X.height + S₀.height := hP.1.2.2.1
  have hPh' : P'.height = X.height + S₀.height := hXX ▸ hP'.1.2.2.1
  have hSh : S.height = S₂.height + P.height := hS.1.2.2.1
  have hSh' : S'.height = S₂.height + P'.height := hS'.1.2.2.1
  -- the framings
  obtain ⟨A, hAdef⟩ : ∃ A, A = S₀.framing ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, S₀.height), q.2)) '' C ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, X.height + S₀.height), q.2)) ''
          S₂.framing := ⟨_, rfl⟩
  have hfr : S.framing = A ∪ passFrames (N + 1 / 2) (fun z => x (z - S₀.height)) S₀.height
      (X.height + S₀.height) (-1) := by
    rw [hS.2, hP.2, hX, image_union, image_passFrames, zero_add, hPh, hAdef]
    simp only [union_assoc, union_comm, union_left_comm]
  have hfr' : S'.framing = A ∪ passFrames (N + 1 / 2) (fun z => x (z - S₀.height)) S₀.height
      (X.height + S₀.height) 1 := by
    rw [hS'.2, hP'.2, hX', image_union, image_passFrames, zero_add, hPh', hAdef]
    simp only [union_assoc, union_comm, union_left_comm]
  have hA : ∀ q ∈ A, ∀ r, |r| ≤ ε → 7 / 16 ≤ |(q.1 + r • q.2).1 - (N + 1 / 2)| ∨
      axisDistBox (N + 1 / 2) (q.1 + r • q.2) ≤ 1 / 16 ∨
        X.height + S₀.height + η ≤ (q.1 + r • q.2).2.2 := by
    intro q hq r hr
    obtain ⟨hc1, hc2⟩ := hclear (y := r) (by simpa using hr.trans_lt he3)
    have key : ∀ {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {h : ℝ}, q.1 + (0, 0, h) + r • q.2 =
        q.1 + r • q.2 + (0, 0, h) := fun {q h} => add_right_comm _ _ _
    rw [hAdef] at hq
    obtain (hq | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩ := hq
    · exact or_assoc.1 (Or.inl (hc1 q (Or.inl hq)))
    · rw [key]
      exact or_assoc.1 (Or.inl (isClear_add.2 (hc1 q (Or.inr hq))))
    · rw [key]
      refine or_assoc.1 ((hc2 q hq).imp isClear_add.2 fun h => ?_)
      change _ ≤ (q.1 + r • q.2).2.2 + (X.height + S₀.height)
      linarith
  obtain ⟨W', h1, h2⟩ := hW.exists_pass (hthin ε hε he1) he4 htr hpl' (by rw [hSh, hSh', hPh, hPh'])
    (hthin' ε hε he2) hN S₀.height_pos.le (by linarith) hη hη1 (by rw [hSh, hPh]; linarith) hA hfr
    hfr'
  exact ⟨W, W', hW, h2, h1⟩

end FurtherNotions.RelativeHandlebody

end
