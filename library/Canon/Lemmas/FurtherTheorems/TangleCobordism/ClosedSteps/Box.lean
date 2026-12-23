/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Region
import Canon.FurtherTheorems.TangleMovie

/-!
# Tangle cobordisms in their box

The tangles of a movie run on along the half-lines outside their box, and over the open rectangle
of the diagram a tangle cobordism stays in the box.

## Main results

* `FurtherTheorems.TangleCobordism.hasRays`: tangles with straight ends run on along the half-lines.
* `FurtherTheorems.TangleCobordism.staysInBox`: over the open rectangle.
-/

open Set

namespace FurtherTheorems.TangleCobordism

open TangleB (proj)

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'}

/-- A tangle with straight ends runs on along the half-lines outside its box. -/
theorem hasRays (h : TangleMovie.HasStraightEnds T₀) : HasRays T₀ := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨fun i d hd => ?_, fun i d hd => ?_⟩
  · rw [(h i (-d)).1 (by linarith)]
    ext <;> simp [rayPoint, inward, TangleMovie.inward]
    ring
  · rw [(h i (1 + d)).2 (by linarith)]
    ext <;> simp [rayPoint, inward, TangleMovie.inward]
    ring

/-- The points of a tangle and of its half-lines that project to the open rectangle lie in the open
box. -/
theorem HasRays.curve_mem_openBox (h : HasRays T₀) (x : Fin k ⊕ Fin l) (s : ℝ)
    (hx : proj (T₀.curve x s) ∈ Ioo 0 T₀.width ×ˢ Ioo 0 T₀.height) :
    T₀.curve x s ∈ TangleB.openBox T₀.width T₀.height := by
  rcases x with i | j
  · by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · exact T₀.arc_mem_openBox i s hs
    · have key : ∃ t ∈ ({0, 1} : Set ℝ), ∃ d ≥ 0, T₀.arc i s = rayPoint (T₀.arc i t) d := by
        rcases not_and_or.1 hs with h1 | h1
        · exact ⟨0, by simp, -s, neg_nonneg.2 (not_lt.1 h1), by
            rw [← h.start i _ (neg_nonneg.2 (not_lt.1 h1)), neg_neg]⟩
        · exact ⟨1, by simp, s - 1, sub_nonneg.2 (not_lt.1 h1), by
            rw [← h.stop i _ (sub_nonneg.2 (not_lt.1 h1)), add_sub_cancel]⟩
      obtain ⟨t, ht, d, hd, e⟩ := key
      have h1 := hx.2
      have h2 : (proj (T₀.curve (Sum.inl i) s)).2 = (T₀.arc i s).2.2 := rfl
      rw [h2, e] at h1
      rcases rayPoint_height T₀.height_pos (height_of_mem T₀ i ht) d with h3 | h3 <;>
        rw [h3] at h1 <;> linarith [h1.1, h1.2]
  · exact T₀.circle_mem_openBox j s

/-- Over the open rectangle a tangle cobordism stays in the box. -/
theorem staysInBox (S : TangleMovie.TangleCobordism T₀ T₁) (h : HasRays T₀) :
    StaysInBox T₀.width T₀.height S.carrier := by
  rintro ⟨x, τ⟩ hx hp
  obtain ⟨K, hK, -, hS⟩ := S.side'
  by_cases hxK : x ∈ K
  · exact hK hxK
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hS x hxK τ).1 hx)
    exact h.curve_mem_openBox i s hp

end FurtherTheorems.TangleCobordism
