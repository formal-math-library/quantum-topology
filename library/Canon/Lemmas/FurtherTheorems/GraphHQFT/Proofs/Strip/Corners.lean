/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Coordinates

/-!
# The two triangles of a strip

The triangle of a strip next to the coupon and the one next to the middle of the arc have linear
coordinates, with the corners of the strip as vertices.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.cornerWeight`: the coordinates of a point of the strip.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_corner_sum`: the triangles cover the strip.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- The weight of a corner of a strip at a point, in the triangles with the diagonal `ρ`. -/
def cornerWeight (ρ : Bool) (b : Bool × Bool) (p : ℝ × ℝ) : ℝ :=
  let u := if b.1 then p.1 else 1 - p.1
  let v := (1 + outward b.2 * p.2) / 2
  if (b.1 == b.2) = ρ then max (u + v - 1) 0 else min u v

theorem cornerWeight_sum (ρ near : Bool) (q : stdSimplex ℝ (Fin 3)) (b : Bool × Bool) :
    cornerWeight ρ b (∑ i, q i • corner ρ near i) =
      ∑ i, if cornerBit ρ near i = b then q i else 0 := by
  have h₀ := q.2.1 0
  have h₁ := q.2.1 1
  have h₂ := q.2.1 2
  have h : q.1 0 + q.1 1 + q.1 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact q.2.2
  have e : ∀ i, q i = q.1 i := fun _ => rfl
  obtain ⟨b₁, b₂⟩ := b
  simp only [cornerWeight, Fin.sum_univ_three, corner, e, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  generalize q.1 0 = x at *
  generalize q.1 1 = y at *
  generalize q.1 2 = z at *
  cases ρ <;> cases near <;> cases b₁ <;> cases b₂ <;>
    simp [cornerBit, level, outward] <;>
    first
    | (rw [min_eq_left (by linarith)]; linarith)
    | (rw [min_eq_right (by linarith)]; linarith)
    | (rw [max_eq_left (by linarith)]; linarith)
    | linarith

theorem cornerWeight_level (ρ : Bool) (b : Bool × Bool) (e : Bool) {ζ : ℝ}
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) : cornerWeight ρ b (level e, ζ) =
      if b.1 = e then (1 + outward b.2 * ζ) / 2 else 0 := by
  obtain ⟨h₀, h₁⟩ := hζ
  obtain ⟨b₁, b₂⟩ := b
  cases ρ <;> cases b₁ <;> cases b₂ <;> cases e <;> simp [cornerWeight, level, outward] <;> linarith

/-- The triangles cover the strip. -/
theorem exists_corner_sum (ρ : Bool) {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    ∃ near, ∃ q : stdSimplex ℝ (Fin 3), ∑ i, q i • corner ρ near i = p := by
  obtain ⟨s, ζ⟩ := p
  obtain ⟨⟨hs₀, hs₁⟩, hζ₀, hζ₁⟩ := hp
  simp only at hs₀ hs₁ hζ₀ hζ₁
  have key : ∀ near, ∀ q : Fin 3 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∑ i, q i • corner ρ near i = (s, ζ) → ∃ near, ∃ q : stdSimplex ℝ (Fin 3),
        ∑ i, q i • corner ρ near i = (s, ζ) := fun near q h₀ h₁ h => ⟨near, ⟨q, h₀, h₁⟩, h⟩
  cases ρ
  · rcases le_total ((1 + ζ) / 2) s with h | h
    · refine key true ![s - (1 + ζ) / 2, 1 - s, (1 + ζ) / 2] (fun i => ?_) ?_ ?_
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three]
      · simp [Fin.sum_univ_three, corner, cornerBit, level, outward]
        ring
    · refine key false ![1 - (1 + ζ) / 2, (1 + ζ) / 2 - s, s] (fun i => ?_) ?_ ?_
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three]
      · simp [Fin.sum_univ_three, corner, cornerBit, level, outward]
        ring
  · rcases le_total (1 - (1 + ζ) / 2) s with h | h
    · refine key true ![1 - (1 + ζ) / 2, 1 - s, s + (1 + ζ) / 2 - 1] (fun i => ?_) ?_ ?_
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three]
        ring
      · simp [Fin.sum_univ_three, corner, cornerBit, level, outward]
        ring
    · refine key false ![s, 1 - s - (1 + ζ) / 2, (1 + ζ) / 2] (fun i => ?_) ?_ ?_
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three]
        ring
      · simp [Fin.sum_univ_three, corner, cornerBit, level, outward]
        ring

/-- A point of a strip from the weights of the corners. -/
theorem sum_cornerBit (ρ near : Bool) (q : stdSimplex ℝ (Fin 3)) :
    ∑ b : Bool × Bool, (∑ i, if cornerBit ρ near i = b then q i else 0) •
      ((level b.1, outward b.2) : ℝ × ℝ) = ∑ i, q i • corner ρ near i := by
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rfl

end FurtherTheory.GraphHQFT.RibbonGraph

end
