/-
The scales of marked half planes when marked points are replaced by others near them.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Placed

/-!
# Replaced points

When marked points on the real line are replaced by finite sets that are very near to them, the
new scale is comparable to the old one far from these sets, and to that of one of them near it.

## Main definitions

* `ScaledHalfPlane.replacedPoints X x Y`: the marked points `X` with `x i` replaced by `Y i`.
* `ScaledHalfPlane.IsReplacement X x ρ Y L`: the points `Y i` are near `x i`, the others are not.

## Main results

* `ScaledHalfPlane.IsReplacement.scale_le_outer`,
  `ScaledHalfPlane.IsReplacement.scale_le_inner`: the scales are comparable.
-/

open Set

noncomputable section

namespace ScaledHalfPlane

variable {ι : Type*} [Fintype ι]

/-- The marked points `X` with the points `x i` replaced by the points `Y i`. -/
def replacedPoints (X : Finset ℂ) (x : ι → ℝ) (Y : ι → Finset ℂ) : Finset ℂ :=
  (X \ Finset.univ.image fun i => (x i : ℂ)) ∪ Finset.univ.biUnion Y

/-- The points `Y i` are much nearer to the marked point `x i` than `ρ i`, and the other marked
points are much farther away. -/
structure IsReplacement (X : Finset ℂ) (x ρ : ι → ℝ) (Y : ι → Finset ℂ) (L : ℝ) : Prop where
  pos : ∀ i, 0 < ρ i
  mem : ∀ i, (x i : ℂ) ∈ X
  injective : Function.Injective x
  nonempty : ∀ i, (Y i).Nonempty
  near : ∀ i, ∀ b ∈ Y i, 2 * ‖b - x i‖ ≤ Real.exp (-L) * ρ i
  far : ∀ i, ∀ a ∈ X, a ≠ x i → 4 * (Real.exp L * ρ i) ≤ ‖a - x i‖

variable {X : Finset ℂ} {x ρ : ι → ℝ} {Y : ι → Finset ℂ} {L : ℝ} {z : ℂ}

theorem mem_replacedPoints : z ∈ replacedPoints X x Y ↔
    (z ∈ X ∧ ∀ i, z ≠ x i) ∨ ∃ i, z ∈ Y i := by
  simp [replacedPoints, eq_comm]

theorem card_replacedPoints_le {N : ℕ} (hY : ∀ i, (Y i).card ≤ N) :
    (replacedPoints X x Y).card ≤ X.card + Fintype.card ι * N := by
  refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_le_card Finset.sdiff_subset) ?_)
  exact Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hY i

theorem replacedPoints_nonempty (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty) :
    (replacedPoints X x Y).Nonempty := by
  obtain ⟨a, ha⟩ := hX
  by_cases hi : ∃ i, a = x i
  · obtain ⟨i, -⟩ := hi
    obtain ⟨b, hb⟩ := hY i
    exact ⟨b, mem_replacedPoints.2 (.inr ⟨i, hb⟩)⟩
  · exact ⟨a, mem_replacedPoints.2 (.inl ⟨ha, not_exists.1 hi⟩)⟩

namespace IsReplacement

variable (h : IsReplacement X x ρ Y L)
include h

/-- Away from the replaced points the scales are comparable. -/
theorem scale_le_outer (hX : X.Nonempty) (hz : ∀ i, Real.exp (-L) * ρ i < ‖z - x i‖) (hzX : z ∉ X)
    (hzY : z ∉ replacedPoints X x Y) :
    scale X z ≤ 2 * √(replacedPoints X x Y).card * scale (replacedPoints X x Y) z ∧
      scale (replacedPoints X x Y) z ≤ 2 * √X.card * scale X z := by
  have hY := replacedPoints_nonempty (x := x) hX h.nonempty
  refine ⟨scale_le_mul_scale hY hzY hzX zero_le_two fun a ha => ?_,
    scale_le_mul_scale hX hzX hzY zero_le_two fun a ha => ?_⟩
  · obtain ⟨ha, -⟩ | ⟨i, ha⟩ := mem_replacedPoints.1 ha
    · exact ⟨a, ha, by linarith [norm_nonneg (z - a)]⟩
    · refine ⟨x i, h.mem i, ?_⟩
      linarith [norm_sub_le_norm_sub_add_norm_sub z a (x i), h.near i a ha, hz i]
  · by_cases hi : ∃ i, a = x i
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨b, hb⟩ := h.nonempty i
      refine ⟨b, mem_replacedPoints.2 (.inr ⟨i, hb⟩), ?_⟩
      have h1 := norm_sub_le_norm_sub_add_norm_sub z (x i : ℂ) b
      rw [norm_sub_rev (x i : ℂ) b] at h1
      linarith [h.near i b hb, hz i, norm_nonneg (b - x i)]
    · exact ⟨a, mem_replacedPoints.2 (.inl ⟨ha, not_exists.1 hi⟩), by
        linarith [norm_nonneg (z - a)]⟩

/-- Near a replaced point the scale is comparable to that of the points that replace it. -/
theorem scale_le_inner (hL : 0 ≤ L) {i : ι} (hz : ‖z - x i‖ < Real.exp L * ρ i) (hzX : z ∉ Y i)
    (hzY : z ∉ replacedPoints X x Y) :
    scale (Y i) z ≤ √(replacedPoints X x Y).card * scale (replacedPoints X x Y) z ∧
      scale (replacedPoints X x Y) z ≤ √(Y i).card * scale (Y i) z := by
  have hsub {a : ℂ} (ha : a ∈ Y i) : a ∈ replacedPoints X x Y := mem_replacedPoints.2 (.inr ⟨i, ha⟩)
  have hE (j : ι) : Real.exp (-L) * ρ j ≤ Real.exp L * ρ j :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (h.pos j).le
  rw [← one_mul (√(replacedPoints X x Y).card), ← one_mul (√(Y i).card)]
  refine ⟨scale_le_mul_scale ((h.nonempty i).imp fun _ => hsub) hzY hzX zero_le_one fun a ha => ?_,
    scale_le_mul_scale (h.nonempty i) hzX hzY zero_le_one fun a ha => ⟨a, hsub ha, by simp⟩⟩
  by_cases hai : a ∈ Y i
  · exact ⟨a, hai, by simp⟩
  obtain ⟨b, hb⟩ := h.nonempty i
  have h1 := norm_sub_le_norm_sub_add_norm_sub z (x i : ℂ) b
  rw [norm_sub_rev (x i : ℂ) b] at h1
  have h2 := norm_sub_le_norm_sub_add_norm_sub a z (x i)
  rw [norm_sub_rev a z] at h2
  refine ⟨b, hb, ?_⟩
  have h3 := h.near i b hb
  have h4 := hE i
  have h5 := mul_pos (Real.exp_pos L) (h.pos i)
  suffices h6 : 3 * (Real.exp L * ρ i) ≤ ‖a - x i‖ by linarith
  obtain ⟨ha, ha'⟩ | ⟨j, ha⟩ := mem_replacedPoints.1 ha
  · linarith [h.far i a ha (ha' i)]
  · have hij : (x j : ℂ) ≠ x i := fun hij => hai (h.injective (Complex.ofReal_injective hij) ▸ ha)
    have h7 := h.far i _ (h.mem j) hij
    have h8 := h.far j _ (h.mem i) hij.symm
    have h9 := norm_sub_le_norm_sub_add_norm_sub (x j : ℂ) a (x i)
    rw [norm_sub_rev (x j : ℂ) a] at h9
    rw [norm_sub_rev (x i : ℂ)] at h8
    linarith [h.near j a ha, hE j]

end IsReplacement

end ScaledHalfPlane

end
