/-
The half turn of two lines beside a third.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Cable
import Canon.Lemmas.Jacobi.Strands.BraidWord.Polygon
import Canon.Lemmas.Jacobi.Strands.BraidWord.Vertex
import Canon.Lemmas.Jacobi.Strands.Collision.Associator

/-!
# Three lines

Two neighbouring lines turn beside a third at the origin.  Seen from the feet where the two are
merged, this is the half turn of two lines; the way from there to the feet at rest is a part of
the associator.

## Main results

* `Jacobi.Strands.segment_axis_mul_halfTurn`
-/

open Braid BraidGroup Function

noncomputable section

namespace Jacobi.Strands

/-- The middle feet of a half turn of the lines at `m` and `m + 1` beside one at the origin. -/
def turnFeetThree (m : ℝ) (b : Bool) : Feet 3 :=
  ![0, ![m + 2⁻¹, cond b (-2⁻¹) 2⁻¹], ![m + 2⁻¹, cond b 2⁻¹ (-2⁻¹)]]

/-- A triangle of the half turn of two lines beside a third, at the feet where the two merge. -/
theorem segment_merged_mul_segment {m : ℝ} (hm : 0 < m) {V W : Feet 3} {V₀ W₀ : Feet 2}
    (hV0 : V 0 = 0) (hW0 : W 0 = 0) (hV1 : V 1 = V₀ 0 + ![m, 0]) (hV2 : V 2 = V₀ 1 + ![m, 0])
    (hW1 : W 1 = W₀ 0 + ![m, 0]) (hW2 : W 2 = W₀ 1 + ![m, 0])
    (hle : ∀ i, 0 ≤ V₀ i 0 ∧ 0 ≤ W₀ i 0)
    (hinj : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u + v → Injective (u • V₀ + v • W₀)) :
    segment (axisFeet ![0, m + 1, m + 1]) V * segment V W =
      cable ![none, some 0, some 1] (segment V₀ W₀) *
        segment (axisFeet ![0, m + 1, m + 1]) W := by
  set T : Feet 3 := axisFeet ![0, m + 1, m + 1] with hTf
  set c : Fin 2 → ℝ := ![1, 0] with hc
  set V' : Feet 2 := fun i => V₀ i - c with hV'
  set W' : Feet 2 := fun i => W₀ i - c with hW'
  have e : segment V₀ W₀ = segment V' W' :=
    (segment_congr_move one_pos (-c) (-c) (fun i j => by simp [hV', sub_eq_add_neg])
      (fun i j => by simp [hW', sub_eq_add_neg])).symm
  rw [e]
  refine segment_mul_segment_gathered (f := ![none, some 0, some 1]) ?_ ?_ ?_ ?_ ?_
  · intro x i h
    fin_cases x <;> simp at h <;> subst h <;> ext j <;> fin_cases j <;>
      simp [hTf, axisFeet, hV1, hV2, hV', hc] <;> ring
  · intro x i h
    fin_cases x <;> simp at h <;> subst h <;> ext j <;> fin_cases j <;>
      simp [hTf, axisFeet, hW1, hW2, hW', hc] <;> ring
  · intro x y hx hy
    fin_cases x <;> fin_cases y <;> simp at hx hy <;> simp [hTf, axisFeet]
  · intro x y hx h
    have h' := congrFun h 0
    fin_cases x <;> fin_cases y <;> simp [hTf, axisFeet] at hx h' ⊢ <;> linarith
  · intro u v hu hv huv hpos
    set G : Feet 3 := T + u • (V - T) + v • (W - T) with hG
    set k : ℝ := (1 - u - v) * (m + 1) + (u + v) * m with hk
    have hk0 : 0 < k := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
      (mul_pos hpos hm)
    have g0 : G 0 = 0 := by
      ext j; fin_cases j <;> simp [hG, hTf, axisFeet, hV0, hW0]
    have g : ∀ i : Fin 2, G i.succ = ![k, 0] + (u • V₀ + v • W₀) i := fun i => by
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [hG, hTf, hk, axisFeet, hV1, hV2, hW1, hW2, Pi.add_apply, Matrix.vecHead,
          Matrix.vecTail] <;> ring
    have hne : ∀ i : Fin 2, G i.succ ≠ 0 := fun i h => by
      have h' := congrFun ((g i).symm.trans h) 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Pi.zero_apply] at h'
      nlinarith [mul_nonneg hu (hle i).1, mul_nonneg hv (hle i).2]
    intro x y hxy
    refine Fin.cases ?_ (fun i => ?_) x hxy <;> refine Fin.cases ?_ (fun j => ?_) y
    · exact fun _ => rfl
    · exact fun h => absurd (g0.symm.trans h).symm (hne j)
    · exact fun h => absurd (h.trans g0) (hne i)
    · intro h
      rw [g, g] at h
      exact congrArg Fin.succ (hinj u v hu hv hpos (add_left_cancel h))

/-- **The half turn of two lines beside a third.** -/
theorem segment_axis_mul_halfTurn {m : ℝ} (hm : 0 < m) (b : Bool) :
    segment (axisFeet ![0, m + 1, m + 1]) (axisFeet ![0, m, m + 1]) *
        (segment (axisFeet ![0, m, m + 1]) (turnFeetThree m b) *
          segment (turnFeetThree m b) (axisFeet ![0, m + 1, m])) =
      cable ![none, some 0, some 1] (halfTurn 2 (0, b)) *
        segment (axisFeet ![0, m + 1, m + 1]) (axisFeet ![0, m + 1, m]) := by
  have hswap : ∀ i, adjSwap 2 ((0, b) : Fin (2 - 1) × Bool).1 i = ![1, 0] i := fun i => by
    fin_cases i <;> rfl
  have hle : ∀ i : Fin 2, 0 ≤ lineFeet 2 i 0 ∧ 0 ≤ turnFeet 2 (0, b) i 0 ∧
      0 ≤ (lineFeet 2 ∘ adjSwap 2 ((0, b) : Fin (2 - 1) × Bool).1) i 0 := fun i => by
    fin_cases i <;> simp [lineFeet, turnFeet, hswap]
  rw [← mul_assoc, segment_merged_mul_segment hm (V₀ := lineFeet 2) (W₀ := turnFeet 2 (0, b)),
    mul_assoc,
    segment_merged_mul_segment hm (V₀ := turnFeet 2 (0, b))
      (W₀ := lineFeet 2 ∘ adjSwap 2 ((0, b) : Fin (2 - 1) × Bool).1),
    ← mul_assoc, ← map_mul]
  · rfl
  all_goals
    first
    | (ext j; fin_cases j <;>
        simp [axisFeet, turnFeetThree, lineFeet, turnFeet, hswap] <;> ring)
    | exact fun i => ⟨(hle i).1, (hle i).2.1⟩
    | exact fun i => ⟨(hle i).2.1, (hle i).2.2⟩
    | (intro u v hu hv h
       first
       | simpa using injective_combination_turn ((0, b) : Fin (2 - 1) × Bool) hu hv le_rfl
           (by linarith) (Or.inr rfl)
       | simpa using injective_combination_turn ((0, b) : Fin (2 - 1) × Bool) le_rfl hu hv
           (by linarith) (Or.inl rfl))

end Jacobi.Strands

end
