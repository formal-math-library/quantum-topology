/-
Triangles of feet with a vertex where lines are gathered.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Limits
import Canon.Lemmas.Jacobi.Strands.Collision.Moves
import Canon.Lemmas.Jacobi.Strands.Sweep.Triangle

/-!
# Triangles at gathered lines

At feet `Q` some lines may be gathered at one point.  Along a triangle `Q V W` whose feet are apart
except at `Q`, the two sides through `V` differ from the side `Q W` by the cabled segment of the
gathered lines, seen from `Q`: near the vertex the other lines are far away from them.

## Main results

* `Jacobi.Strands.segment_mul_segment_gathered`
-/

open Filter Set Function
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {n n' : ℕ} {f : Fin n' → Option (Fin n)} {Q V W : Feet n'} {V₀ W₀ : Feet n}

/-- **A triangle at gathered lines.**  The lines over some are gathered at `Q` and have the feet
`V₀`, `W₀` seen from there; those over none are apart at `Q` from each other and from them. -/
theorem segment_mul_segment_gathered (hV : ∀ x i, f x = some i → V x - Q x = V₀ i)
    (hW : ∀ x i, f x = some i → W x - Q x = W₀ i)
    (hQ : ∀ x y, (f x).isSome → (f y).isSome → Q x = Q y)
    (hone : ∀ x y, f x = none → Q x = Q y → x = y)
    (hinj : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 < a + b →
      Injective (Q + a • (V - Q) + b • (W - Q))) :
    segment Q V * segment V W = cable f (segment V₀ W₀) * segment Q W := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2 → ℝ, ∀ x, (f x).isSome → Q x = c₀ := by
    by_cases h : ∃ x, (f x).isSome
    · obtain ⟨x, hx⟩ := h
      exact ⟨Q x, fun y hy => hQ y x hy hx⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩
  set q : Feet n' := fun x => Q x - c₀ with hq
  have key : ∀ c ∈ Ioo (0 : ℝ) 1, segment Q V * segment V W =
      holonomy Q (V - Q) 0 c * holonomy ((V - Q) + c⁻¹ • q) (W - V) 0 1 *
        holonomy Q (W - Q) c 1 := by
    intro c hc
    have e1 : Q + (0 : ℝ) • (V - Q) = Q := by simp
    have e2 : Q + (1 : ℝ) • (W - Q) = W := by simp
    have h1 : segment Q (Q + c • (V - Q)) = holonomy Q (V - Q) 0 c := by
      have := segment_part Q (V - Q) hc.1
      rwa [e1] at this
    have h2 : segment (Q + c • (W - Q)) W = holonomy Q (W - Q) c 1 := by
      have := segment_part Q (W - Q) hc.2
      rwa [e2] at this
    have h3 : segment (Q + c • (V - Q)) (Q + c • (W - Q)) =
        holonomy ((V - Q) + c⁻¹ • q) (W - V) 0 1 := by
      have e : W - V = (W - Q + c⁻¹ • q) - (V - Q + c⁻¹ • q) := by abel
      rw [e]
      refine segment_congr_move (P := V - Q + c⁻¹ • q) (Q := W - Q + c⁻¹ • q) hc.1
        (c⁻¹ • c₀) (c⁻¹ • c₀) (fun i j => ?_) (fun i j => ?_) <;>
      · simp only [hq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hc.1.ne']
        ring
    have t1 : segment (Q + c • (V - Q)) V * segment V W = segment (Q + c • (V - Q)) W := by
      refine segment_mul_segment_of_triangle fun a b ha hb hab => ?_
      have e : Q + c • (V - Q) + a • (V - (Q + c • (V - Q))) + b • (W - (Q + c • (V - Q))) =
          Q + (c * (1 - a - b) + a) • (V - Q) + b • (W - Q) := by module
      rw [e]
      exact hinj _ _ (by nlinarith [hc.1]) hb (by nlinarith [hc.2]) (by nlinarith [hc.1, hc.2])
    have t2 : segment (Q + c • (V - Q)) (Q + c • (W - Q)) * segment (Q + c • (W - Q)) W =
        segment (Q + c • (V - Q)) W := by
      refine segment_mul_segment_of_triangle fun a b ha hb hab => ?_
      have e : Q + c • (V - Q) + a • (Q + c • (W - Q) - (Q + c • (V - Q))) +
          b • (W - (Q + c • (V - Q))) =
          Q + (c * (1 - a - b)) • (V - Q) + (a * c + b) • (W - Q) := by module
      rw [e]
      exact hinj _ _ (by nlinarith [hc.1]) (by nlinarith [hc.1]) (by nlinarith [hc.2])
        (by nlinarith [hc.1, hc.2])
    rw [← segment_mul_segment Q V hc.1 hc.2, mul_assoc, t1, ← t2, h1, h2, h3, mul_assoc]
  have hfar := (termTendsto_far f V₀ (W₀ - V₀) (V - Q) (W - V) q hV
    (fun x i h => by rw [Pi.sub_apply, Pi.sub_apply, ← hW x i h, ← hV x i h]; abel)
    (fun x hx => by rw [hq]; exact sub_eq_zero.2 (hc₀ x hx))
    (fun x y hx h => hone x y hx (sub_left_injective h))
    (A := fun _ => (0 : ℝ)) (B := fun _ => (1 : ℝ)) tendsto_const_nhds
    tendsto_const_nhds).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hid : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (((termTendsto_holonomy_ends Q (V - Q) (A := fun _ => (0 : ℝ))
    tendsto_const_nhds hid).mul hfar).mul
      (termTendsto_holonomy_ends Q (W - Q) (B := fun _ => (1 : ℝ)) hid tendsto_const_nhds)).congr'
    (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun c hc => (key c hc).symm)
  rw [holonomy_self, one_mul] at hlim
  exact (termTendsto_const _).unique hlim

end Jacobi.Strands

end
