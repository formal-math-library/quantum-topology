/-
Segments in the realisation of a stratified complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints

/-!
# Segments in a simplex

A point on a face of a simplex is joined to a point inside the simplex by a segment that runs inside
it from the start.

## Main results

* `FurtherNotions.RTDefect.exists_segment_of_support_subset`: this segment.
-/

noncomputable section

open Finset Topology

universe u

namespace FurtherNotions.RTDefect

open DefectTQFT StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- A point is joined to one in a simplex of which it lies on a face by a segment whose other points
lie in the open simplex. -/
theorem exists_segment_of_support_subset {K : StratifiedComplex L c} {z w : K.Space}
    (hzw : K.support z.1 ⊆ K.support w.1) :
    ∃ γ : unitInterval → K.Space, Continuous γ ∧ γ 0 = z ∧ γ 1 = w ∧
      ∀ τ ≠ 0, K.support (γ τ).1 = K.support w.1 := by
  have hs : K.support w.1 ∈ K.faces := w.2.2.2.1
  have hoff : ∀ v ∉ K.support w.1, z.1 v = 0 ∧ w.1 v = 0 := fun v hv =>
    ⟨eq_zero_of_support_subset z hzw hv, eq_zero_of_support_subset w subset_rfl hv⟩
  have hsum : ∑ v ∈ K.support w.1, z.1 v = 1 ∧ ∑ v ∈ K.support w.1, w.1 v = 1 :=
    ⟨sum_eq_one K z (subset_vertexFinset hs) hzw,
      sum_eq_one K w (subset_vertexFinset hs) subset_rfl⟩
  have hmem : ∀ τ : unitInterval, (1 - τ.1) • z.1 + τ.1 • w.1 ∈ K.points := fun τ =>
    mem_points_of_mem_faces hs
      (fun v => add_nonneg (mul_nonneg (sub_nonneg.2 τ.2.2) (z.2.1 v))
        (mul_nonneg τ.2.1 (w.2.1 v)))
      (fun v hv => by simp [hoff v hv])
      (by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum.1, hsum.2]
        ring)
  refine ⟨fun τ => ⟨_, hmem τ⟩, Continuous.subtype_mk (by fun_prop) _,
    Subtype.ext (by simp), Subtype.ext (by simp), fun τ hτ => ?_⟩
  ext v
  simp only [support, mem_filter, and_congr_right_iff]
  refine fun hv => ⟨fun h h0 => h ?_, fun h h0 => ?_⟩
  · simp [hoff v fun h' => (mem_filter.1 h').2 h0]
  · have h2 : 0 < τ.1 * w.1 v := mul_pos (lt_of_le_of_ne τ.2.1 fun h' => hτ (Subtype.ext h'.symm))
      (lt_of_le_of_ne (w.2.1 v) (Ne.symm h))
    have h3 : 0 ≤ (1 - τ.1) * z.1 v := mul_nonneg (sub_nonneg.2 τ.2.2) (z.2.1 v)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact absurd h0 (add_pos_of_nonneg_of_pos h3 h2).ne'

end FurtherNotions.RTDefect

end
