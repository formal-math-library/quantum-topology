/-
Sliced strands around a point of the axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Ripple
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Strands around a point of the axis

Small waves of a high frequency make the distance of each strand from the axis grow and shrink
between the slices.  The strands may be moved along the axis, so that no chord of the thin knot
points to the centre.

## Main results

* `KnotContact.Thin.exists_isWave_ripple`
* `KnotContact.Thin.IsSliced.exists_add_height`
-/

open Filter Braid

namespace KnotContact.Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- With small waves each strand is nearest to the axis at every second slice. -/
theorem exists_isWave_ripple (h : IsConfLoop ρ r z) :
    ∃ a₀ : ℝ, ∀ a ≥ a₀, ∀ᶠ m : ℕ in atTop, ∀ i, IsWave m (ripple m a (a ^ 2) r i) := by
  have hdr (i : Fin n) := (contDiff_infty_iff_deriv.1 (h.contDiff_r i)).2
  obtain ⟨B, hB⟩ := exists_forall_abs_le (g := fun i => deriv (r i)) (σ := ρ)
    (fun i => (hdr i).continuous) fun i θ => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · θ) (funext (h.shift_r i))
  refine ⟨1 + 2 * |B|, fun a ha => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * |a|)] with m ham i
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) ham
  have hrd : Differentiable ℝ (r i) := (h.contDiff_r i).differentiable (by simp)
  have hrd' : Differentiable ℝ (deriv (r i)) := (hdr i).differentiable (by simp)
  refine isWave_of_hasDerivAt (Nat.cast_pos.1 hm0)
    (hasDerivAt_ripple (Nat.cast_pos.1 hm0) a (a ^ 2) hrd) (by fun_prop) fun θ => ?_
  have hR : |a / m * Real.cos (2 * m * θ)| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_pos hm0]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    rw [div_le_div_iff₀ hm0 two_pos]
    linarith
  have h1 := abs_le.1 hR
  have h2 : |2 * (1 + a / m * Real.cos (2 * m * θ)) * Real.sin (2 * m * θ) *
      deriv (r i) (θ - Real.sin (4 * m * θ) / (4 * m))| ≤ 3 * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 + a / m * Real.cos (2 * m * θ)))]
    refine mul_le_mul ?_ (hB i _) (abs_nonneg _) (by norm_num)
    exact (mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one _)).trans (by linarith)
  have h3 := h.pos i (θ - Real.sin (4 * m * θ) / (4 * m))
  nlinarith [(abs_le.1 h2).2, le_abs_self B, abs_nonneg B]

/-- Sliced strands may be moved along the axis. -/
theorem IsSliced.add_height (h : IsSliced m ρ r z) (c : ℝ) :
    IsSliced m ρ r fun i θ => z i θ + c where
  contDiff_r := h.contDiff_r
  contDiff_z i := (h.contDiff_z i).add contDiff_const
  pos := h.pos
  inj θ i j hr hz := h.inj θ i j hr (add_right_cancel hz)
  shift_r := h.shift_r
  shift_z i θ := congrArg (· + c) (h.shift_z i θ)
  deriv_r := h.deriv_r
  deriv_z i θ hθ := by rw [deriv_add_const, h.deriv_z i θ hθ]
  general θ hθ := ⟨fun i j hij => (h.general θ hθ).injective (add_right_cancel hij),
    fun i j k hij hjk hki => by simpa using (h.general θ hθ).line i j k hij hjk hki⟩
  distance i j hij := by simpa using h.distance i j hij
  width := h.width

/-- The strands can be moved along the axis, so that no long chord passes through the centre. -/
theorem IsSliced.exists_add_height (hm : 0 < m) (h : IsSliced m ρ r z) :
    ∃ c, IsSliced m ρ r (fun i θ => z i θ + c) ∧ ∀ i j θ, Real.sin (2 * m * θ) = 0 →
      z i θ + c + (z j (θ + Real.pi) + c) ≠ 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : (⋃ (i) (j), Set.range fun k : ℤ => -(z i (k * Real.pi / (2 * m)) +
      z j (k * Real.pi / (2 * m) + Real.pi)) / 2).Countable :=
    Set.countable_iUnion fun i => Set.countable_iUnion fun j => Set.countable_range _
  obtain ⟨c, hc⟩ := (h1.dense_compl ℝ).nonempty
  refine ⟨c, h.add_height c, fun i j θ hθ h0 => hc ?_⟩
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hθ
  have hk' : k * Real.pi / (2 * m) = θ := by
    rw [hk, mul_div_cancel_left₀ _ (by positivity)]
  refine Set.mem_iUnion₂.2 ⟨i, j, k, ?_⟩
  simp only [hk']
  linarith

end KnotContact.Thin
