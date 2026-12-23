/-
The motions of the punctures of a marked disc, and discs that converge to it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CurveEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc

/-!
# Motions of marked discs

The motions of a marked disc are affine near its punctures, dilations far out and the identity in
between.  Discs that converge to a marked disc at all points are near it after small motions that
carry punctures to punctures.

## Main results

* `KnotContact.Gluing.MarkedDisc.closedPiece_map_eq`,
  `KnotContact.Gluing.MarkedDisc.closedPiece_map_of_le`,
  `KnotContact.Gluing.MarkedDisc.closedPiece_map_of_mem`: the motions.
* `KnotContact.Gluing.MarkedDisc.eventually_relDist_closedPiece`,
  `KnotContact.Gluing.MarkedDisc.eventually_relDist_openPiece`: nearness after the motions.
-/

open Set Filter Topology Metric Bornology Asymptotics

namespace KnotContact.Gluing

open Compactness (TendstoDisc relDist)

namespace MarkedDisc

variable {k n : ℕ} {D : MarkedDisc k n} {j : Fin k} {z : ℂ}

theorem nonempty_marks : D.marks.Nonempty :=
  Finset.insert_nonempty _ _

theorem point_mem_marks (j : Fin k) : (D.point j : ℂ) ∈ D.marks :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem im_neg_or_eq_of_mem_marks {x : ℂ} (hx : x ∈ D.marks) : x.im < 0 ∨ ∃ j, x = D.point j := by
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact .inl (by simp)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact .inr ⟨j, rfl⟩

/-- The motions of a disc near its punctures. -/
theorem closedPiece_map_eq (hD : D.IsSpread) (θ : Fin k × Fin 2 ⊕ Unit → ℝ)
    (hz : ‖z - D.point j‖ ≤ D.radius) : D.closedPiece.motion.map θ z =
      D.point j + D.radius * θ (.inl (j, 0)) + (1 + θ (.inl (j, 1))) * (z - D.point j) := by
  have h1 : ‖z - (0 : ℝ)‖ ≤ D.radius⁻¹ := by
    have h2 := norm_sub_norm_le z (D.point j)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    rw [Complex.ofReal_zero, sub_zero]
    linarith [hD.abs_lt j, hD.radius_pos]
  refine (discMotion_map_eq θ z).trans ?_
  rw [bump_eq_one (inv_pos.2 hD.radius_pos) h1, endMotion_map_eq hD.radius_pos hD.apart _ hz]
  simp

/-- The motions of a disc far out. -/
theorem closedPiece_map_of_le (hD : D.IsSpread) (θ : Fin k × Fin 2 ⊕ Unit → ℝ)
    (hz : 2 * D.radius⁻¹ ≤ ‖z‖) : D.closedPiece.motion.map θ z = (1 + θ (.inr ())) * z := by
  have h1 := inv_pos.2 hD.radius_pos
  refine (discMotion_map_eq θ z).trans ?_
  rw [bump_eq_zero h1 (by simpa using hz), endMotion_map_of_le hD.radius_pos _ fun i => ?_]
  · push_cast
    ring
  · have h2 := norm_sub_norm_le z (D.point i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [hD.abs_lt i]

/-- Between its punctures and infinity the motions of a disc are the identity. -/
theorem closedPiece_map_of_mem (hD : D.IsSpread) (θ : Fin k × Fin 2 ⊕ Unit → ℝ)
    (hz : ‖z‖ ≤ D.radius⁻¹) (hz' : ∀ i, 2 * D.radius ≤ ‖z - D.point i‖) :
    D.closedPiece.motion.map θ z = z := by
  refine (discMotion_map_eq θ z).trans ?_
  rw [bump_eq_one (inv_pos.2 hD.radius_pos) (by simpa using hz),
    endMotion_map_of_le hD.radius_pos _ hz']
  simp

/-- The motions of a disc that is normalised at infinity, near its punctures. -/
theorem openPiece_map_eq (hD : D.IsSpread) (θ : Fin k × Fin 2 → ℝ)
    (hz : ‖z - D.point j‖ ≤ D.radius) : D.openPiece.motion.map θ z =
      D.point j + D.radius * θ (j, 0) + (1 + θ (j, 1)) * (z - D.point j) :=
  endMotion_map_eq hD.radius_pos hD.apart θ hz

theorem openPiece_map_of_le (hD : D.IsSpread) (θ : Fin k × Fin 2 → ℝ)
    (hz : ∀ i, 2 * D.radius ≤ ‖z - D.point i‖) : D.openPiece.motion.map θ z = z :=
  endMotion_map_of_le hD.radius_pos θ hz

variable {L : Set Phase} {C : ℝ} {S : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {ε : ℝ}

/-- **Discs near a marked disc**, after its motions. -/
theorem eventually_relDist_closedPiece (hD : D.IsSpread) (hb : Function.Injective D.point)
    (hw : IsBoundedMap L D.marks C D.map) (h : TendstoDisc S a u D.point D.map)
    (hS : ∀ m, S m ⊆ upperHalf) {θ : ℕ → Fin k × Fin 2 ⊕ Unit → ℝ} (hθ : Tendsto θ atTop (𝓝 0))
    (hθa : ∀ m j, D.radius * θ m (.inl (j, 0)) = a m j - D.point j) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ z ∈ upperHalf \ D.marks, D.closedPiece.motion.map (θ m) z ∈ S m →
      relDist (u m (D.closedPiece.motion.map (θ m) z)) (D.map z) ≤ ε := by
  obtain ⟨l, hl, hl'⟩ := exists_norm_discMotion_le (x := D.point) hD.radius_pos
    (inv_pos.2 hD.radius_pos)
  have h0 : Tendsto (fun m => ∑ j, |θ m (.inl j)|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ => (tendsto_pi_nhds.1 hθ (.inl j)).abs
  have h1 : Tendsto (fun m => l * ‖θ m‖ + 2 * D.radius * ∑ j, |θ m (.inl j)|) atTop (𝓝 0) := by
    simpa using (hθ.norm.const_mul l).add (h0.const_mul (2 * D.radius))
  have h2 (m : ℕ) : 0 ≤ 2 * D.radius * ∑ j, |θ m (.inl j)| :=
    mul_nonneg (mul_nonneg zero_le_two hD.radius_pos.le)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine h.eventually_relDist_le hb hS nonempty_marks (fun x => im_neg_or_eq_of_mem_marks) hw h1
    (fun m z w => (hl' (θ m) z w).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (h2 m))
      (norm_nonneg _))) (fun m => ?_) (fun m j => ?_) hε
  · have h3 := norm_endMotion_map_sub_le (x := D.point) hD.radius_pos (fun j => θ m (.inl j)) 0
    refine (congrArg norm (discMotion_map_eq (θ m) 0)).trans_le ?_
    rw [mul_zero, add_zero]
    rw [sub_zero] at h3
    exact h3.trans (le_add_of_nonneg_left (by positivity))
  · have h3 := closedPiece_map_eq (j := j) (z := D.point j) hD (θ m)
      (by rw [sub_self, norm_zero]; exact hD.radius_pos.le)
    rw [sub_self, mul_zero, add_zero, ← Complex.ofReal_mul, hθa, ← Complex.ofReal_add,
      add_sub_cancel] at h3
    exact h3

/-- The same for motions that are the identity far out. -/
theorem eventually_relDist_openPiece (hD : D.IsSpread) (hb : Function.Injective D.point)
    (hw : IsBoundedMap L D.marks C D.map) (h : TendstoDisc S a u D.point D.map)
    (hS : ∀ m, S m ⊆ upperHalf) {θ : ℕ → Fin k × Fin 2 → ℝ} (hθ : Tendsto θ atTop (𝓝 0))
    (hθa : ∀ m j, D.radius * θ m (j, 0) = a m j - D.point j) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ z ∈ upperHalf \ D.marks, D.openPiece.motion.map (θ m) z ∈ S m →
      relDist (u m (D.openPiece.motion.map (θ m) z)) (D.map z) ≤ ε := by
  have h1 (m : ℕ) (z : ℂ) : D.closedPiece.motion.map (Sum.elim (θ m) 0) z =
      D.openPiece.motion.map (θ m) z := by
    refine (discMotion_map_eq _ z).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Complex.ofReal_zero, add_zero]
    rfl
  have h2 := eventually_relDist_closedPiece hD hb hw h hS (θ := fun m => Sum.elim (θ m) 0)
    (tendsto_pi_nhds.2 (Sum.rec (fun j => tendsto_pi_nhds.1 hθ j) fun _ => tendsto_const_nhds))
    hθa hε
  simpa only [h1] using h2

end MarkedDisc

end KnotContact.Gluing
