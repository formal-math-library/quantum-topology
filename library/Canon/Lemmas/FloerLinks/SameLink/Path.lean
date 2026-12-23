/-
Paths of positions of the corners of a diagram.
-/
import Canon.Lemmas.FloerLinks.SameLink.Events
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Paths of positions

Along a continuous path of positions of the corners of a diagram finitely many small moves join
the drawings at the ends.

## Main results

* `FloerLinks.SameLink.exists_isJoined_of_path`: the statement.
-/

open Set GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ}

/-- **Paths.**  A continuous path of positions joins the drawing at its start to one at its end
that follows it. -/
theorem exists_isJoined_of_path {D : DrawnDiagram} (hD : D.IsUncoloured) (hA : CrossingsApart D)
    (T : ℝ → Fin D.numEdges → ℝ × ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn T (Icc a b)) (hT : ∀ t ∈ Icc a b, IsPosition D (T t))
    (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hd : Draws (reposition D (T a) (hT a (left_mem_Icc.2 hab))) L k) :
    ∃ (k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (hd' : Draws (reposition D (T b) (hT b (right_mem_Icc.2 hab))) L k'),
      IsFollowedBy D (T a) (T b) k k' ∧ Drawing.IsJoined N
        ⟨_, k, isUncoloured_reposition hD, crossingsApart_reposition hA, hd⟩
        (⟨_, k', isUncoloured_reposition hD, crossingsApart_reposition hA, hd'⟩ : Drawing L) := by
  have hnear := fun t : Icc a b => exists_isJoined_of_near (L := L) (N := N) hD hA
    (hT t t.2)
  choose η hη hmove using hnear
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Icc a b)))
    isCompact_univ (c := fun t : Icc a b => {u : Icc a b | dist (T u.1) (T t.1) < η t})
    (fun t => isOpen_lt ((continuous_dist).comp ((hcont.domRestrict).prodMk continuous_const))
      continuous_const)
    fun t _ => mem_iUnion.2 ⟨t, by simpa using hη t⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  set x : ℕ → ℝ := fun j => min b (a + j * (δ / 2)) with hx
  have hmem : ∀ j, x j ∈ Icc a b := fun j =>
    ⟨le_min hab (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  suffices key : ∀ (j : ℕ) (y : ℝ) (hy : y ∈ Icc a b), x j = y →
      ∃ (k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd' : Draws (reposition D (T y) (hT y hy)) L k'),
      IsFollowedBy D (T a) (T y) k k' ∧ Drawing.IsJoined N
        ⟨_, k, isUncoloured_reposition hD, crossingsApart_reposition hA, hd⟩
        (⟨_, k', isUncoloured_reposition hD, crossingsApart_reposition hA, hd'⟩ : Drawing L) by
    refine key (2 * m) b (right_mem_Icc.2 hab) (min_eq_left ?_)
    have h := (div_lt_iff₀ hδ).1 hm
    push_cast
    linarith
  intro j
  induction j with
  | zero =>
    intro y hy hy'
    obtain rfl : y = a := hy'.symm.trans (by simp [hx, hab])
    exact ⟨k, hd, IsFollowedBy.refl D _ k, Drawing.IsJoined.refl _⟩
  | succ j ih =>
    intro y hy hy'
    subst hy'
    obtain ⟨k₁, hd₁, hf₁, hj₁⟩ := ih (x j) (hmem j) rfl
    obtain ⟨t, ht⟩ := hleb ⟨x j, hmem j⟩ (mem_univ _)
    have hd₀ : dist (T (x j)) (T t) < η t :=
      ht (Metric.mem_ball_self hδ : (⟨x j, hmem j⟩ : Icc a b) ∈ Metric.ball _ δ)
    have hd₂ : dist (T (x (j + 1))) (T t) < η t := by
      refine ht (a := ⟨x (j + 1), hmem _⟩) ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      calc |x (j + 1) - x j| ≤ |(a + (j + 1 : ℕ) * (δ / 2)) - (a + j * (δ / 2))| := by
            simp only [hx]
            exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
        _ = δ / 2 := by
            push_cast
            rw [show a + (j + 1) * (δ / 2) - (a + j * (δ / 2)) = δ / 2 by ring,
              abs_of_pos (half_pos hδ)]
        _ < δ := half_lt_self hδ
    obtain ⟨k', hd', hf', hj'⟩ := hmove t (T (x j)) (T (x (j + 1))) (hT _ (hmem j))
      (hT _ (hmem (j + 1)))
      (fun e => (dist_eq_norm (T (x j) e) (T t e)) ▸ (dist_le_pi_dist _ _ e).trans_lt hd₀)
      (fun e => (dist_eq_norm (T (x (j + 1)) e) (T t e)) ▸
        (dist_le_pi_dist _ _ e).trans_lt hd₂) k₁ hd₁
    exact ⟨k', hd', hf₁.trans hf', hj₁.trans hj'⟩

end FloerLinks.SameLink
