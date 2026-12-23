/-
The sign of the clock in equations over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Adjoint

/-!
# The sign of a clock

If an operator `1 + b R` over a line is invertible with the clock of a vector `c`, then each vector
is a value of the adjoint up to a multiple of `c`.  The multiple has a sign for the vectors which
can be joined to `-c`, up to a small error, without a value of the adjoint on the way.

## Main results

* `FurtherProofs.InstantonKnot.lt_zero_of_isInvertible`: **the sign of the further unknown.**
-/

open ContinuousLinearMap MeasureTheory Set
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H} {c f n z : H} {ε η κ r m : ℝ}

/-- The product of `z` with a vector that has a distance from the range of `T`. -/
private theorem mul_norm_le_abs_inner (h0 : ∀ g, ⟪T g, z⟫ = 0)
    (hz : ∀ x, (∀ g, ⟪T g, x⟫ = 0) → ∃ t : ℝ, x = t • z) {v : H} (h : ∀ g, η ≤ ‖T g + v‖) :
    η * ‖z‖ ≤ |⟪v, z⟫| := by
  obtain ⟨U, hU, _⟩ : ∃ U : Submodule ℝ H, (∀ x, x ∈ U ↔ x ∈ closure (range T)) ∧
      CompleteSpace U :=
    ⟨(LinearMap.range T.toLinearMap).topologicalClosure, fun _ => Iff.rfl, inferInstance⟩
  have h1 (g : H) : T g ∈ U := (hU _).2 (subset_closure ⟨g, rfl⟩)
  have h2 := (hU _).1 (U.starProjection_apply_mem v)
  obtain ⟨t, ht⟩ := hz (v - U.starProjection v) fun g =>
    U.sub_starProjection_mem_orthogonal v (T g) (h1 g)
  have h3 : ⟪U.starProjection v, z⟫ = 0 := closure_minimal (t := {x : H | ⟪x, z⟫ = 0})
    (range_subset_iff.2 h0) (isClosed_eq (by fun_prop) continuous_const) h2
  have h4 : η ≤ ‖t • z‖ := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 h2 δ hδ
    rw [dist_eq_norm] at hg
    refine (h (-g)).trans ?_
    rw [← ht, map_neg, show -T g + v = v - U.starProjection v + (U.starProjection v - T g) by abel]
    exact (norm_add_le _ _).trans (by gcongr)
  have h5 : ⟪v, z⟫ = t * ‖z‖ ^ 2 := by
    rw [← sub_add_cancel v (U.starProjection v), inner_add_left, h3, add_zero, ht,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [norm_smul, Real.norm_eq_abs] at h4
  rw [h5, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖), sq, ← mul_assoc]
  gcongr

/-- The sign of the coefficient of `c`, if the vectors between `f` and `n` have a distance from the
range of `T`, and `c` is nearly a negative multiple of `f` at right angles to it. -/
private theorem lt_zero_of_le_norm_add (h0 : ∀ g, ⟪T g, z⟫ = 0)
    (hz : ∀ x, (∀ g, ⟪T g, x⟫ = 0) → ∃ t : ℝ, x = t • z) (hc : ⟪c, z⟫ = 1) (hm : 0 < m)
    (hκ : 0 < κ) (hε : ε < η) (h1 : |⟪c, z⟫ + m * ⟪f, z⟫| ≤ m * (ε * ‖z‖))
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ g, η ≤ ‖T g + (s • n + (1 - s) • f)‖) {g : H}
    (h : T g + r • c = κ • n) : r < 0 := by
  have h3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : η * ‖z‖ ≤ |s * ⟪n, z⟫ + (1 - s) * ⟪f, z⟫| := by
    have h4 := mul_norm_le_abs_inner h0 hz (h2 s hs)
    rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h4
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by simp [h] at hc
  have h4 : r = κ * ⟪n, z⟫ := by
    have h5 := congrArg (fun x => ⟪x, z⟫) h
    simpa only [inner_add_left, h0, real_inner_smul_left, hc, zero_add, mul_one] using h5
  have h5 : ε * ‖z‖ < η * ‖z‖ := mul_lt_mul_of_pos_right hε hz0
  have hε0 : 0 ≤ ε * ‖z‖ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) hm
  rw [hc] at h1
  have h6 : ⟪f, z⟫ < 0 := by
    by_contra! h6
    have h7 := h3 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_mul, zero_add, sub_zero, one_mul, abs_of_nonneg h6] at h7
    have h8 := (le_abs_self _).trans h1
    linarith [mul_le_mul_of_nonneg_left (h5.le.trans h7) hm.le]
  rw [h4]
  refine mul_neg_of_pos_of_neg hκ ?_
  by_contra! h7
  have h8 : 0 < ⟪n, z⟫ - ⟪f, z⟫ := by linarith
  have h9 := h3 (-⟪f, z⟫ / (⟪n, z⟫ - ⟪f, z⟫)) ⟨by
    exact div_nonneg (by linarith) h8.le, (div_le_one h8).2 (by linarith)⟩
  have h10 : -⟪f, z⟫ / (⟪n, z⟫ - ⟪f, z⟫) * ⟪n, z⟫ +
      (1 - -⟪f, z⟫ / (⟪n, z⟫ - ⟪f, z⟫)) * ⟪f, z⟫ = 0 := by
    field_simp
    ring
  rw [h10, abs_zero] at h9
  linarith

end Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : SquarePaths H →L[ℝ] SquarePaths H} {b : ℝ →ᵇ H →L[ℝ] H} {c f n : SquarePaths H}
  {ε η κ r m : ℝ}
  {S : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin 1 → ℝ)}

/-- **The sign of a clock**: let `1 + b R` be invertible with the clock of `c`, and let a positive
multiple of `n` be a value of the adjoint up to `r • c`.  Then `r` is negative if `c` is near a
negative multiple of `f` on the kernel of `1 + b R`, and the vectors between `f` and `n` have a
distance from the values of the adjoint. -/
theorem lt_zero_of_isInvertible (hS : ∀ x, S x = (greenOperator R b x.1, fun _ => ⟪c, R x.1⟫))
    (hSi : S.IsInvertible) (hm : 0 < m) (hκ : 0 < κ) (hε : ε < η)
    (h1 : ∀ w, greenOperator R b w = 0 → |⟪c, R w⟫ + m * ⟪f, R w⟫| ≤ m * (ε * ‖R w‖))
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ g,
      η ≤ ‖greenOperator (adjoint R) (adjointTerm b) g + (s • n + (1 - s) • f)‖)
    {g : SquarePaths H} (h : greenOperator (adjoint R) (adjointTerm b) g + r • c = κ • n) :
    r < 0 := by
  obtain ⟨e, he⟩ := hSi
  obtain ⟨w, hw⟩ : ∃ w, w = (e.symm (0, fun _ => 1)).1 := ⟨_, rfl⟩
  have hew : S (w, 0) = (0, fun _ => 1) := by
    rw [hw, ← he]
    have : ((e.symm (0, fun _ => 1)).1, (0 : Fin 0 → ℝ)) = e.symm (0, fun _ => 1) :=
      Prod.ext rfl (Subsingleton.elim _ _)
    rw [this]
    exact e.apply_symm_apply _
  rw [hS] at hew
  have hw1 : greenOperator R b w = 0 := congrArg Prod.fst hew
  have hw2 : ⟪c, R w⟫ = 1 := congrFun (congrArg Prod.snd hew) 0
  have h3 (g x : SquarePaths H) : ⟪greenOperator (adjoint R) (adjointTerm b) g, x⟫ =
      ⟪g, x + R (fibreMul volume 2 b x)⟫ := by
    have h4 : greenOperator (adjoint R) (adjointTerm b) g =
      g + fibreMul volume 2 (adjointTerm b) (adjoint R g) := rfl
    rw [h4, ← adjoint_fibreMul, inner_add_left, adjoint_inner_left, adjoint_inner_left,
      inner_add_right]
  have h4 (x : SquarePaths H) : greenOperator R b x = x + fibreMul volume 2 b (R x) := rfl
  refine lt_zero_of_le_norm_add (T := greenOperator (adjoint R) (adjointTerm b)) (z := R w)
    (fun g => ?_) (fun x hx => ?_) hw2 hm hκ hε (h1 w hw1) h2 h
  · rw [h3, ← map_add, ← h4, hw1, map_zero, inner_zero_right]
  · have h5 : x + R (fibreMul volume 2 b x) = 0 := by
      refine ext_inner_left ℝ fun g => ?_
      rw [← h3, hx, inner_zero_right]
    obtain ⟨y, hy⟩ : ∃ y, y = -fibreMul volume 2 b x := ⟨_, rfl⟩
    have h6 : x = R y := by
      rw [hy, map_neg]
      exact eq_neg_of_add_eq_zero_left h5
    have h7 : greenOperator R b y = 0 := by
      rw [h4, ← h6, hy, neg_add_cancel]
    refine ⟨⟪c, x⟫, ?_⟩
    have h8 : S (y, 0) = S (⟪c, x⟫ • w, 0) := by
      rw [hS, hS]
      refine Prod.ext ?_ (funext fun _ => ?_)
      · change greenOperator R b y = greenOperator R b (⟪c, x⟫ • w)
        rw [h7, map_smul, hw1, smul_zero]
      · change ⟪c, R y⟫ = ⟪c, R (⟪c, x⟫ • w)⟫
        rw [← h6, map_smul, real_inner_smul_right, hw2, mul_one]
    have h9 : (y, (0 : Fin 0 → ℝ)) = (⟪c, x⟫ • w, 0) := by
      rw [← he] at h8
      exact e.injective h8
    have h10 : y = ⟪c, x⟫ • w := congrArg Prod.fst h9
    rw [← map_smul, ← h10]
    exact h6

end FurtherProofs.InstantonKnot
