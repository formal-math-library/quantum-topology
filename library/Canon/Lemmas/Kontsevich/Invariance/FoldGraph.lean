/-
Near a birth of critical points the knots of a family are graphs over a direction of the plane.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Reidemeister.Smooth.DividedDifference

/-!
# Near a birth the knots are graphs over a direction of the plane

At a birth or death of a pair of critical points of the height, the velocity of the knot is
horizontal and does not vanish.  By continuity the horizontal velocities of the nearby knots at
the nearby parameters keep a positive inner product with that vector: there the projections of
the knots to the plane are graphs over the direction of the vector.

## Main results

* `Kontsevich.Invariance.exists_fold_graph`: the lower bound for the inner product, on a box
  of times and parameters around the birth.
-/

open scoped ContDiff

namespace Kontsevich.Invariance

/-- The derivative along the circle of a coordinate of a jointly smooth family of knots is
continuous in the time and the parameter jointly. -/
private theorem continuous_deriv_coord {F : ℝ → Knot3} (hF : IsSmoothFamily F) (j : Fin 3) :
    Continuous fun p : ℝ × ℝ => deriv (fun x => F p.1 0 x j) p.2 := by
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 0 p.2 j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hF
  exact (Reidemeister.Smooth.contDiff_deriv_snd (c := fun w x => F w 0 x j) hG).continuous

/-- At a critical point of the height, the two horizontal coordinates of the velocity of a knot
do not both vanish. -/
private theorem sq_add_sq_pos_of_crit (K : Knot3) {s : ℝ} (hs : deriv (K.height 0) s = 0) :
    0 < deriv (fun x => K 0 x 0) s ^ 2 + deriv (fun x => K 0 x 1) s ^ 2 := by
  have hd : DifferentiableAt ℝ (K 0) s := (K.contDiff 0).differentiable (by simp) s
  by_contra hneg
  have h0 : deriv (fun x => K 0 x 0) s ^ 2 + deriv (fun x => K 0 x 1) s ^ 2 = 0 :=
    le_antisymm (not_lt.mp hneg) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h1 : deriv (fun x => K 0 x 0) s = 0 := by nlinarith [sq_nonneg (deriv (fun x => K 0 x 1) s)]
  have h2 : deriv (fun x => K 0 x 1) s = 0 := by nlinarith [sq_nonneg (deriv (fun x => K 0 x 0) s)]
  refine K.deriv_ne_zero 0 s ?_
  ext j
  rw [deriv_euclidean_apply hd j]
  fin_cases j
  · exact h1
  · exact h2
  · exact hs

/-- **Near a birth or death the knots are graphs over one direction of the plane**: on a box of
times and parameters around the birth, the horizontal velocity of the knots has inner product
at least `c > 0` with a fixed vector of the plane. -/
theorem exists_fold_graph {F : ℝ → Knot3} (hF : IsSmoothFamily F) {e s₀ : ℝ}
    (h : IsBirthDeathAt F e s₀) :
    ∃ ν₀ ν₁ r₀ ρ₀ c : ℝ, 0 < r₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ w, |w - e| ≤ ρ₀ → ∀ s, |s - s₀| ≤ r₀ →
      c ≤ deriv (fun x => F w 0 x 0) s * ν₀ + deriv (fun x => F w 0 x 1) s * ν₁ := by
  set ν₀ : ℝ := deriv (fun x => F e 0 x 0) s₀
  set ν₁ : ℝ := deriv (fun x => F e 0 x 1) s₀
  have hpos : 0 < ν₀ ^ 2 + ν₁ ^ 2 := sq_add_sq_pos_of_crit (F e) h.crit
  have hcont : Continuous fun p : ℝ × ℝ =>
      deriv (fun x => F p.1 0 x 0) p.2 * ν₀ + deriv (fun x => F p.1 0 x 1) p.2 * ν₁ :=
    ((continuous_deriv_coord hF 0).mul continuous_const).add
      ((continuous_deriv_coord hF 1).mul continuous_const)
  have hopen : IsOpen {p : ℝ × ℝ | (ν₀ ^ 2 + ν₁ ^ 2) / 2 <
      deriv (fun x => F p.1 0 x 0) p.2 * ν₀ + deriv (fun x => F p.1 0 x 1) p.2 * ν₁} :=
    isOpen_lt continuous_const hcont
  have hmem : (e, s₀) ∈ {p : ℝ × ℝ | (ν₀ ^ 2 + ν₁ ^ 2) / 2 <
      deriv (fun x => F p.1 0 x 0) p.2 * ν₀ + deriv (fun x => F p.1 0 x 1) p.2 * ν₁} := by
    show (ν₀ ^ 2 + ν₁ ^ 2) / 2 < ν₀ * ν₀ + ν₁ * ν₁
    nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (e, s₀) hmem
  refine ⟨ν₀, ν₁, ε / 2, ε / 2, (ν₀ ^ 2 + ν₁ ^ 2) / 2, half_pos hε, half_pos hε, half_pos hpos,
    fun w hw s hs => ?_⟩
  have hin : (w, s) ∈ Metric.ball ((e, s₀) : ℝ × ℝ) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_of_le_of_lt hw (half_lt_self hε)) (lt_of_le_of_lt hs (half_lt_self hε))
  exact le_of_lt (hball hin)

end Kontsevich.Invariance
