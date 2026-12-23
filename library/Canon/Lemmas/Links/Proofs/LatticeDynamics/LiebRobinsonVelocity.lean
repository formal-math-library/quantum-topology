import Canon.Lemmas.LatticeDynamics.QuasiLocalEvolution
import Canon.Published.LatticeDynamics.LiebRobinsonVelocity

/-!
# An explicit Lieb–Robinson velocity

Let a Hamiltonian on a lattice be a sum of local terms, and let the norms of the terms that act at
two sites sum to at most `K exp (-α d) / (1 + d) ^ p`, where `d` is the distance of the sites. The
number `LatticeDynamics.spreadVelocity` depends only on `K`, on the exponent `p` and on the growth
of the balls of the lattice. Divided by the rate `α` it is a Lieb–Robinson velocity of the
Heisenberg evolution in the sense of `Published.LatticeDynamics.IsLiebRobinsonVelocity`.

## Main results

* `Published.Links.LiebRobinsonVelocity.isLiebRobinsonVelocity_spreadVelocity`: the number is a
  Lieb–Robinson velocity.
* `Published.Links.LiebRobinsonVelocity.spreadVelocity_pos`,
  `Published.Links.LiebRobinsonVelocity.isLiebRobinsonVelocity_zero`: it is positive, and a system
  without interaction has the smaller velocity zero.
-/

open Finset Real
open LatticeDynamics (SiteGeometry IsLocalNet heisenberg decayWeight convConst spreadVelocity)

namespace Published.Links.LiebRobinsonVelocity

open Published.LatticeDynamics (IsLiebRobinsonVelocity)

variable {V A : Type*} [CStarAlgebra A]

/-- The decay weights between two finite sets of sites at the distance `r` sum to at most
`exp (-α r)` times the number of sites in the smaller set, up to a constant. -/
theorem sum_decayWeight_le (G : SiteGeometry V) {α : ℝ} (hα : 0 ≤ α) {p : ℕ} (hp : G.dim + 2 ≤ p)
    {X Y : Finset V} {r : ℝ} (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ G.dist x y) :
    ∑ x ∈ X, ∑ y ∈ Y, decayWeight G α p x y ≤
      (min X.card Y.card : ℕ) * (convConst G.growth p * exp (-α * r)) := by
  have hI : 0 ≤ G.growth * LatticeDynamics.inverseSquareSum :=
    mul_nonneg G.growth_nonneg LatticeDynamics.inverseSquareSum_nonneg
  have h1 (x : V) (s : Finset V) (hs : ∀ y ∈ s, r ≤ G.dist x y) :
      ∑ y ∈ s, decayWeight G α p x y ≤ convConst G.growth p * exp (-α * r) := by
    calc ∑ y ∈ s, decayWeight G α p x y
        ≤ ∑ y ∈ s, ((1 + G.dist x y : ℝ) ^ p)⁻¹ * exp (-α * r) := by
          refine sum_le_sum fun y hy => ?_
          rw [decayWeight, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
          nlinarith [hs y hy]
      _ ≤ _ := by
          rw [← sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)
          refine (LatticeDynamics.sum_inv_one_add_dist_pow_le G hp x s).trans ?_
          have h2 : (1 : ℝ) ≤ 2 ^ (p + 1) := one_le_pow₀ one_le_two
          rw [convConst]
          nlinarith
  have h3 : 0 ≤ convConst G.growth p * exp (-α * r) :=
    mul_nonneg (LatticeDynamics.convConst_pos G.growth_nonneg p).le (exp_nonneg _)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ h3]
  refine le_min ?_ ?_
  · rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => h1 x Y (hr x hx)
  · rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y hy => ?_
    simp only [decayWeight, G.dist_comm _ y]
    exact h1 y X fun x hx => (hr x hx y hy).trans_eq (by rw [G.dist_comm])

/-- The number `LatticeDynamics.spreadVelocity` is positive. -/
theorem spreadVelocity_pos {growth : ℝ} (hg : 0 ≤ growth) (dim : ℕ) {K : ℕ → ℝ} {k : ℕ}
    (hK : 0 ≤ K k) : 0 < spreadVelocity growth dim K k := by
  have h := LatticeDynamics.convConst_pos hg (dim + 2 + (k + dim))
  rw [spreadVelocity]
  positivity

variable [PseudoMetricSpace V] {P : Finset V → StarSubalgebra ℂ A} {α : ℝ}

/-- For an evolution that does not increase norms, a Lieb–Robinson bound for the observables of
disjoint sets of sites is one for all observables. -/
theorem isLiebRobinsonVelocity_of_disjoint (hα : 0 < α) {τ : ℝ → A → A} {v : ℝ} (hv : 0 ≤ v)
    (hτ : ∀ t b, ‖τ t b‖ ≤ ‖b‖) (h : ∀ {X Y : Finset V} {r : ℝ},
      (∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) → Disjoint X Y → ∀ b ∈ P X, ∀ c ∈ P Y, ∀ t : ℝ,
        ‖⁅τ t b, c⁆‖ ≤
          2 * (min X.card Y.card : ℕ) * (‖b‖ * ‖c‖) * exp (-α * (r - v * |t|))) :
    IsLiebRobinsonVelocity P τ (fun m n => 2 * (min m n : ℕ)) α v where
  rate_pos := hα
  nonneg := hv
  norm_lie_le {X Y r} hr b c hb hc t := by
    by_cases hXY : Disjoint X Y
    · exact h hr hXY b hb c hc t
    obtain ⟨x, hx, hy⟩ := not_disjoint_iff.1 hXY
    have h1 : (1 : ℝ) ≤ (min X.card Y.card : ℕ) :=
      Nat.one_le_cast.2 (le_min (card_pos.2 ⟨x, hx⟩) (card_pos.2 ⟨x, hy⟩))
    have h2 : r ≤ 0 := (hr x hx x hy).trans_eq (dist_self x)
    have h3 : 1 ≤ exp (-α * (r - v * |t|)) :=
      one_le_exp (by nlinarith [mul_nonneg hv (abs_nonneg t)])
    have h4 := one_le_mul_of_one_le_of_one_le h1 h3
    calc ‖⁅τ t b, c⁆‖ ≤ 2 * (‖b‖ * ‖c‖) := by
          refine (norm_sub_le _ _).trans ?_
          have h5 := mul_le_mul_of_nonneg_right (hτ t b) (norm_nonneg c)
          linarith [norm_mul_le (τ t b) c, norm_mul_le c (τ t b)]
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg c)]

variable [DecidableEq V] (hP : IsLocalNet P)

include hP

/-- **The explicit Lieb–Robinson velocity.** Let the terms `h i` of a Hamiltonian act on the finite
sets `S i` of sites, with norms at most `b i`, and let the numbers `b i` of the terms that act at
two sites sum to at most `K k` times the decay weight with the rate `α`. Then
`LatticeDynamics.spreadVelocity` for these data, divided by `α`, is a Lieb–Robinson velocity of the
Heisenberg evolution in the sense of `Published.LatticeDynamics.IsLiebRobinsonVelocity`. -/
theorem isLiebRobinsonVelocity_spreadVelocity (G : SiteGeometry V)
    (hG : ∀ x y : V, dist x y = G.dist x y) (hα : 0 < α) {ι : Type*} [Fintype ι]
    {S : ι → Finset V} {h : ι → A} (hmem : ∀ i, h i ∈ P (S i)) (hself : ∀ i, IsSelfAdjoint (h i))
    {b : ι → ℝ} (hb : ∀ i, ‖h i‖ ≤ b i) {K : ℕ → ℝ} {k : ℕ} (hK : 0 ≤ K k)
    (hpair : ∀ x y, ∑ i with x ∈ S i ∧ y ∈ S i, b i ≤
      K k * decayWeight G α (G.dim + 2 + (k + G.dim)) x y) :
    IsLiebRobinsonVelocity P (heisenberg (∑ i, h i)) (fun m n => 2 * (min m n : ℕ)) α
      (spreadVelocity G.growth G.dim K k / α) := by
  have hH : IsSelfAdjoint (∑ i, h i) := isSelfAdjoint_sum _ fun i _ => hself i
  have hC := LatticeDynamics.convConst_pos G.growth_nonneg (G.dim + 2 + (k + G.dim))
  refine isLiebRobinsonVelocity_of_disjoint hα
    (div_nonneg (spreadVelocity_pos G.growth_nonneg _ hK).le hα.le)
    (LatticeDynamics.norm_heisenberg_le hH) fun {X Y r} hr hXY a ha c hc t => ?_
  have h1 := LatticeDynamics.norm_commutator_evolution_le hP.commute (S := S) (Φ := fun i _ => h i)
    (fun i _ => hmem i) (fun i _ => hself i) (fun i => continuous_const) (fun i _ => hb i)
    (LatticeDynamics.expPropagator_zero _) (LatticeDynamics.expPropagator_mem_unitary hH)
    (LatticeDynamics.hasDerivAt_expPropagator _) (LatticeDynamics.decayWeight_nonneg G α _) hC
    (LatticeDynamics.sum_decayWeight_mul_le G hα.le (Nat.le_add_right _ _)) hK hpair hXY ha hc t
  rw [← LatticeDynamics.heisenberg_eq_conj hH, sub_zero] at h1
  have h2 := sum_decayWeight_le G hα.le (Nat.le_add_right (G.dim + 2) (k + G.dim))
    fun x hx y hy => (hr x hx y hy).trans_eq (hG x y)
  set C := convConst G.growth (G.dim + 2 + (k + G.dim))
  have h3 : exp (2 * K k * C * |t|) * exp (-α * r) ≤
      exp (-α * (r - spreadVelocity G.growth G.dim K k / α * |t|)) := by
    rw [← exp_add, exp_le_exp, mul_sub, ← mul_assoc, neg_mul α (_ / α), mul_div_cancel₀ _ hα.ne',
      spreadVelocity]
    linarith [abs_nonneg t]
  calc ‖⁅heisenberg (∑ i, h i) t a, c⁆‖
      ≤ 2 * ‖a‖ * ‖c‖ * (exp (2 * K k * C * |t|) / C *
          ((min X.card Y.card : ℕ) * (C * exp (-α * r)))) := by
        refine h1.trans ?_
        gcongr
        · exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
            LatticeDynamics.decayWeight_nonneg G α _ x y
        · linarith
    _ = 2 * (min X.card Y.card : ℕ) * (‖a‖ * ‖c‖) *
          (exp (2 * K k * C * |t|) * exp (-α * r)) := by
        field_simp
    _ ≤ _ := by gcongr

/-- Without interaction zero is a Lieb–Robinson velocity, and `LatticeDynamics.spreadVelocity` is
not the least one. -/
theorem isLiebRobinsonVelocity_zero (hα : 0 < α) :
    IsLiebRobinsonVelocity P (heisenberg (0 : A)) (fun m n => 2 * (min m n : ℕ)) α 0 := by
  have h (t : ℝ) (b : A) : heisenberg 0 t b = b := by simp [heisenberg]
  refine isLiebRobinsonVelocity_of_disjoint hα le_rfl (fun t b => (congrArg norm (h t b)).le) ?_
  intro X Y r _ hXY b hb c hc t
  rw [h, (hP.commute hXY b hb c hc).lie_eq, norm_zero]
  positivity

end Published.Links.LiebRobinsonVelocity
