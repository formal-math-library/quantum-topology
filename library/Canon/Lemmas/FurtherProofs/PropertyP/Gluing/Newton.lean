/-
Small zeros of equations with an invertible linear part and a remainder of second order.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Newton's step with a remainder of second order

Near an approximate solution the equation reads `a + L x + Q x = 0`, where `L` is invertible and
`‖Q x - Q y‖ ≤ b (‖x‖ + ‖y‖) ‖x - y‖` for small `x` and `y`.  The quadratic part of the curvature
is of this kind, and so is the remainder of a perturbation by holonomies.  There is exactly one
small zero if `a` is small, with bounds which only depend on those of `L⁻¹` and `Q`, so not on the
length of a neck.

## Main results

* `FurtherProofs.PropertyP.exists_zero_of_remainder`: the small zero.
* `FurtherProofs.PropertyP.norm_remainder_sub_le`: remainders of maps with Lipschitz derivatives.
* `FurtherProofs.PropertyP.eventually_existsUnique_zero`: for a family of equations.
-/

open Filter Topology

namespace FurtherProofs.PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Newton's step**: if `‖L⁻¹‖ ≤ c`, the remainder has the constant `b` in the ball of radius
`r`, `4 c b r ≤ 1` and `2 c ‖a‖ ≤ r`, then `a + L x + Q x = 0` has exactly one solution of norm at
most `r`, and its norm is at most `2 c ‖a‖`. -/
theorem exists_zero_of_remainder [CompleteSpace E] (a : F) (L : E ≃L[ℝ] F) {Q : E → F}
    {c b r : ℝ} (hc : 0 ≤ c) (hL : ∀ w, ‖L.symm w‖ ≤ c * ‖w‖) (hb : 0 ≤ b) (hQ0 : Q 0 = 0)
    (hQ : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖Q x - Q y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * (c * b * r) ≤ 1) (ha : 2 * (c * ‖a‖) ≤ r) :
    ∃ x, ‖x‖ ≤ 2 * (c * ‖a‖) ∧ a + L x + Q x = 0 ∧
      ∀ y, ‖y‖ ≤ r → a + L y + Q y = 0 → y = x := by
  set T : E → E := fun x => -L.symm (a + Q x) with hT
  have hdiff : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖T x - T y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y hx hy
    have hid : T x - T y = -L.symm (Q x - Q y) := by
      simp only [hT, map_sub, map_add]
      abel
    rw [hid, norm_neg]
    calc ‖L.symm (Q x - Q y)‖ ≤ c * (b * (‖x‖ + ‖y‖) * ‖x - y‖) :=
          (hL _).trans (mul_le_mul_of_nonneg_left (hQ x y hx hy) hc)
      _ ≤ c * (b * (r + r) * ‖x - y‖) := by gcongr
      _ = 2 * (c * b * r) * ‖x - y‖ := by ring
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hiff : ∀ x, a + L x + Q x = 0 ↔ T x = x := fun x => by
    rw [hT]
    constructor
    · intro h
      have h1 : a + Q x = -L x := by
        rw [eq_neg_iff_add_eq_zero, ← h]
        abel
      simp [h1]
    · intro h
      have h1 : L x = -(a + Q x) := by
        conv_lhs => rw [← h]
        simp
      rw [h1]
      abel
  have hT0 : ‖T 0‖ ≤ c * ‖a‖ := by
    simpa [hT, hQ0] using hL a
  set ρ : ℝ := 2 * (c * ‖a‖) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hmaps : Set.MapsTo T (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖T x‖ ≤ ‖T 0‖ + ‖T x - T 0‖ := norm_le_insert' _ _
      _ ≤ c * ‖a‖ + 1 / 2 * ‖x - 0‖ :=
          add_le_add hT0 (hdiff x 0 (hx.trans ha) (by simpa using hρ0.trans ha))
      _ ≤ ρ := by rw [sub_zero]; linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hmem : ∀ z : Metric.closedBall (0 : E) ρ, ‖(z : E)‖ ≤ r := fun z =>
      (mem_closedBall_zero_iff.1 z.2).trans ha
    simpa using hdiff x y (hmem x) (hmem y)
  obtain ⟨x, hx, hfix, -⟩ := hcontr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hρ0) (edist_ne_top _ _)
  refine ⟨x, mem_closedBall_zero_iff.1 hx, (hiff x).2 hfix, fun y hy hy0 => ?_⟩
  have h := hdiff y x hy ((mem_closedBall_zero_iff.1 hx).trans ha)
  rw [(hiff y).1 hy0, hfix.eq] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (y - x)]))

/-- **The remainder of a map with a Lipschitz derivative.** -/
theorem norm_remainder_sub_le {g : E → F} {g' : E → E →L[ℝ] F} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ x, HasFDerivAt g (g' x) x) (hb' : ∀ x y, ‖g' x - g' y‖ ≤ b * ‖x - y‖) (x y : E) :
    ‖g x - g' 0 x - (g y - g' 0 y)‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  refine (convex_segment y x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => g z - g' 0 z) (f' := fun z => g' z - g' 0)
    (fun z _ => ((hg z).sub (g' 0).hasFDerivAt).hasFDerivWithinAt) (fun z hz => ?_)
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  refine (hb' z 0).trans (mul_le_mul_of_nonneg_left ?_ hb)
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := hz
  rw [sub_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- **The small zeros of a family of equations** on spaces of their own, with common bounds: for
some radius, if the constant terms tend to zero, there is eventually exactly one zero in the ball
of this radius, and it is as small as we like. -/
theorem eventually_existsUnique_zero {α : Type*} {l : Filter α} {E F : α → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)] [∀ n, CompleteSpace (E n)]
    [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℝ (F n)] {a : ∀ n, F n}
    {L : ∀ n, E n ≃L[ℝ] F n} {Q : ∀ n, E n → F n} {c b r₀ : ℝ}
    (hL : ∀ᶠ n in l, ∀ w, ‖(L n).symm w‖ ≤ c * ‖w‖) (hr₀ : 0 < r₀)
    (hQ : ∀ᶠ n in l, Q n 0 = 0 ∧ ∀ x y, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖Q n x - Q n y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖)
    (ha : Tendsto (fun n => ‖a n‖) l (𝓝 0)) :
    ∃ ρ ∈ Set.Ioc 0 r₀, ∀ r ∈ Set.Ioc 0 ρ, ∀ᶠ n in l, ∃ x, ‖x‖ ≤ r ∧ a n + L n x + Q n x = 0 ∧
      ∀ y, ‖y‖ ≤ ρ → a n + L n y + Q n y = 0 → y = x := by
  set K : ℝ := 4 * (|c| * |b|) + 1
  have hK : 0 < K := by positivity
  set ρ := min r₀ (1 / K)
  have hρ : 0 < ρ := lt_min hr₀ (by positivity)
  have hρK : 4 * (|c| * |b| * ρ) ≤ 1 :=
    calc 4 * (|c| * |b| * ρ) ≤ K * ρ := by
          have : 0 ≤ ρ := hρ.le
          nlinarith
      _ ≤ K * (1 / K) := by gcongr; exact min_le_right _ _
      _ = 1 := mul_one_div_cancel hK.ne'
  refine ⟨ρ, ⟨hρ, min_le_left _ _⟩, fun r hr => ?_⟩
  have hlim : Tendsto (fun n => 2 * (|c| * ‖a n‖)) l (𝓝 0) := by
    simpa using (ha.const_mul |c|).const_mul 2
  filter_upwards [hL, hQ, hlim.eventually (ge_mem_nhds hr.1)] with n hLn ⟨hQ0, hQn⟩ han
  obtain ⟨x, hx, hx0, huniq⟩ := exists_zero_of_remainder (a n) (L n) (Q := Q n) (b := |b|)
    (r := ρ) (abs_nonneg c)
    (fun w => (hLn w).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)))
    (abs_nonneg b) hQ0 (fun x y hx hy => (hQn x y (hx.trans (min_le_left _ _))
      (hy.trans (min_le_left _ _))).trans (by gcongr; exact le_abs_self b)) hρK (han.trans hr.2)
  exact ⟨x, hx.trans han, hx0, huniq⟩

end FurtherProofs.PropertyP
