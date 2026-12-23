/-
The centraliser of a group of isometries of hyperbolic space whose limit set is the whole sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.Isometry

/-!
# An isometry commuting with a group whose limit set is full is trivial

Hyperbolic space of any dimension is described here by hyperboloid coordinates: a map
`c : X → E` onto a real inner product space such that
`cosh d(x, y) = √(1 + |cx|²) √(1 + |cy|²) - ⟨cx, cy⟩`.  The boundary point in the direction of the
unit vector `ξ` is approached by `x` when `cx / √(1 + |cx|²)` tends to `ξ`, and
`√(1 + |cx|²) - ⟨cx, ξ⟩` is the exponential of its Busemann function.

* `Hyperbolic.HyperboloidCoord.apply_eq_of_displacement_bddOn`: an isometry that moves, for each
  boundary point, some sequence tending to that point by bounded distances, is the identity.
* `Hyperbolic.HyperboloidCoord.apply_eq_of_commute`: an isometry that commutes with maps whose
  orbit of a point accumulates at every boundary point is the identity.

The model is passed as a hypothesis, so that the results apply to every model of hyperbolic space.
-/

open Filter Metric Topology Real
open scoped RealInnerProductSpace

noncomputable section

namespace Hyperbolic.HyperboloidCoord

variable {E : Type*} [NormedAddCommGroup E]

/-- The last coordinate of the point of the hyperboloid over the vector `v`. -/
def time (v : E) : ℝ :=
  √(1 + ‖v‖ ^ 2)

/-- The last coordinate of a point of the hyperboloid is positive. -/
theorem time_pos (v : E) : 0 < time v :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the last coordinate of the point of the hyperboloid over `v` is `1 + |v|²`. -/
theorem time_sq (v : E) : time v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The last coordinate of a point of the hyperboloid is at least one. -/
theorem one_le_time (v : E) : 1 ≤ time v :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))

/-- The last coordinate of the point over the origin is one. -/
theorem time_zero : time (0 : E) = 1 := by simp [time]

variable [InnerProductSpace ℝ E]

/-- The central projection of the point of the hyperboloid over `v`: the point of the open unit
ball that represents it in the projective model. -/
def klein (v : E) : E :=
  (time v)⁻¹ • v

/-- The central projection of the hyperboloid lies in the open unit ball. -/
theorem norm_klein_lt_one (v : E) : ‖klein v‖ < 1 := by
  rw [klein, norm_smul, norm_inv, Real.norm_of_nonneg (time_pos v).le, inv_mul_eq_div,
    div_lt_one (time_pos v)]
  exact abs_lt_of_sq_lt_sq' (by rw [time_sq]; linarith) (time_pos v).le |>.2

/-- The Lorentz product is the product of the last coordinates times `1 - ⟨k, k'⟩` for the
central projections `k`, `k'`. -/
theorem time_mul_time_sub_inner (v w : E) :
    time v * time w - ⟪v, w⟫ = time v * time w * (1 - ⟪klein v, klein w⟫) := by
  have hv := (time_pos v).ne'
  have hw := (time_pos w).ne'
  rw [klein, klein, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- Two points of the hyperboloid at bounded distance, one of them far from the origin, have
nearby central projections: the square of their distance is at most twice the Lorentz product
divided by the last coordinate. -/
theorem norm_klein_sub_sq_le (v w : E) :
    ‖klein v - klein w‖ ^ 2 ≤ 2 * (time v * time w - ⟪v, w⟫) / time v := by
  have h1 := norm_klein_lt_one v
  have h2 := norm_klein_lt_one w
  have h3 : ‖klein v - klein w‖ ^ 2 ≤ 2 * (1 - ⟪klein v, klein w⟫) := by
    rw [norm_sub_sq_real]
    nlinarith [norm_nonneg (klein v), norm_nonneg (klein w)]
  refine h3.trans ?_
  rw [time_mul_time_sub_inner, le_div_iff₀ (time_pos v)]
  have h4 : 0 ≤ 1 - ⟪klein v, klein w⟫ := by
    have := (sq_nonneg ‖klein v - klein w‖).trans h3
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (one_le_time w)
    (mul_nonneg (time_pos v).le h4)]

variable {X : Type*} [PseudoMetricSpace X] {c : X → E}
  (hc : ∀ x y, cosh (dist x y) = time (c x) * time (c y) - ⟪c x, c y⟫)

include hc

/-- In hyperboloid coordinates the distance to the origin has hyperbolic cosine equal to the last
coordinate. -/
theorem cosh_dist_origin {o : X} (ho : c o = 0) (x : X) : cosh (dist o x) = time (c x) := by
  rw [hc, ho, time_zero, inner_zero_left, one_mul, sub_zero]

/-- If `x` tends to the boundary point `ξ` and stays at bounded distance from `y`, then `y` tends
to the same boundary point. -/
theorem tendsto_klein_of_dist_le {x y : ℕ → X} {ξ : E} (hξ : ‖ξ‖ = 1) {D : ℝ}
    (hx : Tendsto (fun k => klein (c (x k))) atTop (𝓝 ξ)) (hD : ∀ k, dist (x k) (y k) ≤ D) :
    Tendsto (fun k => klein (c (y k))) atTop (𝓝 ξ) := by
  have htime : Tendsto (fun k => (time (c (x k)))⁻¹ ^ 2) atTop (𝓝 0) := by
    have h1 : ∀ k, (time (c (x k)))⁻¹ ^ 2 = 1 - ‖klein (c (x k))‖ ^ 2 := fun k => by
      have hne := (time_pos (c (x k))).ne'
      rw [klein, norm_smul, norm_inv, Real.norm_of_nonneg (time_pos _).le]
      field_simp
      linarith [time_sq (c (x k))]
    simp only [h1]
    simpa [hξ] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.norm.pow 2)
  have hinv : Tendsto (fun k => (time (c (x k)))⁻¹) atTop (𝓝 0) := by
    have := htime.sqrt
    simpa only [Real.sqrt_sq (inv_nonneg.2 (time_pos _).le), Real.sqrt_zero] using this
  have hdiff : Tendsto (fun k => klein (c (y k)) - klein (c (x k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => √(2 * cosh D * (time (c (x k)))⁻¹)) (fun k => ?_) ?_
    · rw [norm_sub_rev]
      refine Real.le_sqrt_of_sq_le ((norm_klein_sub_sq_le _ _).trans ?_)
      rw [← hc, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (time_pos _).le)
      have hk := hD k
      have : cosh (dist (x k) (y k)) ≤ cosh D := by
        rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]
        exact hk.trans (le_abs_self D)
      linarith
    · simpa using (hinv.const_mul (2 * cosh D)).sqrt
  simpa using hdiff.add hx

/-- The Busemann identity: an isometry moving a sequence that tends to `ξ` by bounded distances
multiplies the exponential of the Busemann function of `ξ` by a constant. -/
theorem busemann_comp_mul (h : X → X) (hh : Isometry h) {x : ℕ → X} {ξ : E} (hξ : ‖ξ‖ = 1)
    {D : ℝ} (hx : Tendsto (fun k => klein (c (x k))) atTop (𝓝 ξ))
    (hD : ∀ k, dist (x k) (h (x k)) ≤ D) {o : X} (ho : c o = 0) (z : X) :
    time (c (h z)) - ⟪c (h z), ξ⟫ =
      (time (c (h o)) - ⟪c (h o), ξ⟫) * (time (c z) - ⟪c z, ξ⟫) := by
  have hy := tendsto_klein_of_dist_le hc hξ hx hD
  have hexact : ∀ w k, (time (c (h w)) - ⟪c (h w), klein (c (h (x k)))⟫) * time (c (h (x k))) =
      (time (c w) - ⟪c w, klein (c (x k))⟫) * time (c (x k)) := fun w k => by
    have hne := (time_pos (c (x k))).ne'
    have hne' := (time_pos (c (h (x k)))).ne'
    have e1 := hc (h w) (h (x k))
    rw [hh.dist_eq, hc] at e1
    rw [klein, klein, real_inner_smul_right, real_inner_smul_right]
    field_simp
    linarith
  have hlim : ∀ w (u : ℕ → X), Tendsto (fun k => klein (c (u k))) atTop (𝓝 ξ) →
      Tendsto (fun k => time (c w) - ⟪c w, klein (c (u k))⟫) atTop
        (𝓝 (time (c w) - ⟪c w, ξ⟫)) := fun w u hu =>
    tendsto_const_nhds.sub (tendsto_const_nhds.inner hu)
  have hL := (hlim (h z) _ hy).mul (hlim o _ hx)
  have hR := (hlim (h o) _ hy).mul (hlim z _ hx)
  have heq : ∀ k,
      (time (c (h z)) - ⟪c (h z), klein (c (h (x k)))⟫) *
          (time (c o) - ⟪c o, klein (c (x k))⟫) =
        (time (c (h o)) - ⟪c (h o), klein (c (h (x k)))⟫) *
          (time (c z) - ⟪c z, klein (c (x k))⟫) := fun k => by
    refine mul_right_cancel₀ (mul_pos (time_pos (c (x k))) (time_pos (c (h (x k))))).ne' ?_
    linear_combination (time (c o) - ⟪c o, klein (c (x k))⟫) * time (c (x k)) * hexact z k -
      (time (c z) - ⟪c z, klein (c (x k))⟫) * time (c (x k)) * hexact o k
  have hLR := tendsto_nhds_unique (hL.congr heq) hR
  simpa [ho, time_zero] using hLR

/-- An isometry of hyperbolic space of dimension at least two, given in hyperboloid coordinates,
that moves for every boundary point some sequence tending to it by bounded distances fixes every
point. -/
theorem apply_eq_of_displacement_bddOn (hdim : ∀ ξ : E, ∃ η : E, ‖η‖ = 1 ∧ ⟪η, ξ⟫ = 0)
    (hcs : Function.Surjective c) (h : X → X) (hh : Isometry h) {o : X} (ho : c o = 0)
    (hbdd : ∀ ξ : E, ‖ξ‖ = 1 → ∃ (x : ℕ → X) (D : ℝ),
      Tendsto (fun k => klein (c (x k))) atTop (𝓝 ξ) ∧ ∀ k, dist (x k) (h (x k)) ≤ D)
    (z : X) : dist (h z) z = 0 := by
  set S := time (c (h o)) with hS
  set b : E := c (h o) with hb
  have hpair : ∀ ξ : E, ‖ξ‖ = 1 → ∀ w,
      time (c (h w)) = S * time (c w) + ⟪b, ξ⟫ * ⟪c w, ξ⟫ ∧
        ⟪c (h w), ξ⟫ = S * ⟪c w, ξ⟫ + ⟪b, ξ⟫ * time (c w) := by
    intro ξ hξ w
    obtain ⟨x, D, hx, hD⟩ := hbdd ξ hξ
    obtain ⟨x', D', hx', hD'⟩ := hbdd (-ξ) (by rwa [norm_neg])
    have e1 := busemann_comp_mul hc h hh hξ hx hD ho w
    have e2 := busemann_comp_mul hc h hh (by rwa [norm_neg]) hx' hD' ho w
    simp only [inner_neg_right] at e2
    constructor
    · linear_combination (e1 + e2) / 2
    · linear_combination (e2 - e1) / 2
  have hb0 : ∀ η : E, ‖η‖ = 1 → ⟪b, η⟫ = 0 := by
    intro η hη
    obtain ⟨ξ, hξ, hξη⟩ := hdim η
    obtain ⟨w, hw⟩ := hcs η
    have e1 := (hpair ξ hξ w).1
    have e2 := (hpair η hη w).1
    rw [hw, real_inner_comm ξ η, hξη] at e1
    rw [hw, real_inner_self_eq_norm_sq, hη] at e2
    linarith
  obtain ⟨η₀, hη₀, -⟩ := hdim 0
  have htime : ∀ w, time (c (h w)) = S * time (c w) := fun w => by
    simpa [hb0 η₀ hη₀] using (hpair η₀ hη₀ w).1
  have hvec : ∀ w, c (h w) = S • c w := fun w => by
    refine ext_inner_right ℝ fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : ‖(‖v‖⁻¹ • v : E)‖ = 1 := norm_smul_inv_norm hv
    have e := (hpair _ hn w).2
    rw [hb0 _ hn, real_inner_smul_right, real_inner_smul_right, zero_mul, add_zero] at e
    have hv' : ‖v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hv)
    rw [real_inner_smul_left]
    exact mul_left_cancel₀ hv' (by linarith)
  have hS1 : S = 1 := by
    rw [hS, hb, hvec o, ho, smul_zero, time_zero]
  have e1 : cosh (dist (h z) z) = 1 := by
    rw [hc, hvec, hS1, one_smul, real_inner_self_eq_norm_sq, ← sq, time_sq]
    ring
  by_contra hne
  exact absurd e1 (Real.one_lt_cosh.2 hne).ne'

/-- An isometry of hyperbolic space of dimension at least two that commutes with a set of
isometries for which the orbit of some point accumulates at every boundary point is the identity:
the centraliser in the isometry group of a group with full limit set is trivial. -/
theorem apply_eq_of_commute (hdim : ∀ ξ : E, ∃ η : E, ‖η‖ = 1 ∧ ⟪η, ξ⟫ = 0)
    (hcs : Function.Surjective c) (Γ : Set (X → X)) (hΓ : ∀ γ ∈ Γ, Isometry γ)
    (h : X → X) (hh : Isometry h) (hcomm : ∀ γ ∈ Γ, ∀ x, h (γ x) = γ (h x)) {o : X}
    (ho : c o = 0)
    (hlim : ∀ ξ : E, ‖ξ‖ = 1 → ∀ ε > 0, ∃ γ ∈ Γ, ‖klein (c (γ o)) - ξ‖ < ε)
    (z : X) : dist (h z) z = 0 := by
  refine apply_eq_of_displacement_bddOn hc hdim hcs h hh ho (fun ξ hξ => ?_) z
  have hk : ∀ k : ℕ, ∃ γ ∈ Γ, ‖klein (c (γ o)) - ξ‖ < 1 / ((k : ℝ) + 1) := fun k =>
    hlim ξ hξ _ (by positivity)
  choose γ hγ hγ' using hk
  refine ⟨fun k => γ k o, dist o (h o), ?_, fun k => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hγ' k).le) ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [hcomm _ (hγ k), (hΓ _ (hγ k)).dist_eq]

end Hyperbolic.HyperboloidCoord

end
