/-
Interior sup bounds for differential inequalities of Dirac type on balls.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Ball

/-!
# Interior sup bounds on balls

Let `D v = ∑ j, γ j (X j v)` be an operator of Dirac type with variable coefficients on a ball of
Euclidean four-space.  If `‖D v‖ ≤ B ‖v‖ + f`, then `v` is bounded on the ball of half the radius
by `f` and the integral of `‖v‖`.  If `‖D v‖ ≤ B (1 + ‖v‖ + ‖v‖ ^ 2)` and the integral of `‖v‖ ^ 4`
is small, then `v` is small there.  Both follow from the bound at the centre of a small ball about
the maximum of `‖v‖` times a power of the distance to the boundary.

## Main definitions and results

* `FurtherProofs.PropertyP.IsFieldBound c Λ X U`: bounds for the fields on a set `U`.
* `FurtherProofs.PropertyP.IsDiracSymbol.exists_norm_le_integral`: the linear inequality.
* `FurtherProofs.PropertyP.IsDiracSymbol.exists_norm_le_of_small`: the quadratic inequality.
-/

open MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

/-- The fields `X j` are of class `C¹`; on `U` they are a basis, bounded above and below by `c`, and
their derivatives are bounded by `Λ`. -/
structure IsFieldBound (c : ℝ) (Λ : ℝ≥0)
    (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (U : Set (EuclideanSpace ℝ (Fin 4))) : Prop where
  contDiff : ∀ j, ContDiff ℝ 1 (X j)
  norm_fderiv_le : ∀ j, ∀ x ∈ U, ‖fderiv ℝ (X j) x‖ ≤ Λ
  le_norm_sum : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin 4), c * ‖y‖ ≤ ‖∑ j, y j • X j x‖
  norm_sum_le : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin 4), ‖∑ j, y j • X j x‖ ≤ c⁻¹ * ‖y‖

/-- **The interior bound for the linear inequality.** -/
theorem IsDiracSymbol.exists_norm_le_integral (h : IsDiracSymbol γ) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (Λ : ℝ≥0) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4) → V) (a : EuclideanSpace ℝ (Fin 4)),
      IsFieldBound c Λ X (ball a R) → ContDiff ℝ 1 v → ∀ f : ℝ, 0 ≤ f →
      (∀ x ∈ ball a R, ‖∑ j, γ j (fderiv ℝ v x (X j x))‖ ≤ B * ‖v x‖ + f) →
      ∀ x ∈ closedBall a (R / 2), ‖v x‖ ≤ C * (f + ∫ y in ball a R, ‖v y‖) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_centre_le hc hc1 Λ
  set θ : ℝ := min (1 / 8) (1 / (4 * C * (B + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ8 : θ ≤ 1 / 8 := min_le_left _ _
  have hθC : 4 * C * (B + 1) * θ ≤ 1 := by
    have := min_le_right (1 / 8) (1 / (4 * C * (B + 1)))
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 this
  refine ⟨2 * C * (θ ^ 4)⁻¹ * ((R / 2) ^ 4)⁻¹, by positivity, fun X v a hX hv f hf hvf x hx => ?_⟩
  set J : ℝ := ∫ y in ball a R, ‖v y‖
  have hvi : IntegrableOn (fun y => ‖v y‖) (ball a R) :=
    (hv.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall a R)).mono_set
      ball_subset_closedBall
  have hJ : 0 ≤ J := integral_nonneg fun y => norm_nonneg _
  let ψ (y : EuclideanSpace ℝ (Fin 4)) : ℝ := (R - ‖y - a‖) ^ 4 * ‖v y‖
  have hψ : Continuous ψ := by
    have := hv.continuous
    fun_prop
  obtain ⟨x', hx', hmax⟩ := (isCompact_closedBall a R).exists_isMaxOn
    ⟨a, mem_closedBall_self hR.le⟩ hψ.continuousOn
  have hmain : ψ x' ≤ 2 * C * (θ ^ 4)⁻¹ * (f + J) := by
    set d : ℝ := R - ‖x' - a‖
    have hd0 : 0 ≤ d := by
      rw [mem_closedBall_iff_norm] at hx'
      linarith
    rcases hd0.eq_or_lt with hd | hd
    · show d ^ 4 * ‖v x'‖ ≤ _
      rw [← hd]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    have hdR : d ≤ R := by
      have := norm_nonneg (x' - a)
      linarith
    have hr : 0 < θ * d := by positivity
    have hr1 : θ * d ≤ 1 := by nlinarith
    have hdist : ∀ y ∈ ball x' (θ * d), 7 / 8 * d ≤ R - ‖y - a‖ := fun y hy => by
      rw [mem_ball_iff_norm] at hy
      have h1 : ‖y - a‖ ≤ ‖y - x'‖ + ‖x' - a‖ := by
        rw [← sub_add_sub_cancel y x' a]
        exact norm_add_le _ _
      have h2 : θ * d ≤ 1 / 8 * d := by gcongr
      show 7 / 8 * (R - ‖x' - a‖) ≤ _
      have h3 : d = R - ‖x' - a‖ := rfl
      linarith
    have hsub : ball x' (θ * d) ⊆ ball a R := fun y hy => by
      rw [mem_ball_iff_norm]
      have := hdist y hy
      linarith
    have hx'a : x' ∈ ball a R := hsub (mem_ball_self hr)
    have hm : ∀ y ∈ ball x' (θ * d), ‖v y‖ ≤ 2 * ‖v x'‖ := fun y hy => by
      have h1 : (R - ‖y - a‖) ^ 4 * ‖v y‖ ≤ d ^ 4 * ‖v x'‖ :=
        hmax (ball_subset_closedBall (hsub hy))
      have h2 : (7 / 8 * d) ^ 4 * ‖v y‖ ≤ d ^ 4 * ‖v x'‖ :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hdist y hy) 4)
          (norm_nonneg _)).trans h1
      have h3 : (7 / 8 : ℝ) ^ 4 * ‖v y‖ ≤ ‖v x'‖ := by
        rw [mul_pow, mul_right_comm, mul_comm] at h2
        exact le_of_mul_le_mul_left h2 (by positivity)
      have h4 := norm_nonneg (v y)
      norm_num at h3
      linarith
    have key := hC X v x' (θ * d) hr hr1 hX.contDiff hv
      (fun j y hy => hX.norm_fderiv_le j y (hsub hy))
      (fun y => ⟨hX.le_norm_sum x' hx'a y, hX.norm_sum_le x' hx'a y⟩) (2 * ‖v x'‖)
      (B * (2 * ‖v x'‖) + f) (by positivity) (by positivity) hm fun y hy =>
        (hvf y (hsub hy)).trans (by have := hm y hy; gcongr)
    have hJ' : ∫ y in ball x' (θ * d), ‖v y‖ ≤ J :=
      setIntegral_mono_set hvi (ae_of_all _ fun y => norm_nonneg _) (LE.le.eventuallyLE hsub)
    have h1 : C * (θ * d * (B * (2 * ‖v x'‖) + 2 * ‖v x'‖)) ≤ 1 / 2 * ‖v x'‖ := by
      have h2 : C * (θ * d * (B * (2 * ‖v x'‖) + 2 * ‖v x'‖)) =
          4 * C * (B + 1) * θ * (d * ‖v x'‖) / 2 := by ring
      have h3 : d * ‖v x'‖ ≤ ‖v x'‖ := mul_le_of_le_one_left (norm_nonneg _) (hdR.trans hR1)
      have h4 : 4 * C * (B + 1) * θ * (d * ‖v x'‖) ≤ 1 * ‖v x'‖ :=
        mul_le_mul hθC h3 (by positivity) zero_le_one
      rw [h2]
      linarith
    have h5 : ‖v x'‖ ≤ 2 * C * (θ * d * f + ((θ * d) ^ 4)⁻¹ * J) := by
      have h6 : C * (((θ * d) ^ 4)⁻¹ * ∫ y in ball x' (θ * d), ‖v y‖) ≤
          C * (((θ * d) ^ 4)⁻¹ * J) := by gcongr
      have h7 : C * (θ * d * (B * (2 * ‖v x'‖) + f + 2 * ‖v x'‖) +
          ((θ * d) ^ 4)⁻¹ * ∫ y in ball x' (θ * d), ‖v y‖) =
          C * (θ * d * (B * (2 * ‖v x'‖) + 2 * ‖v x'‖)) + C * (θ * d * f) +
            C * (((θ * d) ^ 4)⁻¹ * ∫ y in ball x' (θ * d), ‖v y‖) := by ring
      rw [h7] at key
      linarith
    show d ^ 4 * ‖v x'‖ ≤ _
    have h8 : d ^ 4 * (2 * C * (θ * d * f + ((θ * d) ^ 4)⁻¹ * J)) =
        2 * C * (d ^ 4 * (θ * d) * f + (θ ^ 4)⁻¹ * J) := by
      field_simp
    have h9 : d ^ 4 * (θ * d) ≤ (θ ^ 4)⁻¹ := by
      have h10 : d ^ 4 ≤ 1 := pow_le_one₀ hd.le (hdR.trans hR1)
      have h11 : 1 ≤ (θ ^ 4)⁻¹ :=
        (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hθ.le (by linarith))
      nlinarith [mul_le_mul h10 hr1 hr.le zero_le_one]
    calc d ^ 4 * ‖v x'‖ ≤ d ^ 4 * (2 * C * (θ * d * f + ((θ * d) ^ 4)⁻¹ * J)) := by gcongr
      _ = 2 * C * (d ^ 4 * (θ * d) * f + (θ ^ 4)⁻¹ * J) := h8
      _ ≤ 2 * C * ((θ ^ 4)⁻¹ * f + (θ ^ 4)⁻¹ * J) := by gcongr
      _ = 2 * C * (θ ^ 4)⁻¹ * (f + J) := by ring
  have h1 : (R / 2) ^ 4 * ‖v x‖ ≤ ψ x := by
    rw [mem_closedBall_iff_norm] at hx
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (norm_nonneg _)
    linarith
  have h2 : ψ x ≤ ψ x' := hmax (closedBall_subset_closedBall (by linarith) hx)
  have h3 := (h1.trans h2).trans hmain
  rw [mul_right_comm, mul_comm _ ((R / 2) ^ 4)⁻¹, le_inv_mul_iff₀ (by positivity)]
  exact h3

private theorem div_mul_quadratic_le {B δ q κ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hq : δ / 2 < q)
    (hκ : 0 ≤ κ) : κ / q * (B * (1 + 2 * q + (2 * q) ^ 2) + 2 * q) ≤
      κ * (4 * B / δ ^ 2 + 4 * (B + 1) / δ + 4 * B) * q := by
  have hq0 : 0 < q := (half_pos hδ).trans hq
  have h1 : κ / q * (B * (1 + 2 * q + (2 * q) ^ 2) + 2 * q) =
      κ * (B / q + 2 * (B + 1) + 4 * B * q) := by
    field_simp
    ring
  have h2 : 2 * (B + 1) ≤ 4 * (B + 1) / δ * q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  have h3 : B / q ≤ 4 * B / δ ^ 2 * q := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hq0 (by positivity)]
    nlinarith [mul_le_mul hq.le hq.le (by positivity) hq0.le]
  rw [h1, mul_assoc κ]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  linarith

/-- **Functions with a small integral of the fourth power.**  If the value at the centre of each
small ball is bounded by a small multiple of the supremum, by a quadratic term and by the mean, then
the function is small on the ball of half the radius. -/
theorem exists_norm_le_of_centre {F : Type*} [NormedAddCommGroup F] {C : ℝ} (hC0 : 0 < C) {R : ℝ}
    (hR : 0 < R) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ} (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v : EuclideanSpace ℝ (Fin 4) → F) (a : EuclideanSpace ℝ (Fin 4)),
      Continuous v → (∀ x r m, 0 < r → r ≤ ρ → ball x r ⊆ ball a R → 0 ≤ m →
        (∀ y ∈ ball x r, ‖v y‖ ≤ m) → ‖v x‖ ≤ m / 8 +
          C * (r * (B * (1 + m + m ^ 2) + m) + (r ^ 4)⁻¹ * ∫ y in ball x r, ‖v y‖)) →
      ∫ y in ball a R, ‖v y‖ ^ 4 ≤ ε → ∀ x ∈ closedBall a (R / 2), ‖v x‖ ≤ δ := by
  set b : ℝ := 4 * B / δ ^ 2 + 4 * (B + 1) / δ + 4 * B
  have hb : 0 < b := by positivity
  set ω₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hω : 0 < ω₁ := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set κ : ℝ := min (min (R * δ / 8) (ρ * δ / 2)) (1 / (4 * C * b))
  have hκ : 0 < κ := by positivity
  have hκR : κ ≤ R * δ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hκρ : κ ≤ ρ * δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκC : C * (κ * b) ≤ 1 / 4 := by
    have h1 : κ ≤ 1 / (4 * C * b) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set τ : ℝ := 1 / (8 * C * ω₁)
  have hτ : 0 < τ := by positivity
  have hτC : C * (ω₁ * τ) = 1 / 8 := by
    simp only [τ]
    field_simp
  set ε : ℝ := τ ^ 3 * κ ^ 4 / (8 * C)
  have hε : 0 < ε := by positivity
  have hεC : C * ((τ ^ 3)⁻¹ * (κ ^ 4)⁻¹ * ε) = 1 / 8 := by
    simp only [ε]
    field_simp
  refine ⟨ε, hε, fun v a hv hC hv4 x hx => ?_⟩
  by_contra hx1
  rw [not_le] at hx1
  have hvi : IntegrableOn (fun y => ‖v y‖ ^ 4) (ball a R) :=
    ((hv.norm.pow 4).continuousOn.integrableOn_compact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  let ψ (y : EuclideanSpace ℝ (Fin 4)) : ℝ := (R - ‖y - a‖) * ‖v y‖
  have hψ : Continuous ψ := by fun_prop
  obtain ⟨x', hx', hmax⟩ := (isCompact_closedBall a R).exists_isMaxOn
    ⟨a, mem_closedBall_self hR.le⟩ hψ.continuousOn
  set d : ℝ := R - ‖x' - a‖
  set q : ℝ := ‖v x'‖
  have hdq : R * δ / 2 < d * q := by
    have h1 : R / 2 * ‖v x‖ ≤ ψ x := by
      rw [mem_closedBall_iff_norm] at hx
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      linarith
    have h2 : ψ x ≤ ψ x' := hmax (closedBall_subset_closedBall (by linarith) hx)
    have h3 : ψ x' = d * q := rfl
    nlinarith
  have hd0 : 0 ≤ d := by
    rw [mem_closedBall_iff_norm] at hx'
    linarith
  have hq0 : 0 ≤ q := norm_nonneg _
  have hRδ : 0 < R * δ := by positivity
  have hd : 0 < d := hd0.lt_of_ne fun h0 => by
    rw [← h0, zero_mul] at hdq
    linarith
  have hdR : d ≤ R := by
    have := norm_nonneg (x' - a)
    linarith
  have hq : δ / 2 < q := by
    have h1 : R * (δ / 2) < R * q := by nlinarith
    exact lt_of_mul_lt_mul_left h1 hR.le
  have hqpos : 0 < q := by linarith
  set r : ℝ := κ / q
  have hr : 0 < r := by positivity
  have hrd : r ≤ 1 / 4 * d := by
    rw [div_le_iff₀ hqpos]
    nlinarith
  have hrρ : r ≤ ρ := by
    rw [div_le_iff₀ hqpos]
    nlinarith
  have hdist : ∀ y ∈ ball x' r, 3 / 4 * d ≤ R - ‖y - a‖ := fun y hy => by
    rw [mem_ball_iff_norm] at hy
    have h1 : ‖y - a‖ ≤ ‖y - x'‖ + ‖x' - a‖ := by
      rw [← sub_add_sub_cancel y x' a]
      exact norm_add_le _ _
    show 3 / 4 * (R - ‖x' - a‖) ≤ _
    have h3 : d = R - ‖x' - a‖ := rfl
    linarith
  have hsub : ball x' r ⊆ ball a R := fun y hy => by
    rw [mem_ball_iff_norm]
    have := hdist y hy
    linarith
  have hm : ∀ y ∈ ball x' r, ‖v y‖ ≤ 2 * q := fun y hy => by
    have h1 : (R - ‖y - a‖) * ‖v y‖ ≤ d * q := hmax (ball_subset_closedBall (hsub hy))
    have h2 : 3 / 4 * d * ‖v y‖ ≤ d * q :=
      (mul_le_mul_of_nonneg_right (hdist y hy) (norm_nonneg _)).trans h1
    have h3 : 3 / 4 * ‖v y‖ ≤ q := by
      rw [mul_right_comm, mul_comm] at h2
      exact le_of_mul_le_mul_left h2 hd
    have h4 := norm_nonneg (v y)
    linarith
  have key := hC x' r (2 * q) hr hrρ hsub (by positivity) hm
  have hint : ∫ y in ball x' r, ‖v y‖ ≤ τ * q * (r ^ 4 * ω₁) + ((τ * q) ^ 3)⁻¹ * ε := by
    have ht : 0 < τ * q := by positivity
    have h1 : ∀ y, ‖v y‖ ≤ τ * q + ((τ * q) ^ 3)⁻¹ * ‖v y‖ ^ 4 := fun y => by
      rcases le_total ‖v y‖ (τ * q) with h2 | h2
      · have : 0 ≤ ((τ * q) ^ 3)⁻¹ * ‖v y‖ ^ 4 := by positivity
        linarith
      · have h3 : ‖v y‖ ≤ ((τ * q) ^ 3)⁻¹ * ‖v y‖ ^ 4 := by
          rw [le_inv_mul_iff₀ (by positivity)]
          calc (τ * q) ^ 3 * ‖v y‖ ≤ ‖v y‖ ^ 3 * ‖v y‖ := by gcongr
            _ = ‖v y‖ ^ 4 := by ring
        linarith
    have h4 : IntegrableOn (fun y => ((τ * q) ^ 3)⁻¹ * ‖v y‖ ^ 4) (ball x' r) :=
      (hvi.mono_set hsub).const_mul _
    have h5 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 4) => τ * q) (ball x' r) :=
      integrableOn_const measure_ball_lt_top.ne
    have h9 : IntegrableOn (fun y => τ * q + ((τ * q) ^ 3)⁻¹ * ‖v y‖ ^ 4) (ball x' r) := h5.add h4
    have h6 : volume.real (ball x' r) = r ^ 4 * ω₁ := by
      have h7 := Measure.addHaar_ball_mul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 4)))
        x' hr 1
      rw [mul_one, finrank_euclideanSpace_fin] at h7
      rw [Measure.real, h7, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    calc ∫ y in ball x' r, ‖v y‖ ≤ ∫ y in ball x' r, (τ * q + ((τ * q) ^ 3)⁻¹ * ‖v y‖ ^ 4) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) h9 (ae_of_all _ h1)
      _ = τ * q * (r ^ 4 * ω₁) + ((τ * q) ^ 3)⁻¹ * ∫ y in ball x' r, ‖v y‖ ^ 4 := by
          rw [integral_add h5 h4, setIntegral_const, h6, smul_eq_mul, integral_const_mul,
            mul_comm (r ^ 4 * ω₁)]
      _ ≤ τ * q * (r ^ 4 * ω₁) + ((τ * q) ^ 3)⁻¹ * ε := by
          have h8 : ∫ y in ball x' r, ‖v y‖ ^ 4 ≤ ε :=
            (setIntegral_mono_set hvi (ae_of_all _ fun y => by positivity)
              (LE.le.eventuallyLE hsub)).trans hv4
          gcongr
  have h1 : r * (B * (1 + 2 * q + (2 * q) ^ 2) + 2 * q) ≤ κ * b * q :=
    div_mul_quadratic_le hB hδ hq hκ.le
  have h4 : (r ^ 4)⁻¹ * (τ * q * (r ^ 4 * ω₁) + ((τ * q) ^ 3)⁻¹ * ε) =
      (ω₁ * τ + (τ ^ 3)⁻¹ * (κ ^ 4)⁻¹ * ε) * q := by
    simp only [r]
    field_simp
  have h5 : (r ^ 4)⁻¹ * ∫ y in ball x' r, ‖v y‖ ≤
      (ω₁ * τ + (τ ^ 3)⁻¹ * (κ ^ 4)⁻¹ * ε) * q := by
    rw [← h4]
    gcongr
  have h6 : q ≤ 2 * q / 8 + C * (κ * b * q + (ω₁ * τ + (τ ^ 3)⁻¹ * (κ ^ 4)⁻¹ * ε) * q) :=
    key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h1 h5) hC0.le))
  have h7 : C * (κ * b * q + (ω₁ * τ + (τ ^ 3)⁻¹ * (κ ^ 4)⁻¹ * ε) * q) =
      (C * (κ * b) + C * (ω₁ * τ) + C * ((τ ^ 3)⁻¹ * (κ ^ 4)⁻¹ * ε)) * q := by ring
  rw [h7, hτC, hεC] at h6
  nlinarith

/-- **The interior bound for the quadratic inequality.** -/
theorem IsDiracSymbol.exists_norm_le_of_small (h : IsDiracSymbol γ) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (Λ : ℝ≥0) {R : ℝ} (hR : 0 < R) {B : ℝ} (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4) → V) (a : EuclideanSpace ℝ (Fin 4)),
      IsFieldBound c Λ X (ball a R) → ContDiff ℝ 1 v →
      (∀ x ∈ ball a R, ‖∑ j, γ j (fderiv ℝ v x (X j x))‖ ≤ B * (1 + ‖v x‖ + ‖v x‖ ^ 2)) →
      ∫ y in ball a R, ‖v y‖ ^ 4 ≤ ε → ∀ x ∈ closedBall a (R / 2), ‖v x‖ ≤ δ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_centre_le hc hc1 Λ
  obtain ⟨ε, hε, H⟩ := exists_norm_le_of_centre (F := V) hC0 hR one_pos hB hδ
  refine ⟨ε, hε, fun X v a hX hv hvf => H v a hv.continuous fun x r m hr hr1 hsub hm hvm => ?_⟩
  have hx := hsub (mem_ball_self hr)
  have key := hC X v x r hr hr1 hX.contDiff hv (fun j y hy => hX.norm_fderiv_le j y (hsub hy))
    (fun y => ⟨hX.le_norm_sum x hx y, hX.norm_sum_le x hx y⟩) m
    (B * (1 + m + m ^ 2)) hm (by positivity) hvm fun y hy =>
      (hvf y (hsub hy)).trans (by have := hvm y hy; gcongr)
  exact key.trans (le_add_of_nonneg_left (by positivity))

end FurtherProofs.PropertyP
