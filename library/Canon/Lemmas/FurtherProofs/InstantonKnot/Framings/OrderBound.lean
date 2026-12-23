/-
Solutions of evolution equations are bounded in every order by their square means.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Solutions near a time in every order

Let `x' = T x - K(t) x + f` with a solvable operator `T` and terms `K` which are bounded in every
order.  Then the norm of `x` of order `n` at a time is bounded by the norms of `x` of order zero and
of `f` of order `n` at the times near by.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_embed_le_of_solvesPath`
-/

open Set Module UniformSpace MeasureTheory
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

section Step

private theorem sq_le_add {θ p t κ α β γ u v : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hp : 0 ≤ p)
    (ht : |t| ≤ 1) (hκ : 0 ≤ κ) (hu : |u| ≤ β * α) (hv : |v| ≤ β * γ) :
    (θ * p * β) ^ 2 ≤ 2 * (p * γ) ^ 2 + 8 * κ ^ 2 * (p * α) ^ 2 +
      (-4 * κ * t * (θ * p * p) * u + (θ * p) ^ 2 * (2 * (β ^ 2 + v))) := by
  have h1 : t * u ≤ β * α := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg u) ht).trans hu)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * κ * (θ * p * p))
  have h3 := mul_le_mul_of_nonneg_left (neg_le.1 (abs_le.1 hv).1)
    (by positivity : 0 ≤ 2 * (θ * p) ^ 2)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_one₀ hθ' hθ hθ') (by positivity : 0 ≤ (p * γ) ^ 2)
  nlinarith [sq_nonneg (θ * p * β - 4 * κ * (p * α)), sq_nonneg (θ * p * β - 2 * (θ * p * γ))]

private theorem add_le_sq {θ p t κ α β γ v : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ht : |t| ≤ 1)
    (hκ : 0 ≤ κ) (hv : v ≤ α * (β + γ)) :
    -4 * κ * t * (θ * p * p) * α ^ 2 + (θ * p) ^ 2 * (2 * v) ≤
      (4 * κ + 2) * (p * α) ^ 2 + (θ * p * β) ^ 2 + (p * γ) ^ 2 := by
  have h1 : -t * θ ≤ 1 := by nlinarith [abs_le.1 ht]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * κ * (p * α) ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * (θ * p) ^ 2)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_one₀ hθ' hθ hθ')
    (by positivity : 0 ≤ (p * α) ^ 2 + (p * γ) ^ 2)
  have h5 := mul_le_mul_of_nonneg_right (mul_le_one₀ hθ' hθ hθ') (by positivity : 0 ≤ (p * α) ^ 2)
  nlinarith [sq_nonneg (θ * p * α - θ * p * β), sq_nonneg (θ * p * α - θ * p * γ)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b g : ℝ → H} (k : ℕ)

/-- The derivative of the weights. -/
private theorem hasDerivAt_weight (t : ℝ) : HasDerivAt (fun t : ℝ => ((1 - t ^ 2) ^ (k + 1)) ^ 2)
    (-4 * (k + 1) * t * ((1 - t ^ 2) * (1 - t ^ 2) ^ k * (1 - t ^ 2) ^ k)) t := by
  have h : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_sub 1
  refine ((h.pow (k + 1)).pow 2).congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  ring

/-- **The next order** has a weighted mean. -/
private theorem integral_next_le (ha : ∀ t, HasDerivAt a (b t + g t) t)
    (hb : ∀ t, HasDerivAt (fun s => ⟪b s, a s⟫) (2 * ⟪b t, b t + g t⟫) t) (hbc : Continuous b)
    (hg : Continuous g) : ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2) ^ (k + 1) * ‖b t‖) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (2 * ((1 - t ^ 2) ^ k * ‖g t‖) ^ 2 +
        8 * (k + 1 : ℝ) ^ 2 * ((1 - t ^ 2) ^ k * ‖a t‖) ^ 2) := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 :=
    hf.intervalIntegrable _ _
  have h1 := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun t _ => (hasDerivAt_weight k t).mul (hb t)) (hi (by fun_prop))).trans (b := _) (c := 0)
      (by simp)
  rw [← add_zero (∫ t in (-1 : ℝ)..1, (2 * ((1 - t ^ 2) ^ k * ‖g t‖) ^ 2 + _)), ← h1,
    ← intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  refine intervalIntegral.integral_mono_on (by norm_num) (hi (by fun_prop)) (hi (by fun_prop))
    fun t ht => ?_
  have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [inner_add_right, real_inner_self_eq_norm_sq, pow_succ' (1 - t ^ 2) k]
  exact sq_le_add (κ := k + 1) h2 (by nlinarith) (pow_nonneg h2 k) (abs_le.2 ht) (by positivity)
    (abs_real_inner_le_norm (b t) (a t)) (abs_real_inner_le_norm (b t) (g t))

/-- **The size at a time** by weighted means. -/
private theorem norm_sq_le_integral_next (ha : ∀ t, HasDerivAt a (b t + g t) t)
    (hbc : Continuous b) (hg : Continuous g) : ‖a 0‖ ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, ((4 * (k + 1 : ℝ) + 2) * ((1 - t ^ 2) ^ k * ‖a t‖) ^ 2 +
        ((1 - t ^ 2) ^ (k + 1) * ‖b t‖) ^ 2 + ((1 - t ^ 2) ^ k * ‖g t‖) ^ 2) := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hi {f : ℝ → ℝ} (hf : Continuous f) (r s : ℝ) : IntervalIntegrable f volume r s :=
    hf.intervalIntegrable _ _
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 0)
    (fun t _ => (hasDerivAt_weight k t).mul (ha t).norm_sq) (hi (by fun_prop) _ _)
  have h2 : ‖a 0‖ ^ 2 = _ := (by simp : ‖a 0‖ ^ 2 = _).trans h1.symm
  rw [h2]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (c := -1) (d := 1) le_rfl
    (by norm_num) zero_le_one (ae_of_all _ fun t => by positivity) (hi (by fun_prop) _ _))
  refine intervalIntegral.integral_mono_on (by norm_num) (hi (by fun_prop) _ _)
    (hi (by fun_prop) _ _) fun t ht => ?_
  have h3 : |t| ≤ 1 := abs_le.2 ⟨ht.1, ht.2.trans zero_le_one⟩
  have h4 : 0 ≤ 1 - t ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one t).2 h3)
  rw [pow_succ' (1 - t ^ 2) k]
  exact add_le_sq (κ := k + 1) h4 (sub_le_self 1 (sq_nonneg t)) h3 (by positivity)
    ((real_inner_le_norm (a t) (b t + g t)).trans
      (mul_le_mul_of_nonneg_left (norm_add_le (b t) (g t)) (norm_nonneg (a t))))

end Step

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {n : ℕ} {M m : ℝ} {K : ℝ → End ℝ S} {x f : ℝ → S}

variable (hT n M m K x f) in
/-- A solution with terms and right hand side bounded up to the order `n` near the time zero. -/
private structure IsNearZero : Prop where
  norm_term_le {j : ℕ} (hj : j ≤ n) (s : ℝ) (v : S) :
    ‖hT.embed j (K s v)‖ ≤ M * ‖hT.embed j v‖
  contDiff (j : ℕ) : ContDiff ℝ ∞ fun s => hT.embed j (x s)
  solves : SolvesPath T K f x
  norm_le {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : ‖x s‖ ≤ m ∧ ‖hT.embed n (f s)‖ ≤ m

/-- The derivatives in every order. -/
private theorem IsNearZero.exists_derivative (h : IsNearZero hT n M m K x f)
    (hc : HasSmoothCore hT) {j : ℕ} (hj : j ≤ n) : ∃ g : ℝ → Completion S, Continuous g ∧
      (∀ t, HasDerivAt (fun s => hT.embed j (x s)) (hT.embed (j + 1) (x t) + g t) t) ∧
      (∀ t, HasDerivAt (fun s => ⟪hT.embed (j + 1) (x s), hT.embed j (x s)⟫)
        (2 * ⟪hT.embed (j + 1) (x t), hT.embed (j + 1) (x t) + g t⟫) t) ∧
      ∀ t, ‖g t‖ ≤ ‖hT.embed j (f t)‖ + (M + |hT.shiftConst|) * ‖hT.embed j (x t)‖ := by
  obtain ⟨q, hq⟩ := exists_derivative_of_contDiff hc h.contDiff
  have hqf (t : ℝ) : q t = f t + T (x t) - K t (x t) :=
    Completion.coe_injective S ((hq 0 t).unique (h.solves t))
  refine ⟨fun t => hT.embed j (q t) - hT.embed (j + 1) (x t), ?_, fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  · refine Continuous.sub ?_ (h.contDiff (j + 1)).continuous
    rw [← show deriv (fun s => hT.embed j (x s)) = fun t => hT.embed j (q t) from
      funext fun t => (hq j t).deriv]
    exact (h.contDiff j).continuous_deriv (by simp)
  · rw [add_sub_cancel]
    exact hq j t
  · rw [add_sub_cancel]
    refine ((hq (j + 1) t).inner ℝ (hq j t)).congr_deriv ?_
    have h1 : ⟪hT.embed (j + 1) (q t), hT.embed j (x t)⟫ =
        ⟪hT.embed (j + 1) (x t), hT.embed j (q t)⟫ := by
      simp only [SolvableOperator.embed_apply, Completion.inner_coe, pow_succ',
        LinearEquiv.mul_apply]
      rw [SolvableOperator.inner_shiftEquiv, real_inner_comm]
    rw [h1, two_mul]
  · have h1 : hT.embed j (q t) - hT.embed (j + 1) (x t) = hT.embed j (f t) -
        hT.embed j (K t (x t)) + hT.shiftConst • hT.embed j (x t) := by
      rw [hqf, hT.embed_succ_eq, map_sub, map_add]
      abel
    show ‖hT.embed j (q t) - hT.embed (j + 1) (x t)‖ ≤ _
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, add_assoc, add_mul]
    exact add_le_add le_rfl (add_le_add (h.norm_term_le hj t (x t)) le_rfl)

/-- The right hand side in a weighted mean. -/
private theorem IsNearZero.sq_le (h : IsNearZero hT n M m K x f) {j : ℕ} {P N t : ℝ} (hP : 0 ≤ P)
    (hP' : ∀ v, ‖hT.embed j v‖ ≤ P * ‖hT.embed n v‖) (ht : t ∈ Icc (-1 : ℝ) 1) {y : Completion S}
    (hy : ‖y‖ ≤ ‖hT.embed j (f t)‖ + N * ‖hT.embed j (x t)‖) : ((1 - t ^ 2) ^ j * ‖y‖) ^ 2 ≤
      2 * (P * m) ^ 2 + 2 * N ^ 2 * ((1 - t ^ 2) ^ j * ‖hT.embed j (x t)‖) ^ 2 := by
  have h0 : 0 ≤ 1 - t ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht))
  have h1 : (1 - t ^ 2) ^ j ≤ 1 := pow_le_one₀ h0 (sub_le_self 1 (sq_nonneg t))
  have h2 : 0 ≤ (1 - t ^ 2) ^ j := pow_nonneg h0 j
  have h3 := (hP' (f t)).trans (mul_le_mul_of_nonneg_left (h.norm_le ht).2 hP)
  have h4 : 0 ≤ P * m := (norm_nonneg _).trans h3
  have h5 : (1 - t ^ 2) ^ j * ‖y‖ ≤ P * m + N * ((1 - t ^ 2) ^ j * ‖hT.embed j (x t)‖) := by
    refine (mul_le_mul_of_nonneg_left (hy.trans (add_le_add_left h3 _)) h2).trans ?_
    rw [mul_add, mul_left_comm _ N]
    exact add_le_add (mul_le_of_le_one_left h4 h1) le_rfl
  refine (pow_le_pow_left₀ (mul_nonneg h2 (norm_nonneg y)) h5 2).trans ?_
  nlinarith [sq_nonneg (P * m - N * ((1 - t ^ 2) ^ j * ‖hT.embed j (x t)‖))]

/-- Weighted means in every order. -/
private theorem exists_integral_le (hc : HasSmoothCore hT) (M : ℝ) (n : ℕ) {j : ℕ}
    (hj : j ≤ n + 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {m K x f}, IsNearZero hT n M m K x f →
      ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2) ^ j * ‖hT.embed j (x t)‖) ^ 2 ≤ C * m ^ 2 := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 :=
    hf.intervalIntegrable _ _
  induction j with
  | zero =>
    refine ⟨2, zero_le_two, fun {m K x f} h => ?_⟩
    have h0 := (h.contDiff 0).continuous
    refine (intervalIntegral.integral_mono_on (g := fun _ => m ^ 2) (by norm_num) (hi (by fun_prop))
      (hi (by fun_prop)) fun t ht => ?_).trans (by simp; norm_num)
    rw [pow_zero, one_mul, hT.embed_zero, Completion.norm_coe]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le ht).1 2
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih (by omega)
    obtain ⟨P, hP, h'⟩ := hT.exists_norm_pow_le (show j ≤ n by omega)
    simp only [← hT.norm_embed] at h'
    set N := M + |hT.shiftConst|
    refine ⟨8 * P ^ 2 + (4 * N ^ 2 + 8 * (j + 1) ^ 2) * C, by positivity, fun {m K x f} hx => ?_⟩
    have h0 := (hx.contDiff j).continuous
    obtain ⟨g, hg, h1, h2, h3⟩ := hx.exists_derivative hc (show j ≤ n by omega)
    refine (integral_next_le j h1 h2 (hx.contDiff _).continuous hg).trans
      ((intervalIntegral.integral_mono_on (g := fun t => 4 * P ^ 2 * m ^ 2 +
        (4 * N ^ 2 + 8 * (j + 1) ^ 2) * ((1 - t ^ 2) ^ j * ‖hT.embed j (x t)‖) ^ 2) (by norm_num)
          (hi (by fun_prop)) (hi (by fun_prop)) fun t ht => ?_).trans ?_)
    · linarith [hx.sq_le hP h' ht (h3 t)]
    · rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul (_ + _), smul_eq_mul]
      have h4 := mul_le_mul_of_nonneg_left (h hx)
        (by positivity : 0 ≤ 4 * N ^ 2 + 8 * (j + 1 : ℝ) ^ 2)
      linarith

/-- The bound at the time zero. -/
private theorem exists_norm_embed_zero_le (hc : HasSmoothCore hT) (M : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m K x f}, IsNearZero hT n M m K x f → ‖hT.embed n (x 0)‖ ≤ C * m := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 :=
    hf.intervalIntegrable _ _
  obtain ⟨C, hC, h⟩ := exists_integral_le hc M n n.le_succ
  obtain ⟨C', hC', h'⟩ := exists_integral_le hc M n le_rfl
  set N := M + |hT.shiftConst|
  have hD : 0 ≤ 4 + C' + (4 * (n + 1) + 2 + 2 * N ^ 2) * C := by positivity
  refine ⟨√(4 + C' + (4 * (n + 1) + 2 + 2 * N ^ 2) * C), Real.sqrt_nonneg _, fun {m K x f} hx => ?_⟩
  have hm : 0 ≤ m := (norm_nonneg _).trans (hx.norm_le (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)).1
  have h0 := (hx.contDiff n).continuous
  have h0' := (hx.contDiff (n + 1)).continuous
  obtain ⟨g, hg, h1, -, h3⟩ := hx.exists_derivative hc le_rfl
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hD]
  refine (norm_sq_le_integral_next n h1 h0' hg).trans
    ((intervalIntegral.integral_mono_on (g := fun t => 2 * m ^ 2 +
      (((1 - t ^ 2) ^ (n + 1) * ‖hT.embed (n + 1) (x t)‖) ^ 2 + (4 * (n + 1) + 2 + 2 * N ^ 2) *
        ((1 - t ^ 2) ^ n * ‖hT.embed n (x t)‖) ^ 2)) (by norm_num) (hi (by fun_prop))
          (hi (by fun_prop)) fun t ht => ?_).trans ?_)
  · linarith [hx.sq_le zero_le_one (fun v => (one_mul _).ge) ht (h3 t)]
  · rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul (_ + _), smul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_left (h hx)
      (by positivity : 0 ≤ 4 * (n + 1 : ℝ) + 2 + 2 * N ^ 2)
    linarith [h' hx]

/-- **Solutions are bounded in every order** by their norms of order zero near by. -/
theorem exists_norm_embed_le_of_solvesPath (hc : HasSmoothCore hT) (M : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ → End ℝ S} {x f : ℝ → S} {t m : ℝ},
      (∀ j ≤ n, ∀ s v, ‖hT.embed j (K s v)‖ ≤ M * ‖hT.embed j v‖) →
      (∀ j, ContDiff ℝ ∞ fun s => hT.embed j (x s)) → SolvesPath T K f x →
      (∀ s, |s - t| ≤ 1 → ‖x s‖ ≤ m ∧ ‖hT.embed n (f s)‖ ≤ m) →
      ‖hT.embed n (x t)‖ ≤ C * m := by
  obtain ⟨C, hC, h⟩ := exists_norm_embed_zero_le hc M n
  refine ⟨C, hC, fun {K x f t m} hK hx hs hm => ?_⟩
  have h1 : IsNearZero hT n M m (fun s => K (s + t)) (fun s => x (s + t)) (fun s => f (s + t)) :=
    ⟨fun hj s => hK _ hj (s + t), fun j => (hx j).comp (contDiff_id.add contDiff_const),
      fun s => (hs (s + t)).comp_add_const s t,
      fun {s} hs => hm (s + t) (by rw [add_sub_cancel_right]; exact abs_le.2 hs)⟩
  simpa using h h1

end FurtherProofs.InstantonKnot
