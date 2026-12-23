import Canon.Lemmas.KnotResurgence.StokesUnique.Expansion

/-!
# Exponential sums whose coefficients have asymptotic expansions

A sum `∑ D_p e^{-ρ_p u} τ^{w_p} s_p(u)` on the ray `τ = e^{iθ} / u`, over a discrete set of
exponents `ρ_p`, determines its constants `D_p` as soon as the functions `s_p` have asymptotic
expansions at infinity and those that belong to one exponent have linearly independent expansions,
the powers of `τ` included.

## Main results

* `Resurgence.StokesUnique.eq_zero_of_hasSum`: if such a sum vanishes, so do its constants.
-/

open Complex Filter Set PowerSeries Asymptotics
open scoped Real Topology

noncomputable section

namespace Resurgence.StokesUnique

/-- The power `τ^w` at `τ = e^{iθ} / u`, with the argument `θ`. -/
def rayPow (θ : ℝ) (w : ℂ) (u : ℝ) : ℂ :=
  cexp (w * (θ * I - Real.log u))

variable {θ : ℝ} {w : ℂ}

/-- Powers of one base multiply. -/
theorem rayPow_add (θ : ℝ) (w w' : ℂ) (u : ℝ) :
    rayPow θ (w + w') u = rayPow θ w u * rayPow θ w' u := by
  rw [rayPow, rayPow, rayPow, ← exp_add, add_mul]

/-- Natural powers of `τ` are the ordinary ones. -/
theorem rayPow_add_natCast {u : ℝ} (hu : 0 < u) (n : ℕ) :
    rayPow θ (w + n) u = rayPow θ w u * (Circle.exp θ / u) ^ n := by
  have h : (Circle.exp θ / u : ℂ) = cexp (θ * I - Real.log u) := by
    rw [exp_sub, ← ofReal_exp, Real.exp_log hu, Circle.coe_exp]
  rw [rayPow_add, rayPow, rayPow, h, ← exp_nat_mul]

/-- A change of scale multiplies the power by a constant. -/
theorem rayPow_exp_mul {u : ℝ} (hu : 0 < u) (x : ℝ) :
    rayPow θ w (Real.exp x * u) = cexp (-(w * x)) * rayPow θ w u := by
  rw [rayPow, rayPow, ← exp_add, Real.log_mul (Real.exp_pos x).ne' hu.ne', Real.log_exp]
  congr 1
  push_cast
  ring

/-- The size of a power. -/
theorem isBigO_rayPow (θ : ℝ) (w : ℂ) : rayPow θ w =O[atTop] fun u : ℝ => u ^ (-w.re) := by
  refine .of_bound (Real.exp (-(w.im * θ))) ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [Real.norm_of_nonneg (by positivity), rayPow, norm_exp, Real.rpow_def_of_pos hu,
    ← Real.exp_add]
  refine (congrArg Real.exp ?_).le
  simp [mul_re]
  ring

/-- The larger the exponent, the smaller the power at infinity. -/
theorem isBigO_rpow_neg {a b : ℝ} (h : b ≤ a) :
    (fun u : ℝ => u ^ (-a)) =O[atTop] fun u : ℝ => u ^ (-b) := by
  refine .of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with u hu
  have : 0 < u := by linarith
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hu (neg_le_neg h)

/-- Powers with distinct exponents are independent up to higher order. -/
theorem eq_zero_of_isBigO_sum_rayPow {M : ℝ} {s : Finset ℂ} {a : ℂ → ℂ}
    (h : (fun u => ∑ e ∈ s, a e * rayPow θ e u) =O[atTop] fun u : ℝ => u ^ (-M)) :
    ∀ e ∈ s, e.re < M → a e = 0 := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | insert e₀ s he₀ ih =>
    have h1 : ∀ e ∈ s, e.re < M → a e = 0 := by
      -- a change of scale takes one power away
      have hd (e : ℂ) : HasDerivAt (fun x : ℝ => cexp (-(e * x))) (-e) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul e).fun_neg).cexp
      have h2 : ∀ᶠ x : ℝ in 𝓝[≠] 0, ∀ e ∈ s, cexp (-(e * x)) - cexp (-(e₀ * x)) ≠ 0 :=
        (Finset.eventually_all s).2 fun e he => ((hd e).sub (hd e₀)).eventually_ne (by
          rw [neg_sub_neg, sub_ne_zero]
          exact (ne_of_mem_of_not_mem he he₀).symm)
      obtain ⟨x, hx⟩ := h2.exists
      intro e he heM
      refine (mul_eq_zero.1 (ih (a := fun e => a e * (cexp (-(e * x)) - cexp (-(e₀ * x)))) ?_ e he
        heM)).resolve_right (hx e he)
      have h3 : (fun u : ℝ => (Real.exp x * u) ^ (-M)) =O[atTop] fun u : ℝ => u ^ (-M) :=
        (isBigO_const_mul_self (Real.exp x ^ (-M)) (fun u : ℝ => u ^ (-M)) _).congr' (by
          filter_upwards [eventually_ge_atTop 0] with u hu
          rw [Real.mul_rpow (Real.exp_pos x).le hu]) .rfl
      refine (((h.comp_tendsto (tendsto_id.const_mul_atTop (Real.exp_pos x))).trans h3).sub
        (h.const_mul_left (cexp (-(e₀ * x))))).congr' ?_ .rfl
      filter_upwards [eventually_gt_atTop 0] with u hu
      simp only [Function.comp_apply, id, Finset.sum_insert he₀, mul_add, Finset.mul_sum,
        rayPow_exp_mul hu]
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, mul_left_comm (a e₀), sub_self, zero_add]
      exact Finset.sum_congr rfl fun e _ => by ring
    intro e he heM
    rcases Finset.mem_insert.1 he with rfl | he
    swap
    · exact h1 e he heM
    have h2 : (fun u => ∑ x ∈ s, a x * rayPow θ x u) =O[atTop] fun u : ℝ => u ^ (-M) := by
      refine IsBigO.fun_sum fun x hx => ?_
      rcases lt_or_ge x.re M with h | h
      · simpa [h1 x hx h] using isBigO_zero (fun u : ℝ => u ^ (-M)) atTop
      · exact ((isBigO_rayPow θ x).trans (isBigO_rpow_neg h)).const_mul_left _
    refine tendsto_nhds_unique tendsto_const_nhds (((h.sub h2).mul (isBigO_rayPow θ (-e))).congr'
      (.of_forall fun u => ?_) ?_ |>.trans_tendsto (tendsto_rpow_neg_atTop (sub_pos.2 heM)))
    · beta_reduce
      rw [Finset.sum_insert he₀, add_sub_cancel_right, mul_assoc, rayPow, rayPow, ← exp_add,
        neg_mul, add_neg_cancel, exp_zero, mul_one]
    · filter_upwards [eventually_gt_atTop 0] with u hu
      rw [← Real.rpow_add hu, neg_re, neg_neg, neg_sub, neg_add_eq_sub]

/-- The **coefficients of `τ^w f(τ)`**, as a function of the exponent. -/
def powerCoeff (w : ℂ) (f : PowerSeries ℂ) : ℂ → ℂ :=
  Function.extend (fun n : ℕ => w + n) (fun n => coeff n f) 0

/-- The coefficient of an exponent as a finite sum. -/
theorem powerCoeff_apply {e : ℂ} {N : ℕ} (h : e.re < w.re + N) (f : PowerSeries ℂ) :
    powerCoeff w f e = ∑ n ∈ Finset.range N, if w + n = e then coeff n f else 0 := by
  by_cases he : ∃ n : ℕ, w + n = e
  · obtain ⟨n, rfl⟩ := he
    have hn : n < N := by simpa using h
    have hi : Function.Injective fun n : ℕ => w + n :=
      (add_right_injective w).comp Nat.cast_injective
    rw [powerCoeff, hi.extend_apply]
    simp [hn]
  · rw [powerCoeff, Function.extend_apply' _ _ _ he, Pi.zero_apply,
      Finset.sum_eq_zero fun n _ => if_neg fun hn => he ⟨n, hn⟩]

/-- Independent series with one power of `τ` have independent coefficients. -/
theorem linearIndependent_powerCoeff {ι : Type*} {f : ι → PowerSeries ℂ}
    (h : LinearIndependent ℂ f) (w : ℂ) : LinearIndependent ℂ fun i => powerCoeff w (f i) := by
  refine h.map' (Function.ExtendByZero.linearMap ℂ (fun n : ℕ => w + n) ∘ₗ
    LinearMap.pi fun n => coeff n) (LinearMap.ker_eq_bot.2 fun f g hfg => ext fun n => ?_)
  have hi : Function.Injective fun n : ℕ => w + n :=
    (add_right_injective w).comp Nat.cast_injective
  simpa [hi.extend_apply] using congrFun hfg (w + n)

/-- A combination of functions with powers of `τ` is small of every order only if the same
combination of their series vanishes. -/
theorem sum_powerCoeff_eq_zero {ι : Type*} {T : Finset ι} {c : ι → ℂ} {w : ι → ℂ}
    {f : ι → PowerSeries ℂ} {g : ι → ℝ → ℂ} (hg : ∀ i ∈ T, HasExpansion (Circle.exp θ) (g i) (f i))
    (h : ∀ M : ℝ, (fun u => ∑ i ∈ T, c i * (rayPow θ (w i) u * g i u)) =O[atTop]
      fun u : ℝ => u ^ (-M)) : ∑ i ∈ T, c i • powerCoeff (w i) (f i) = 0 := by
  classical
  funext e
  obtain ⟨M, hM⟩ := exists_gt e.re
  obtain ⟨N, hN⟩ := ((Finset.eventually_all T).2 fun i _ =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (M - (w i).re)).exists
  let x (p : ι × ℕ) : ℂ := w p.1 + p.2
  let s : Finset ℂ := insert e ((T ×ˢ Finset.range N).image x)
  have h1 : (fun u => ∑ y ∈ s, (∑ p ∈ T ×ˢ Finset.range N with x p = y, c p.1 * coeff p.2 (f p.1)) *
      rayPow θ y u) =O[atTop] fun u : ℝ => u ^ (-M) := by
    refine ((h M).sub (IsBigO.fun_sum fun i hi => (((isBigO_rayPow θ (w i)).mul (hg i hi N)).trans
      ((isBigO_rpow_neg (a := (w i).re + N) (by linarith [hN i hi])).congr' ?_ .rfl)).const_mul_left
        (c i))).congr' ?_ .rfl
    · filter_upwards [eventually_gt_atTop 0] with u hu
      rw [neg_add, Real.rpow_add hu, Real.rpow_neg hu.le N, Real.rpow_natCast, inv_pow]
    · filter_upwards [eventually_gt_atTop 0] with u hu
      have h2 := Finset.sum_fiberwise_of_maps_to (t := s) (fun p hp => Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem x hp)) fun p => c p.1 * coeff p.2 (f p.1) * rayPow θ (x p) u
      rw [Finset.sum_product, Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p hp => by
        rw [(Finset.mem_filter.1 hp).2]] at h2
      simp only [Finset.sum_mul]
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← mul_sub, sub_sub_cancel, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rayPow_add_natCast hu]
      ring
  have h2 := eq_zero_of_isBigO_sum_rayPow h1 e (Finset.mem_insert_self _ _) hM
  rw [Finset.sum_filter, Finset.sum_product] at h2
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h2
  rw [Pi.smul_apply, smul_eq_mul, powerCoeff_apply (by linarith [hN i hi]), Finset.mul_sum]
  simp only [x, mul_ite, mul_zero]

/-- Exponential sums whose coefficients have independent expansions, with powers of `τ`, vanish only
if they are `0`. -/
theorem eq_zero_of_hasSum {P J : Type*} [Finite J] {q : P → J} {ρ : P → ℝ}
    (hρ : ∀ M, {p | ρ p ≤ M}.Finite) {D : P → ℂ} {w : J → ℂ} {s : J → ℝ → ℂ} {f : J → PowerSeries ℂ}
    (hs : ∀ j, HasExpansion (Circle.exp θ) (s j) (f j))
    (hsum : ∀ᶠ u : ℝ in atTop,
      HasSum (fun p => D p * Real.exp (-(ρ p * u)) * (rayPow θ (w (q p)) u * s (q p) u)) 0)
    (hind : ∀ r, LinearIndepOn ℂ (fun p => powerCoeff (w (q p)) (f (q p))) {p | ρ p = r}) (p : P) :
    D p = 0 := by
  classical
  by_contra hp
  -- the smallest exponent
  obtain ⟨p₀, ⟨hp₀, h0⟩, hmin⟩ := exists_min_image ({x | ρ x ≤ ρ p} ∩ {x | D x ≠ 0}) ρ
    ((hρ _).inter_of_left _) ⟨p, le_refl (ρ p), hp⟩
  replace hmin (x : P) (hx : D x ≠ 0) : ρ p₀ ≤ ρ x :=
    (le_total (ρ x) (ρ p)).elim (fun h => hmin x ⟨h, hx⟩) fun h => le_trans hp₀ h
  -- the next one
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ x, D x ≠ 0 → ρ x ≠ ρ p₀ → ρ p₀ + δ ≤ ρ x := by
    obtain ⟨δ, hδ, h⟩ := exists_pos_le_of_finite (f := fun x => ρ x - ρ p₀)
      ((hρ (ρ p₀ + 1)).subset fun x (hx : ρ x - ρ p₀ ≤ 1) => show ρ x ≤ _ by linarith)
    exact ⟨δ, hδ, fun x hx hne => le_sub_iff_add_le'.1
      (h x (sub_pos.2 ((hmin x hx).lt_of_ne' hne)))⟩
  -- the coefficients do not vanish, and they grow slowly
  have hne : ∀ᶠ u in atTop, ∀ j ∈ range q, rayPow θ (w j) u * s j u ≠ 0 := by
    refine (toFinite _).eventually_all.2 ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨m, C, hC, h⟩ := (hs (q x)).exists_le_norm (Circle.coe_ne_zero _) (f := f (q x))
      fun h => (hind (ρ x)).ne_zero (i := x) rfl (by
        simp [powerCoeff, h, ← Pi.zero_def, Function.extend_zero])
    filter_upwards [h, eventually_gt_atTop 0] with u hu hu0
    exact mul_ne_zero (exp_ne_zero _)
      (norm_pos_iff.1 ((by positivity : 0 < C * u⁻¹ ^ m).trans_le hu))
  have hexp (M : ℝ) : (fun u : ℝ => Real.exp (-(δ / 2 * u))) =O[atTop] fun u : ℝ => u ^ (-M) := by
    simpa only [neg_mul] using (isLittleO_exp_neg_mul_rpow_atTop (half_pos hδ) (-M)).isBigO
  have hslow : ∀ᶠ u in atTop, ∀ j, ‖rayPow θ (w j) u * s j u‖ ≤ Real.exp (δ / 2 * u) := by
    refine eventually_all.2 fun j => ?_
    have h1 := ((isBigO_rayPow θ (w j)).mul (hs j 0)).trans_isLittleO (by
      simpa using isLittleO_rpow_exp_pos_mul_atTop (-(w j).re) (half_pos hδ))
    filter_upwards [h1.bound one_pos] with u hu
    simpa using hu
  obtain ⟨u₁, hu₁, hne₁, hu₁0⟩ := (hsum.and (hne.and (eventually_gt_atTop 0))).exists
  obtain ⟨K, hK⟩ : Summable fun x => ‖D x‖ * Real.exp (-(ρ x * u₁)) := by
    obtain ⟨ε, hε, h⟩ : ∃ ε > 0, ∀ x, ε ≤ ‖rayPow θ (w (q x)) u₁ * s (q x) u₁‖ := by
      obtain ⟨_, ⟨x, rfl⟩, h⟩ := exists_min_image (range q) (fun j => ‖rayPow θ (w j) u₁ * s j u₁‖)
        (toFinite _) ⟨q p, mem_range_self p⟩
      exact ⟨_, norm_pos_iff.2 (hne₁ _ (mem_range_self x)), fun y => h _ (mem_range_self y)⟩
    refine (hu₁.summable.norm.mul_left ε⁻¹).of_nonneg_of_le (fun x => by positivity) fun x => ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← div_eq_inv_mul,
      le_div_iff₀ hε]
    exact mul_le_mul_of_nonneg_left (h x) (by positivity)
  -- the sum of the terms with the smallest exponent
  obtain ⟨t, ht⟩ : ∃ t : Finset P, (t : Set P) = {x | ρ x = ρ p₀} :=
    ((hρ (ρ p₀)).subset fun x (hx : ρ x = ρ p₀) => hx.le).exists_finset_coe
  have hmem (x : P) : x ∈ t ↔ ρ x = ρ p₀ := Set.ext_iff.1 ht x
  refine h0 (linearIndepOn_finset_iff.1 (ht ▸ hind (ρ p₀)) D (sum_powerCoeff_eq_zero (θ := θ)
    (g := fun x => s (q x)) (fun x _ => hs (q x)) fun M => .trans ?_ (hexp M)) p₀ ((hmem _).2 rfl))
  refine .of_bound (Real.exp (ρ p₀ * u₁ + δ * u₁) * K) ?_
  filter_upwards [hsum, hslow, eventually_ge_atTop u₁] with u hu hu' hle
  have h1 := (hu.mul_left (Real.exp (ρ p₀ * u) : ℂ)).sub
    (hasSum_sum_of_ne_finset_zero (f := fun x => if x ∈ t then
      D x * (rayPow θ (w (q x)) u * s (q x) u) else 0) (s := t) fun x hx => if_neg hx)
  have h2 := h1.norm_le_of_bounded
    (hK.mul_left (Real.exp (δ / 2 * u) * Real.exp (ρ p₀ * u₁ + δ * u₁ - δ * u))) fun x => ?_
  · rw [mul_zero, zero_sub, norm_neg, Finset.sum_congr rfl fun x hx => if_pos hx] at h2
    refine h2.trans_eq ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, mul_right_comm, ← Real.exp_add]
    ring_nf
  · have he : (Real.exp (ρ p₀ * u) : ℂ) * (D x * Real.exp (-(ρ x * u)) *
        (rayPow θ (w (q x)) u * s (q x) u)) =
        Real.exp ((ρ p₀ - ρ x) * u) * (D x * (rayPow θ (w (q x)) u * s (q x) u)) := by
      rw [sub_mul, sub_eq_add_neg, Real.exp_add, ofReal_mul]
      ring
    rw [he]
    by_cases hx : x ∈ t
    · rw [if_pos hx, (hmem x).1 hx, sub_self, zero_mul, Real.exp_zero, ofReal_one, one_mul,
        sub_self, norm_zero]
      positivity
    · rw [if_neg hx, sub_zero]
      by_cases hDx : D x = 0
      · simp [hDx]
      have h3 := hgap x hDx (mt (hmem x).2 hx)
      have h4 : (ρ p₀ - ρ x) * u ≤ (ρ p₀ * u₁ + δ * u₁ - δ * u) + -(ρ x * u₁) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hle)]
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp ((ρ p₀ - ρ x) * u) * (‖D x‖ * ‖rayPow θ (w (q x)) u * s (q x) u‖)
          ≤ (Real.exp (ρ p₀ * u₁ + δ * u₁ - δ * u) * Real.exp (-(ρ x * u₁))) *
            (‖D x‖ * Real.exp (δ / 2 * u)) := by
            rw [← Real.exp_add]
            gcongr
            exact hu' _
        _ = _ := by ring

end Resurgence.StokesUnique
