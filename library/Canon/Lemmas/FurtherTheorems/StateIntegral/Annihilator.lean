/-
The linear q-difference equations that the state integral of the figure-eight knot satisfies.
-/
import Canon.Lemmas.Supplements.KnotResurgence.Nome
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightAngles
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightBoundary
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightFundamental
import Canon.Lemmas.FurtherTheorems.StateIntegral.ModularPair
import Canon.Lemmas.FurtherTheorems.StateIntegral.UniversalSolutions
import Canon.Lemmas.StatementNotions.StateIntegral.LaurentCoefficients

/-!
# All q-difference equations of the state integral of the figure-eight knot

The state integral of the figure-eight knot satisfies two q-difference equations of first order in
its parameters `l`, and all other linear q-difference equations that it satisfies follow from them.
For small `b` the integrals of all shifts converge, and an operator that kills them would give a
linear relation between functions of `exp (2 π i b²)` and of `exp (-2 π i / b²)`.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.forall_sum_eq_zero_iff`: the functions that satisfy all
  linear q-difference equations of the state integral.
-/

noncomputable section

open Complex AndersenKashaev

open Supplements (exists_wave_eq)

open scoped Real Matrix

namespace FurtherTheorems.StateIntegral

/-- A convergent Laurent series in `exp (2 π i τ)` is holomorphic in `τ`. -/
theorem differentiableOn_comp_wave {c : ℤ → ℂ} {f : ℂ → ℂ}
    (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n => c n * q ^ n) (f q)) :
    DifferentiableOn ℂ (fun τ => f (wave τ)) {τ | 0 < τ.im} := fun τ hτ => by
  have h0 := norm_pos_iff.2 (wave_ne_zero τ)
  have h1 := norm_wave_lt_one hτ
  obtain ⟨p, hp⟩ := NormedField.exists_norm_lt ℂ h0
  obtain ⟨r, hr, hr'⟩ := exists_between h1
  have hr₀ : ‖(r : ℂ)‖ = r := by simp [(h0.trans hr).le]
  have h2 := FigureEightDescendant.analyticAt_tsum (norm_pos_iff.1 hp.1) hp.2 (hr.trans_eq hr₀.symm)
    (h p (norm_pos_iff.1 hp.1) (hp.2.trans h1)).summable
    (h r (norm_pos_iff.1 (by rw [hr₀]; exact h0.trans hr)) (by rwa [hr₀])).summable
  refine ((h2.differentiableAt.comp τ (differentiable_wave τ)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hτ] with σ hσ
  exact (h _ (wave_ne_zero σ) (norm_wave_lt_one hσ)).tsum_eq.symm

namespace FigureEight

variable {b : ℂ} {D : NeumannZagierDatum Bool}

/-- The state integral exists as soon as the integral converges at one strict angle structure. -/
theorem exists_hasShapeIntegral (hD : HasMatrices D) (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im)
    {l m : Bool → ℤ} {θ : Bool → ℝ} (hθ : θ ∈ strictAngles D)
    (h : let y : Bool → ℝ := fun j => width b / 2 * (1 - θ j / π)
      ∀ j, y false + y true - width b / 2 + (frequency b (l j) (m j)).re ∈ Set.Ioo 0 (y j)) :
    ∃ v, HasShapeIntegral D b l m v := by
  have him : 0 < b.im := by
    rw [pow_two, mul_im] at hb'
    by_contra! h0
    nlinarith
  obtain ⟨_, _, -, -, hv⟩ := exists_bases_and_values hD
  obtain ⟨w, h₀, h₁, h₂, -⟩ := hv _ (wave_ne_zero (b ^ 2)) (norm_wave_lt_one hb')
  obtain ⟨w', h₀', h₁', h₂', -⟩ := hv _ (wave_ne_zero _) (norm_wave_lt_one (im_neg_inv_pos hb'))
  refine ⟨2 * π ^ 2 * exp (-(π * I / 4)) * (wave (-b ^ 2 / 8) * wave (-(b ^ 2)⁻¹ / 8) *
    wave (-(b ^ 2)⁻¹) ^ (m false * m true) * (b⁻¹ * w 0 l * w' 1 m - b * w 1 l * w' 0 m)), hb,
    by rw [hD.B]; decide, ⟨θ, hθ, (integral_strictAngles hD hb hθ).2.1.2 h⟩, fun θ' hθ' => ?_⟩
  obtain ⟨hy, hint, hv⟩ := integral_strictAngles (l := l) (m := m) hD hb hθ'.1
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Bool.forall_bool.1 (hint.1 hθ'.2)
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := Bool.forall_bool.1 hy
  have key := integral_lineIntegrand_eq hb him (l := l) (m := m)
    (y := width b / 2 * (1 - θ' false / π)) (by linarith)
    (by rw [sub_re]; linarith) (by rw [re_half]; linarith) (by rw [sub_re, re_half]; linarith)
    rfl rfl (w := fun i => w i l) (w' := fun i => w' i m)
    (exists_jet_eq hb' h₀ h₁ h₂ l) (exists_jet_eq (im_neg_inv_pos hb') h₀' h₁' h₂' m)
  exact (hv hθ'.2).trans key

/-- **The state integral exists for small `b`**. -/
theorem exists_hasShapeIntegral_zero (hD : HasMatrices D) (hb : 0 < b.re)
    (hb' : 0 < (b ^ 2).im) {l : Bool → ℤ} (hl : ∀ j, 8 * |(l j : ℝ)| * ‖b‖ ^ 2 < 1) :
    ∃ v, HasShapeIntegral D b l 0 v := by
  refine exists_hasShapeIntegral hD hb hb' (θ := fun _ => π / 4) ((mem_strictAngles_iff hD).2
    ⟨by positivity, by positivity, by linarith [Real.pi_pos]⟩) fun j => ?_
  have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 (AndersenKashaev.ne_zero_of_re_pos hb)
  have h0 := inv_re_pos hb
  have h1 : b.re = ‖b‖ ^ 2 * b⁻¹.re := by
    rw [inv_re, normSq_eq_norm_sq]
    field_simp
  have h2 : |l j * b.re| < b⁻¹.re / 8 := by
    rw [abs_mul, abs_of_pos hb, h1]
    nlinarith [hl j]
  have h3 : (frequency b (l j) 0).re = l j * b.re := by
    simp [frequency]
  obtain ⟨h4, h5⟩ := abs_lt.1 h2
  have h6 : π / 4 / π = 1 / 4 := by
    have := Real.pi_ne_zero
    field_simp
  simp only [Pi.zero_apply, h3, h6, width, Set.mem_Ioo]
  constructor <;> linarith

open FigureEightDescendant (gZero gOne)

/-- A non-zero Laurent series has a non-zero value. -/
theorem exists_wave_ne_zero {x : LaurentSeries ℂ} (hx : x ≠ 0) {f : ℂ → ℂ}
    (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n : ℤ => x.coeff n * q ^ n) (f q)) :
    ∃ τ, 0 < τ.im ∧ f (wave τ) ≠ 0 := by
  by_contra! h0
  refine hx (HahnSeries.ext (StatementNotions.StateIntegral.eq_zero_of_hasSum_laurent_zero
    (N := x.order.natAbs) (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
      fun q hq hq₁ => ?_))
  obtain ⟨τ, hτ, rfl⟩ := exists_wave_eq hq hq₁
  exact h0 τ hτ ▸ h _ hq hq₁

/-- The series `G⁰` and `G¹` at `m = 0` are not zero. -/
theorem series_ne_zero : seriesZero 0 ≠ 0 ∧ seriesOne 0 ≠ 0 := by
  obtain ⟨w, hw, hw₀⟩ := exists_map_eq_fundamentalMatrix
  have h (i : Fin 2) (h0 : fundamentalMatrix (-1) 1 i = 0) : False := by
    have h1 := congrFun (congrFun hw 1) i
    rw [h0, Matrix.map_apply, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at h1
    have h2 := congrFun (congrFun hw₀ 1) i
    rw [Matrix.map_apply, h1, map_zero] at h2
    fin_cases i <;> simp at h2
  exact ⟨h 0, h 1⟩

/-- A q-difference operator, applied to the universal solutions. -/
def operatorValue {n : ℕ} (c : Fin n → ℂ) (k : Fin n → ℤ) (e s : Fin n → Bool → ℤ)
    (P : Fin 2 → (Bool → ℤ) → LaurentPolynomial ℂ) (l : Bool → ℤ) (r : Fin 2) :
    LaurentPolynomial ℂ :=
  ∑ i, LaurentPolynomial.C (c i) * LaurentPolynomial.T (k i + e i ⬝ᵥ l) * P r (l + s i)

/-- The value of the operator at a solution, in terms of two values of the solution. -/
theorem sum_eq_evalAt {n : ℕ} {c : Fin n → ℂ} {k : Fin n → ℤ} {e s : Fin n → Bool → ℤ}
    {P : Fin 2 → (Bool → ℤ) → LaurentPolynomial ℂ}
    (hP : ∀ i, Equations LaurentPolynomial.T (P i)) (h₀₀ : P 0 (pair 0 0) = 1)
    (h₀₁ : P 0 (pair 1 0) = 0) (h₁₀ : P 1 (pair 0 0) = 0) (h₁₁ : P 1 (pair 1 0) = 1)
    {K : Type*} [Field K] [Algebra ℂ K] {q : K} (hq : q ≠ 0) {y : (Bool → ℤ) → K}
    (hy : Equations (q ^ ·) y) (l : Bool → ℤ) :
    ∑ i, algebraMap ℂ K (c i) * q ^ (k i + e i ⬝ᵥ l) * y (l + s i) =
      evalAt hq (operatorValue c k e s P l 0) * y (pair 0 0) +
        evalAt hq (operatorValue c k e s P l 1) * y (pair 1 0) := by
  simp only [operatorValue, map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy.eq_evalAt hq hP h₀₀ h₀₁ h₁₀ h₁₁ (l + s i), evalAt_C, evalAt_T]
  ring

/-- **An operator that kills the state integral kills all solutions** of the two equations. -/
theorem sum_eq_zero {n : ℕ} {c : Fin n → ℂ} {k : Fin n → ℤ} {e s : Fin n → Bool → ℤ}
    (hD : HasMatrices D)
    (h : ∀ (b : ℂ) (l m : Bool → ℤ) (v : Fin n → ℂ), 0 < (b ^ 2).im →
      (∀ i, HasShapeIntegral D b (l + s i) m (v i)) →
        ∑ i, c i * exp (2 * π * I * b ^ 2) ^ (k i + e i ⬝ᵥ l) * v i = 0)
    {K : Type*} [Field K] [Algebra ℂ K] {q : K} (hq : q ≠ 0) {y : (Bool → ℤ) → K}
    (hy : Equations (q ^ ·) y) (l : Bool → ℤ) :
    ∑ i, algebraMap ℂ K (c i) * q ^ (k i + e i ⬝ᵥ l) * y (l + s i) = 0 := by
  obtain ⟨W, _, -, -, hv⟩ := exists_bases_and_values hD
  choose! w h₀ h₁ h₂ hs using hv
  let F (j : Fin 2) (q : ℂ) : ℂ := ∑ i, c i * q ^ (k i + e i ⬝ᵥ l) * w q j (l + s i)
  have hF (j : Fin 2) : DifferentiableOn ℂ (fun τ => F j (wave τ)) {τ | 0 < τ.im} :=
    .fun_sum fun i _ => ((differentiable_wave.differentiableOn.zpow
      (Or.inl fun x _ => wave_ne_zero x)).const_mul _).mul
        (differentiableOn_comp_wave fun q hq hq₁ => (hs q hq hq₁ j (l + s i)).1)
  have hp (f : ℂ → ℂ) : Function.Periodic (fun τ => f (wave τ)) 1 := fun τ => by
    simp only [wave_add, wave_one, mul_one]
  have hF₀ (τ : ℂ) (hτ : 0 < τ.im) : F 0 (wave τ) = 0 ∧ F 1 (wave τ) = 0 := by
    refine eq_zero_of_mul_neg_inv (hF 0) (hF 1)
      (differentiableOn_comp_wave fun q hq hq₁ => hasSum_seriesZero hq hq₁ 0)
      (differentiableOn_comp_wave fun q hq hq₁ => hasSum_seriesOne hq hq₁ 0)
      (hp _) (hp _) (hp fun q => gZero q 0) (hp fun q => gOne q 0)
      (exists_wave_ne_zero series_ne_zero.1 fun q hq hq₁ => hasSum_seriesZero hq hq₁ 0)
      (exists_wave_ne_zero series_ne_zero.2 fun q hq hq₁ => hasSum_seriesOne hq hq₁ 0)
      (r := (8 * (∑ i, ∑ j, |((l + s i) j : ℝ)| + 1))⁻¹) (by positivity) (fun τ hτ hr => ?_) hτ
    obtain ⟨b, hb, rfl⟩ : ∃ b : ℂ, 0 < b.re ∧ b ^ 2 = τ := by
      obtain ⟨b, rfl⟩ : ∃ b : ℂ, b ^ 2 = τ := ⟨_, cpow_nat_inv_pow τ two_ne_zero⟩
      rcases lt_trichotomy 0 b.re with h0 | h0 | h0
      · exact ⟨b, h0, rfl⟩
      · rw [pow_two, mul_im, ← h0] at hτ
        simp at hτ
      · exact ⟨-b, by simpa using h0, neg_sq b⟩
    have hv (i : Fin n) : ∃ v, HasShapeIntegral D b (l + s i) 0 v := by
      refine exists_hasShapeIntegral_zero hD hb hτ fun j => ?_
      have h0 : |((l + s i) j : ℝ)| ≤ ∑ i, ∑ j, |((l + s i) j : ℝ)| :=
        (Finset.single_le_sum (fun j _ => abs_nonneg ((l + s i) j : ℝ)) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, |((l + s i) j : ℝ)|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
      rw [norm_pow, ← one_div, lt_div_iff₀ (by positivity)] at hr
      nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg ‖b‖)]
    choose v hv using hv
    have h1 := h b l 0 v hτ hv
    have hσ := im_neg_inv_pos hτ
    have h2 (i : Fin n) := eq_of_hasShapeIntegral hD rfl rfl hτ (hv i)
      (w := fun j => w (wave (b ^ 2)) j (l + s i)) (w' := fun j => w (wave (-(b ^ 2)⁻¹)) j 0)
      (exists_jet_eq hτ (h₀ _ (wave_ne_zero _) (norm_wave_lt_one hτ))
        (h₁ _ (wave_ne_zero _) (norm_wave_lt_one hτ))
        (h₂ _ (wave_ne_zero _) (norm_wave_lt_one hτ)) _)
      (exists_jet_eq hσ (h₀ _ (wave_ne_zero _) (norm_wave_lt_one hσ))
        (h₁ _ (wave_ne_zero _) (norm_wave_lt_one hσ))
        (h₂ _ (wave_ne_zero _) (norm_wave_lt_one hσ)) _)
    have h3 := h₀ _ (wave_ne_zero _) (norm_wave_lt_one hσ) 0
    rw [show pair 0 0 = 0 from pair_eta 0] at h3
    have h4 : 2 * π ^ 2 * exp (-(π * I / 4)) * (wave (-b ^ 2 / 8) * wave (-(b ^ 2)⁻¹ / 8)) *
        (b⁻¹ * F 0 (wave (b ^ 2)) * gOne (wave (-(b ^ 2)⁻¹)) 0 -
          b * F 1 (wave (b ^ 2)) * gZero (wave (-(b ^ 2)⁻¹)) 0) = 0 := by
      rw [← h1]
      simp only [h2, F, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, h3.1, h3.2]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [wave]
      ring
    have h5 := (mul_eq_zero.1 h4).resolve_left (by simp [Real.pi_ne_zero, wave_ne_zero])
    linear_combination b * h5 - F 0 (wave (b ^ 2)) * gOne (wave (-(b ^ 2)⁻¹)) 0 *
      mul_inv_cancel₀ (AndersenKashaev.ne_zero_of_re_pos hb)
  obtain ⟨P, hP, h₀₀, h₀₁, h₁₀, h₁₁⟩ := exists_polynomials
  set X := operatorValue c k e s P l with hX
  have hX₀ (z : ℂ) (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) (i : Fin 2) : evalAt hz (X i) = 0 := by
    obtain ⟨τ, hτ, rfl⟩ := exists_wave_eq hz hz₁
    have h1 (j : Fin 2) := sum_eq_evalAt (c := c) (k := k) (e := e) (s := s) hP h₀₀ h₀₁ h₁₀ h₁₁ hz
      (y := w (wave τ) j) ⟨h₁ _ hz hz₁ j, h₂ _ hz hz₁ j⟩ l
    have h2 : F 0 (wave τ) = _ := h1 0
    have h3 : F 1 (wave τ) = _ := h1 1
    have h4 := FigureEightDescendant.casoratian hz hz₁ 0
    rw [zero_add] at h4
    rw [(hF₀ τ hτ).1, (h₀ _ hz hz₁ 0).1, (h₀ _ hz hz₁ 1).1] at h2
    rw [(hF₀ τ hτ).2, (h₀ _ hz hz₁ 0).2, (h₀ _ hz hz₁ 1).2] at h3
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_left two_ne_zero
    · linear_combination gZero (wave τ) 1 * h3 - gOne (wave τ) 1 * h2 - evalAt hz (X 0) * h4
    · linear_combination gOne (wave τ) 0 * h2 - gZero (wave τ) 0 * h3 - evalAt hz (X 1) * h4
  have hX₁ (i : Fin 2) := eq_zero_of_evalAt fun z hz hz₁ => hX₀ z hz hz₁ i
  rw [sum_eq_evalAt hP h₀₀ h₀₁ h₁₀ h₁₁ hq hy, ← hX, hX₁, hX₁]
  simp

/-- The state integral satisfies the equations of the solutions. -/
theorem sum_eq_zero_of_forall {n : ℕ} {c : Fin n → ℂ} {k : Fin n → ℤ} {e s : Fin n → Bool → ℤ}
    (hD : HasMatrices D)
    (h : ∀ (z : ℂ) (y : (Bool → ℤ) → ℂ), z ≠ 0 → Equations (z ^ ·) y →
      ∀ l, ∑ i, c i * z ^ (k i + e i ⬝ᵥ l) * y (l + s i) = 0) {b : ℂ} {l m : Bool → ℤ}
    {v : Fin n → ℂ} (hb : 0 < (b ^ 2).im) (hv : ∀ i, HasShapeIntegral D b (l + s i) m (v i)) :
    ∑ i, c i * exp (2 * π * I * b ^ 2) ^ (k i + e i ⬝ᵥ l) * v i = 0 := by
  obtain ⟨_, _, -, -, hw⟩ := exists_bases_and_values hD
  obtain ⟨w, h₀, h₁, h₂, -⟩ := hw _ (wave_ne_zero (b ^ 2)) (norm_wave_lt_one hb)
  obtain ⟨w', h₀', h₁', h₂', -⟩ := hw _ (wave_ne_zero _) (norm_wave_lt_one (im_neg_inv_pos hb))
  have h3 (i : Fin n) := eq_of_hasShapeIntegral hD rfl rfl hb (hv i)
    (w := fun j => w j (l + s i)) (w' := fun j => w' j m)
    (exists_jet_eq hb h₀ h₁ h₂ _) (exists_jet_eq (im_neg_inv_pos hb) h₀' h₁' h₂' _)
  have h4 (j : Fin 2) := h _ _ (wave_ne_zero (b ^ 2)) ⟨h₁ j, h₂ j⟩ l
  set κ := 2 * π ^ 2 * exp (-(π * I / 4)) * (wave (-b ^ 2 / 8) * wave (-(b ^ 2)⁻¹ / 8) *
    wave (-(b ^ 2)⁻¹) ^ (m false * m true))
  refine Eq.trans ?_ ((congrArg₂ (fun x y => κ * (b⁻¹ * x * w' 1 m - b * y * w' 0 m))
    (h4 0) (h4 1)).trans (by ring))
  simp only [h3, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wave, κ]
  ring

/-- **The q-difference equations of the state integral of the figure-eight knot**: a function is
killed by all operators that kill the state integral if and only if it satisfies the two equations
of first order. -/
theorem forall_sum_eq_zero_iff (hD : HasMatrices D) {K : Type*} [Field K] [Algebra ℂ K] {q : K}
    (hq : q ≠ 0) {y : (Bool → ℤ) → K} :
    (∀ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → ℤ) (e s : Fin n → Bool → ℤ),
      (∀ (b : ℂ) (l m : Bool → ℤ) (v : Fin n → ℂ), 0 < (b ^ 2).im →
        (∀ i, HasShapeIntegral D b (l + s i) m (v i)) →
          ∑ i, c i * exp (2 * π * I * b ^ 2) ^ (k i + e i ⬝ᵥ l) * v i = 0) →
      ∀ l, ∑ i, algebraMap ℂ K (c i) * q ^ (k i + e i ⬝ᵥ l) * y (l + s i) = 0) ↔
      Equations (q ^ ·) y := by
  refine ⟨fun h => ⟨fun a b => ?_, fun a b => ?_⟩, fun hy n c k e s h => sum_eq_zero hD h hq hy⟩
  · have := h 3 ![1, -1, 1] ![0, 0, 1] ![0, 0, pair 1 0] ![0, pair 1 0, pair 1 1]
      (fun b l m v => sum_eq_zero_of_forall hD fun z y hz hy l => ?_) (pair a b)
    · simp [Fin.sum_univ_succ, pair_add, pair_dot, add_comm 1 a] at this
      linear_combination this
    · have := hy.1 (l false) (l true)
      rw [← pair_eta l]
      simp [Fin.sum_univ_succ, pair_add, pair_dot, add_comm 1 (l false)] at this ⊢
      linear_combination this
  · have := h 3 ![1, -1, 1] ![0, 0, 1] ![0, 0, pair 0 1] ![0, pair 0 1, pair 1 1]
      (fun b l m v => sum_eq_zero_of_forall hD fun z y hz hy l => ?_) (pair a b)
    · simp [Fin.sum_univ_succ, pair_add, pair_dot, add_comm 1 b] at this
      linear_combination this
    · have := hy.2 (l false) (l true)
      rw [← pair_eta l]
      simp [Fin.sum_univ_succ, pair_add, pair_dot, add_comm 1 (l true)] at this ⊢
      linear_combination this

end FigureEight

end FurtherTheorems.StateIntegral
