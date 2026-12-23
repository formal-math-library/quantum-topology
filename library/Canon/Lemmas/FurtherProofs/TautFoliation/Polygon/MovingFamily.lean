/-
The family of coefficients behind the variations of the disc of a polygon.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelFamily
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Domain

/-!
# The moving points of the variations of the disc of a polygon

The disc of a polygon with `2 * n` corners runs through its pencil.  Besides moving along the strip
its `n` points vary by `n - 1` fields that keep their product: each moves, at the even corners, two
of them in opposite directions.

## Main results

* `FurtherProofs.TautFoliation.PolygonAngles.exists_isMovingFamily`: the family.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Complex Filter SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk
open FloerAnalysis.NICE
open scoped Real Topology ComplexConjugate

variable {n d : ℕ}

/-- The lower value of the coefficients of a polynomial of smaller degree is its value. -/
theorem lowerValue_coeff {p : Polynomial ℂ} (hp : p.degree < n) (r : ℂ) :
    lowerValue (fun k : Fin n => p.coeff k) r = p.eval r := by
  rw [lowerValue, Fin.sum_univ_eq_sum_range (fun k => p.coeff k * r ^ k)]
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  · rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 hp)]

namespace PolygonAngles

variable (K : PolygonAngles n)

/-- The first even corner. -/
def first : Fin n := ⟨0, K.pos⟩

/-- The even corners besides the first one and one other. -/
def others (k : Fin n) : Finset (Fin n) := (Finset.univ.erase K.first).erase k

/-- The angle that makes a field a variation of tuples on the circle. -/
def fieldAngle (k : Fin n) : ℝ := ∑ l ∈ K.others k, K.θ (2 * l)

/-- The polynomial of a field that keeps the product of the points. -/
def field (k : Fin n) : Polynomial ℂ :=
  Polynomial.C (circlePoint (-(K.fieldAngle k / 2))) * (Polynomial.X *
    ∏ l ∈ K.others k, (Polynomial.X - Polynomial.C (circlePoint (K.θ (2 * l)))))

/-- The number of the other corners. -/
theorem card_others {k : Fin n} (hk : k ≠ K.first) : (K.others k).card + 2 = n := by
  have h1 : k ∈ Finset.univ.erase K.first := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
  have h2 := Finset.card_erase_add_one h1
  have h3 := Finset.card_erase_add_one (Finset.mem_univ K.first)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  rw [others]
  omega

/-- The value of a field. -/
theorem eval_field (k : Fin n) (r : ℂ) :
    (K.field k).eval r = circlePoint (-(K.fieldAngle k / 2)) *
      (r * ∏ l ∈ K.others k, (r - circlePoint (K.θ (2 * l)))) := by
  simp [field, Polynomial.eval_prod]

/-- A field has smaller degree than the polynomials of the pencil. -/
theorem degree_field_lt {k : Fin n} (hk : k ≠ K.first) : (K.field k).degree < n := by
  have h : (Polynomial.X * ∏ l ∈ K.others k,
      (Polynomial.X - Polynomial.C (circlePoint (K.θ (2 * l))))).natDegree =
        1 + (K.others k).card := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero
      (Finset.prod_ne_zero_iff.2 fun l _ => Polynomial.X_sub_C_ne_zero _), Polynomial.natDegree_X,
      Polynomial.natDegree_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _]
    simp
  rw [field, ← Polynomial.smul_eq_C_mul]
  refine (Polynomial.degree_smul_le _ _).trans_lt (Polynomial.degree_le_natDegree.trans_lt ?_)
  rw [h]
  have := K.card_others hk
  exact_mod_cast (by omega : 1 + (K.others k).card < n)

/-- A field on the circle. -/
theorem eval_field_eq {k : Fin n} (hk : k ≠ K.first) {r : ℂ} (hr : ‖r‖ = 1) :
    (K.field k).eval r = (-r) ^ n * conj ((K.field k).eval r) := by
  have hrr : r * conj r = 1 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq, hr]
    simp
  have h1 : ∏ l ∈ K.others k, (r - circlePoint (K.θ (2 * l))) = (-r) ^ (K.others k).card *
      circlePoint (K.fieldAngle k) *
      conj (∏ l ∈ K.others k, (r - circlePoint (K.θ (2 * l)))) := by
    rw [fieldAngle, circlePoint_sum, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_sub]
    linear_combination (-r) * circlePoint_mul_conj (K.θ (2 * l)) + circlePoint (K.θ (2 * l)) * hrr
  have h2 : circlePoint (-(K.fieldAngle k / 2)) * circlePoint (K.fieldAngle k) =
      conj (circlePoint (-(K.fieldAngle k / 2))) := by
    rw [← mul_right_inj' (circlePoint_ne_zero (-(K.fieldAngle k / 2))), circlePoint_mul_conj,
      ← circlePoint_add, ← circlePoint_add]
    ring_nf
    simp [circlePoint]
  set Q := ∏ l ∈ K.others k, (r - circlePoint (K.θ (2 * l)))
  have h3 : (-r) ^ n = (-r) ^ (K.others k).card * (-r) ^ 2 := by
    rw [← pow_add, K.card_others hk]
  rw [eval_field, map_mul, map_mul, ← h2]
  linear_combination circlePoint (-(K.fieldAngle k / 2)) * r * h1 -
    circlePoint (-(K.fieldAngle k / 2)) * circlePoint (K.fieldAngle k) * conj r * conj Q * h3 -
    (-r) ^ (K.others k).card * circlePoint (-(K.fieldAngle k / 2)) *
      circlePoint (K.fieldAngle k) * conj Q * r * hrr

/-- The fields vanish at the centre. -/
theorem eval_field_zero (k : Fin n) : (K.field k).eval 0 = 0 := by
  rw [eval_field]
  simp

/-- At an even corner besides the first only its own field does not vanish. -/
theorem eval_field_corner {k l : Fin n} (hl : l ≠ K.first) :
    (K.field k).eval (circlePoint (K.θ (2 * l))) = 0 ↔ k ≠ l := by
  rw [eval_field, mul_eq_zero, mul_eq_zero, Finset.prod_eq_zero_iff]
  have h0 : ∀ t, circlePoint t ≠ 0 := circlePoint_ne_zero
  simp only [h0, false_or]
  constructor
  · rintro ⟨m, hm, he⟩ rfl
    have hinj := K.injective_circlePoint (s := fun k => K.θ (2 * k))
      (fun k => left_mem_Icc.2 (K.strictMono (Nat.lt_succ_self _)).le) (sub_eq_zero.1 he)
    exact (Finset.mem_erase.1 hm).1 hinj.symm
  · intro h
    exact ⟨l, Finset.mem_erase.2 ⟨h.symm, Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩⟩, sub_self _⟩

/-- The coefficients of the field in the slot `k`, for the velocity `v` of the product and the
factor `g`: the first slot moves the tuple along the pencil. -/
def slotField (v g : ℂ) (k : Fin n) : Fin n → ℂ :=
  if k = K.first then fun m => v * K.slope.coeff m else fun m => g * (K.field k).coeff m

/-- The rate of the slot `k` at a point. -/
def slotRate (v g r : ℂ) (k : Fin n) : ℂ :=
  if k = K.first then 1 else g * (K.field k).eval r / (v * K.slope.eval r)

/-- The field of a slot is its rate times the velocity along the pencil. -/
theorem lowerValue_slotField {v g r : ℂ} (hv : v ≠ 0) (hr : ‖r‖ ≤ 1) (k : Fin n) :
    lowerValue (K.slotField v g k) r = K.slotRate v g r k * (v * K.slope.eval r) := by
  have hs := K.eval_slope_ne_zero hr
  have hmul : ∀ (c : ℂ) {p : Polynomial ℂ}, p.degree < n →
      lowerValue (fun m : Fin n => c * p.coeff m) r = c * p.eval r := fun c p hp => by
    rw [← lowerValue_coeff hp, lowerValue, lowerValue, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  by_cases hk : k = K.first
  · simp only [slotField, slotRate, if_pos hk, one_mul]
    exact hmul v K.degree_slope_lt
  · simp only [slotField, slotRate, if_neg hk]
    rw [hmul g (K.degree_field_lt hk), div_mul_cancel₀ _ (mul_ne_zero hv hs)]

/-- The rate is real where the product and the point are on the circle and the product moves along
it. -/
theorem im_slotRate {v g w r : ℂ} (hw : ‖w‖ = 1) (hv : (v / (I * w)).im = 0)
    (hg : g = w * conj g) (hr : (K.pencil w).eval r = 0) (k : Fin n) :
    (K.slotRate v g r k).im = 0 := by
  by_cases hk : k = K.first
  · simp [slotRate, if_pos hk]
  have hr1 : ‖r‖ = 1 := K.norm_eq_one_of_eval hw hr
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by rw [hr1]; norm_num)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; norm_num)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, v = I * w * t := ⟨(v / (I * w)).re, by
    have : ((v / (I * w)).re : ℂ) = v / (I * w) := Complex.ext rfl (by simpa using hv.symm)
    rw [this, mul_div_cancel₀ _ (mul_ne_zero I_ne_zero hw0)]⟩
  have hs := K.eval_slope_ne_zero hr1.le
  have hrefl := K.eval_base_reflect hr0
  have hcr : (conj r)⁻¹ = r := by
    rw [inv_eq_iff_eq_inv, Complex.inv_def, normSq_eq_norm_sq, hr1]
    simp
  have hww : w * conj w = 1 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq, hw]
    simp
  rw [hcr] at hrefl
  have he : -(w * K.slope.eval r) = (-r) ^ n * conj (K.slope.eval r) := by
    simp only [pencil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hr
    linear_combination hrefl - hr
  have hf := K.eval_field_eq hk hr1
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [slotRate, if_neg hk, ht]
  have ht0' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0
  set s := K.slope.eval r
  set F := (K.field k).eval r
  have hs' : conj s ≠ 0 := (map_ne_zero _).2 hs
  have hw' : conj w ≠ 0 := (map_ne_zero _).2 hw0
  simp only [slotRate, if_neg hk]
  rw [← Complex.conj_eq_iff_im, ht]
  simp only [map_div₀, map_mul, conj_I, conj_ofReal]
  rw [div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw') ht0') hs')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hw0) ht0') hs)]
  linear_combination (F * I * conj w * t * conj s) * hg +
    (w * conj g * I * conj w * t * conj s) * hf +
    (conj g * (-r) ^ n * conj F * I * t * conj s) * hww - (conj g * conj F * I * t) * he

/-- The rates of the slots grow at most like the quotient of the factor and the velocity. -/
theorem exists_norm_slotRate_le :
    ∃ C : ℝ, ∀ v g r : ℂ, ‖r‖ ≤ 1 → ∀ k, ‖K.slotRate v g r k‖ ≤ 1 + C * ‖g / v‖ := by
  have hcont : ∀ k : Fin n, ContinuousOn (fun r => (K.field k).eval r / K.slope.eval r)
      (closedBall 0 1) := fun k => (K.field k).continuous.continuousOn.div
    K.slope.continuous.continuousOn fun r hr => K.eval_slope_ne_zero (mem_closedBall_zero_iff.1 hr)
  choose B hB using fun k => (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (hcont k)
  have hB0 : ∀ k, 0 ≤ B k := fun k => (norm_nonneg _).trans (hB k 0 (by simp))
  refine ⟨∑ k, B k, fun v g r hr k => ?_⟩
  have hsum : B k ≤ ∑ k, B k := Finset.single_le_sum (fun k _ => hB0 k) (Finset.mem_univ k)
  have h0 : 0 ≤ (∑ k, B k) * ‖g / v‖ :=
    mul_nonneg (Finset.sum_nonneg fun k _ => hB0 k) (norm_nonneg _)
  by_cases hk : k = K.first
  · simp only [slotRate, if_pos hk, norm_one]
    linarith
  · simp only [slotRate, if_neg hk]
    rw [mul_comm g, mul_comm v, mul_div_mul_comm, norm_mul]
    have := mul_le_mul_of_nonneg_right ((hB k r (mem_closedBall_zero_iff.2 hr)).trans hsum)
      (norm_nonneg (g / v))
    linarith

/-- **The family of a polygon.** -/
theorem exists_isMovingFamily {i : Fin n → Fin d} (hi : Function.Injective i) {a c : ℂ}
    (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (htop : c * blaschke a I = circlePoint K.rotate.total) :
    ∃ de Λ, IsMovingFamily (Finset.univ.map ⟨i, hi⟩)
      (fun ζ (m : Fin n) => (K.pencil (stripAutomorphism a c ζ)).coeff m) de Λ := by
  set P := stripAutomorphism a c with hP
  obtain ⟨b, -, hb0, hbne⟩ := exists_field_vanishing K.rotate.total
  obtain ⟨C, hC⟩ := exists_norm_slotFactor_le (A := 0) (a := a) (c := c) (b := b) (by simp) ha hc
    (by rwa [htop])
  obtain ⟨B, hB⟩ := K.exists_norm_slotRate_le
  set v : ℂ → ℂ := fun ζ => I * deriv P ζ with hv
  set γ : ℂ → ℂ := fun ζ => b + conj b * P ζ with hγ
  have hPa : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ P ζ := fun ζ h =>
    analyticAt_stripAutomorphism ha h.1 h.2
  have hva : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ v ζ := fun ζ h =>
    analyticAt_const.mul (hPa ζ h).deriv
  have hγa : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ γ ζ := fun ζ h =>
    analyticAt_const.add (analyticAt_const.mul (hPa ζ h))
  have hv0 : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → v ζ ≠ 0 := fun ζ h =>
    mul_ne_zero I_ne_zero (deriv_stripAutomorphism_ne_zero ha hc h.1 h.2)
  have hroot : ∀ {ζ r : ℂ}, r ∈ (monicPolynomial fun m : Fin n => (K.pencil (P ζ)).coeff m).roots →
      (K.pencil (P ζ)).eval r = 0 := fun h => by
    rwa [K.monicPolynomial_pencil, K.mem_roots_pencil] at h
  have hr1 : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 →
      ∀ r ∈ (monicPolynomial fun m : Fin n => (K.pencil (P ζ)).coeff m).roots, ‖r‖ ≤ 1 :=
    fun ζ h r hr => K.norm_le_of_eval ((norm_stripAutomorphism ha hc).1 h) (hroot hr)
  refine ⟨fun ζ => ∑ k, (ContinuousLinearMap.proj (i k) : (Fin d → ℂ) →L[ℂ] ℂ).smulRight
      (K.slotField (v ζ) (γ ζ) k),
    fun ζ r => ∑ k, K.slotRate (v ζ) (γ ζ) r k •
      (ContinuousLinearMap.proj (i k) : (Fin d → ℂ) →L[ℂ] ℂ), ?_⟩
  have hfield : ∀ (ζ r : ℂ) (z : Fin d → ℂ), lowerValue
      ((∑ k, (ContinuousLinearMap.proj (i k) : (Fin d → ℂ) →L[ℂ] ℂ).smulRight
        (K.slotField (v ζ) (γ ζ) k)) z) r =
      ∑ k, z (i k) * lowerValue (K.slotField (v ζ) (γ ζ) k) r := fun ζ r z => by
    simp only [lowerValue, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  refine
    { analyticAt := fun ζ h => analyticAt_pi_iff.2 fun m => ?_
      analyticAt_field := fun ζ h => Finset.analyticAt_fun_sum _ fun k _ =>
        analyticAt_smulRight _ (analyticAt_pi_iff.2 fun m => ?_)
      analyticAt_rate := fun ζ h r hr => Finset.analyticAt_fun_sum _ fun k _ => ?_
      norm_le := hr1
      norm_lt := fun ζ h r hr => K.norm_lt_of_eval ((norm_stripAutomorphism ha hc).2 h) (hroot hr)
      rate_eq := fun ζ h r hr z => ?_
      rate_real := fun ζ h r hr z hz => ?_
      rate_le := ⟨n * (1 + |B| * C), fun ζ h r hr => ?_⟩
      injective := fun ζ h z hz hk => ?_ }
  · simp only [pencil, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    exact analyticAt_const.add ((hPa ζ h).mul analyticAt_const)
  · by_cases hk : k = K.first
    · simp only [slotField, if_pos hk]
      exact (hva ζ h).mul analyticAt_const
    · simp only [slotField, if_neg hk]
      exact (hγa ζ h).mul analyticAt_const
  · by_cases hk : k = K.first
    · simp only [slotRate, if_pos hk]
      exact analyticAt_const
    · simp only [slotRate, if_neg hk]
      have hpoly : ∀ p : Polynomial ℂ, AnalyticAt ℂ (fun q : ℂ × ℂ => p.eval q.2) (ζ, r) := fun p =>
        AnalyticAt.comp (g := fun x => p.eval x) (p.differentiable.analyticAt r) analyticAt_snd
      refine AnalyticAt.fun_smul (AnalyticAt.fun_div ?_ ?_ ?_) analyticAt_const
      · exact (AnalyticAt.comp (g := γ) (hγa ζ h) analyticAt_fst).fun_mul (hpoly _)
      · exact (AnalyticAt.comp (g := v) (hva ζ h) analyticAt_fst).fun_mul (hpoly _)
      · exact mul_ne_zero (hv0 ζ h) (K.eval_slope_ne_zero (hr1 ζ h r hr))
  · have h' := Ioo_subset_Icc_self h
    have hd : I • deriv (fun ζ (m : Fin n) => (K.pencil (P ζ)).coeff m) ζ =
        K.slotField (v ζ) (γ ζ) K.first := by
      rw [HasDerivAt.deriv (hasDerivAt_pi.2 fun m => by
        simp only [pencil, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        exact ((hPa ζ h').differentiableAt.hasDerivAt.mul_const _).const_add _)]
      funext m
      simp [slotField, hv, mul_assoc]
    rw [hfield, hd, K.lowerValue_slotField (hv0 ζ h') (hr1 ζ h' r hr)]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [K.lowerValue_slotField (hv0 ζ h') (hr1 ζ h' r hr), slotRate, slotRate, if_pos rfl]
    ring
  · obtain ⟨hP1, hP2⟩ := edge_stripAutomorphism ha hc h
    have hg : γ ζ = P ζ * conj (γ ζ) := by
      have : P ζ * conj (P ζ) = 1 := by
        rw [Complex.mul_conj, normSq_eq_norm_sq, hP1]
        simp
      simp only [hγ, map_add, map_mul, conj_conj]
      linear_combination -b * this
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_im, hz, K.im_slotRate hP1 (by rw [hv, mul_div_mul_left _ _ I_ne_zero]; exact hP2) hg
      (hroot hr)]
    ring
  · have hE := Real.exp_pos (-(π * ζ.im))
    have h1 : ‖γ ζ / v ζ‖ ≤ C * (1 + Real.exp (-(π * ζ.im))) := by
      have := hC ζ h.1 h.2 1 (by simp)
      simpa [slotFactor, hγ, hv, hP] using this
    have h2 : B * ‖γ ζ / v ζ‖ ≤ |B| * (C * (1 + Real.exp (-(π * ζ.im)))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg B))
    refine (norm_sum_le_of_le _ fun k _ =>
      show _ ≤ (1 + |B| * C) * (1 + Real.exp (-(π * ζ.im))) from ?_).trans (by simp [mul_assoc])
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_proj_le (i k))).trans
      ((hB _ _ r (hr1 ζ h r hr) k).trans ?_)
    nlinarith
  · have h' := Ioo_subset_Icc_self h
    have hγ0 : γ ζ ≠ 0 := hbne _ ((norm_stripAutomorphism ha hc).2 h)
    have hsum : ∀ r : ℂ, ‖r‖ ≤ 1 → ∑ k, z (i k) * K.slotRate (v ζ) (γ ζ) r k = 0 := fun r hr => by
      have h1 := hfield ζ r z
      rw [hz] at h1
      simp only [K.lowerValue_slotField (hv0 ζ h') hr, ← mul_assoc, ← Finset.sum_mul] at h1
      exact ((mul_eq_zero.1 ((mul_eq_zero.1 (h1.symm.trans (by simp [lowerValue]))).resolve_right
        (K.eval_slope_ne_zero hr))).resolve_right (hv0 ζ h'))
    have hfirst : z (i K.first) = 0 := by
      have h1 := hsum 0 (by simp)
      rw [Finset.sum_eq_single K.first (fun k _ hk => by
        simp [slotRate, if_neg hk, K.eval_field_zero]) (by simp)] at h1
      simpa [slotRate] using h1
    have hother : ∀ l, z (i l) = 0 := fun l => by
      by_cases hl : l = K.first
      · rw [hl, hfirst]
      have h1 := hsum (circlePoint (K.θ (2 * l))) (norm_circlePoint _).le
      rw [Finset.sum_eq_single l (fun k _ hk => by
        by_cases hk' : k = K.first
        · rw [hk', hfirst, zero_mul]
        · rw [slotRate, if_neg hk', (K.eval_field_corner hl).2 hk]
          simp) (by simp), slotRate, if_neg hl] at h1
      refine (mul_eq_zero.1 h1).resolve_right (div_ne_zero (mul_ne_zero hγ0 fun h0 => ?_)
        (mul_ne_zero (hv0 ζ h') (K.eval_slope_ne_zero (norm_circlePoint _).le)))
      exact (K.eval_field_corner hl).1 h0 rfl
    funext k
    by_cases hk' : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk'
      exact hother l
    · exact hk k fun hmem => hk' (by simpa using hmem)

end PolygonAngles

end FurtherProofs.TautFoliation
