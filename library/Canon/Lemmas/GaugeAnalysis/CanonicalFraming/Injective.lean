/-
The complex border of a class is injective on switched equations that rotate below the class.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftEnd
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Slices
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Winding
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Injectivity of the border

Let `(u, p)` solve the homogeneous bordered equation of the class `k`.  On the left `u` is a
solution of degree `m` times a holomorphic function, so for `s > -2` it is a field `P` of degree
`k + 1` times a function `v` that is nearly holomorphic and winds non-negatively.  Far to the
right `u` winds less than `k + 1` and `P` as much as `k + 1`, so `u` vanishes, and with it `p`.

## Main result

* `GaugeAnalysis.endBorder_injective`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter SingularInstanton FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

/-- A holomorphic function with given distinct zeros is their product times a holomorphic
function. -/
theorem exists_eq_prod_mul {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U)
    {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) (hzU : ∀ i, z i ∈ U)
    (h0 : ∀ i, h (z i) = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ ∀ x, h x = (∏ i, (x - z i)) * H x := by
  induction N generalizing h with
  | zero => exact ⟨h, hh, fun x => by simp⟩
  | succ N ih =>
    have hd : DifferentiableOn ℂ (dslope h (z 0)) U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds (hzU 0))).2 hh
    obtain ⟨H, hH, e⟩ := ih hd (fun i => z i.succ) (hz.comp (Fin.succ_injective N))
      (fun i => hzU i.succ) fun i => by
        have hne : z i.succ ≠ z 0 := fun e => Fin.succ_ne_zero i (hz e)
        rw [dslope_of_ne _ hne]
        simp [slope, h0]
    refine ⟨H, hH, fun x => ?_⟩
    rw [Fin.prod_univ_succ, mul_assoc, ← e x, ← smul_eq_mul, sub_smul_dslope, h0, sub_zero]

/-- A polynomial of degree below `a` that is a multiple of `zᵃ` near zero is zero. -/
theorem coeff_eq_zero_of_pow_mul_eq {a : ℕ} (c : Fin a → ℂ) {h : ℂ → ℂ} (hh : ContinuousAt h 0)
    (e : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ a * h z = ∑ j, c j * z ^ (j : ℕ)) : ∀ j, c j = 0 := by
  suffices ∀ n, ∀ j : Fin a, (j : ℕ) = n → c j = 0 from fun j => this j j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro j rfl
    let f : ℂ → ℂ := fun z => ∑ i : Fin a, if j ≤ i then c i * z ^ ((i : ℕ) - j) else 0
    have hf : ContinuousAt f 0 := (continuous_finsetSum _ fun i _ => by
      split <;> fun_prop).continuousAt
    have hg : ContinuousAt (fun z : ℂ => z ^ (a - (j : ℕ)) * h z) 0 :=
      (continuous_pow _).continuousAt.mul hh
    have heq : (fun z : ℂ => z ^ (a - (j : ℕ)) * h z) =ᶠ[𝓝[≠] (0 : ℂ)] f := by
      filter_upwards [e, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
      refine mul_left_cancel₀ (pow_ne_zero (j : ℕ) hz0) ?_
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' j.2.le, hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hji : j ≤ i
      · rw [if_pos hji, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hji]
      · rw [if_neg hji, ih (i : ℕ) (not_le.1 hji) i rfl, zero_mul, mul_zero]
    have h0 := tendsto_nhds_unique ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
      (hf.tendsto.mono_left nhdsWithin_le_nhds)
    have hf0 : f 0 = c j := by
      refine (Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)).trans (by simp)
      by_cases hji : j ≤ i
      · rw [if_pos hji, zero_pow, mul_zero]
        exact Nat.sub_ne_zero_of_lt (Fin.lt_def.1 (lt_of_le_of_ne hji (Ne.symm hi)))
      · rw [if_neg hji]
    rw [zero_pow (Nat.sub_ne_zero_of_lt j.2), zero_mul, hf0] at h0
    exact h0.symm

variable {V : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ} {σ : ℝ → ℝ} {u : CylinderField} {k : ℤ}

/-- The scalar of a switched potential is smooth and has period one. -/
theorem contDiff_of_isSwitched (hV : IsSwitched V S σ) :
    ContDiff ℝ ∞ σ ∧ Function.Periodic σ 1 := by
  have e : σ = fun t => (V (-1) t 1).re := funext fun t => by simp [hV.neg (-1) le_rfl t]
  constructor
  · rw [e]
    exact Complex.reCLM.contDiff.comp
      ((hV.smooth.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const)
  · rw [e]
    intro t
    simp [hV.periodic (-1) t]

/-- A solution on `s > -2` that is, at the left of this region, a field of degree `k + 1` times a
holomorphic function vanishes at `s = 0`, if the equation rotates below `k + 1`. -/
theorem eq_zero_of_rotatesBelow (hV : IsSwitched V S σ) (hk : RotatesBelow S k)
    (hu : u ∈ cylinderFields) (hD : ∀ s > -2, ∀ t, cylinderOperator V u s t = 0) (m : ℤ) {N : ℕ}
    (hm : m + N = k + 1) (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ = Real.exp (2 * Real.pi * -3))
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (Metric.ball 0 (Real.exp (2 * Real.pi * -1))))
    (he : ∀ t, u (-(3 / 2)) t = leftMode σ m (-(3 / 2)) t *
      (∏ i, (discPoint (-(3 / 2)) t - z i)) * H (discPoint (-(3 / 2)) t)) (t : ℝ) :
    u 0 t = 0 := by
  by_contra hne
  obtain ⟨hσ, hσp⟩ := contDiff_of_isSwitched hV
  obtain ⟨κ, hκ, hrot⟩ := hk
  have hlim := tendsto_winding_leftMode_mul hσ m z
  rw [show (m : ℝ) + (N : ℝ) = k + 1 by exact_mod_cast hm] at hlim
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hlim.eventually (lt_mem_nhds (show 2 * Real.pi * ((k : ℝ) + 1) - κ <
      2 * Real.pi * ((k : ℝ) + 1) by linarith)))
  obtain ⟨s₁, hs₁, hs₁ne, δ, hδ, hδ0, hint, hle⟩ :=
    exists_rotating_slice hV hu (fun s hs => hD s (by linarith)) ⟨t, hne⟩ hκ (max L 0)
  have hp := isPeriodicField_of_mem hu
  have hwu := hrot (u s₁) δ ((hp.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    (hp.periodic s₁) hs₁ne hδ hδ0 hint hle
  have hwp := hL s₁ ((le_max_left _ _).trans hs₁)
  -- the field of degree `k + 1`
  let P : CylinderField := fun s t => leftMode σ m s t * ∏ i, (discPoint s t - z i)
  have hM := isPeriodicField_leftMode hσ hσp m
  have hPs : ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 q.2 :=
    hM.smooth.mul (contDiff_prod fun i _ => contDiff_discPoint.sub contDiff_const)
  have hPp : ∀ s, Function.Periodic (P s) 1 := fun s t => by
    simp only [P, hM.periodic s t, periodic_discPoint s t]
  have hPne : ∀ s > -(5 / 2 : ℝ), ∀ t, P s t ≠ 0 := fun s hs t => by
    refine mul_ne_zero (leftMode_ne_zero σ m s t) (Finset.prod_ne_zero_iff.2 fun i _ h => ?_)
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_discPoint, hz, Real.exp_eq_exp] at this
    nlinarith [Real.pi_pos]
  have hPd : ∀ s t, dbarField P s t = -(σ t : ℂ) * P s t := fun s t => by
    have hq : DifferentiableAt ℂ (fun w : ℂ => ∏ i, (w - z i)) (discPoint s t) := by fun_prop
    obtain ⟨h1, h2, h3⟩ := dbarField_comp_discPoint hq
    rw [dbarField_mul (hasDerivAt_leftMode_fst σ m s t).differentiableAt
      (hasDerivAt_leftMode_snd hσ.continuous m s t).differentiableAt
      (g := fun s t => ∏ i, (discPoint s t - z i)) h1.differentiableAt h2.differentiableAt, h3,
      dbarField_leftMode hσ.continuous, mul_zero, add_zero, mul_assoc]
  -- the quotient
  let v : CylinderField := fun s t => u s t * (P s t)⁻¹
  have hv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => v q.1 q.2) (Ioi (-(5 / 2)) ×ˢ univ) :=
    hp.smooth.contDiffOn.mul (hPs.contDiffOn.inv fun q hq => hPne q.1 hq.1 q.2)
  have hs₁0 : 0 ≤ s₁ := (le_max_right _ _).trans hs₁
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-(3 / 2)) s₁ ×ˢ Icc (0 : ℝ) 1)
    (f := fun q : ℝ × ℝ => ‖V q.1 q.2‖ + |σ q.2|)
    (hV.smooth.continuous.norm.add (hσ.continuous.comp continuous_snd).abs).continuousOn
  have hC' : ∀ s ∈ Icc (-(3 / 2)) s₁, ∀ t, ‖V s t‖ + |σ t| ≤ C := fun s hs t => by
    obtain ⟨t', ht', e⟩ := ((hV.periodic s).comp (fun L => ‖L‖) |>.add
      (hσp.comp abs)).exists_mem_Ico₀ one_pos t
    simp only [Pi.add_apply, Function.comp_apply] at e
    rw [e]
    exact (le_abs_self _).trans (hC (s, t') ⟨hs, Ico_subset_Icc_self ht'⟩)
  have hdbar : ∀ s ∈ Icc (-(3 / 2)) s₁, ∀ t, ‖dbarField v s t‖ ≤ C * ‖v s t‖ := fun s hs t => by
    have hne' := hPne s (by linarith [hs.1]) t
    have hu1 := (hp.hasDerivAt_fst s t).differentiableAt
    have hu2 := (hp.hasDerivAt_snd s t).differentiableAt
    have hPf : IsPeriodicField P := ⟨hPs, hPp⟩
    have hP1 := (hPf.hasDerivAt_fst s t).differentiableAt
    have hP2 := (hPf.hasDerivAt_snd s t).differentiableAt
    have hue : dbarField u s t = -V s t (u s t) :=
      eq_neg_of_add_eq_zero_left (hD s (by linarith [hs.1]) t)
    have key : dbarField v s t = (-V s t (u s t) + σ t * u s t) * (P s t)⁻¹ := by
      rw [dbarField_mul hu1 hu2 (g := fun s t => (P s t)⁻¹) (hP1.inv hne') (hP2.inv hne'),
        dbarField_inv hne' hP1 hP2, hPd, hue]
      field_simp
    rw [key, norm_mul, show C * ‖v s t‖ = C * ‖u s t‖ * ‖(P s t)⁻¹‖ by
      simp only [v, norm_mul, mul_assoc]]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add ((V s t).le_opNorm _) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hC' s hs t) (norm_nonneg _)))
  have hv0 : v (-(3 / 2)) = fun t => H (discPoint (-(3 / 2)) t) := funext fun t => by
    have hne' : P (-(3 / 2)) t ≠ 0 := hPne _ (by norm_num) t
    simp only [v, he t]
    field_simp
    rw [mul_comm]
  have h₀ : ∀ ε > 0, 0 ≤ regularWinding v ε (-(3 / 2)) := fun ε hε => by
    have := regularWinding_disc_nonneg (s := -(3 / 2)) hH hε
      (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))
    simpa only [regularWinding, circleDerivative, hv0] using this
  have hwv := winding_nonneg_of_nearlyHolomorphic hv
    (fun s _ t => by simp only [v, hp.periodic s t, hPp s t]) hdbar (by norm_num)
    (by linarith) h₀ fun t => mul_ne_zero (hs₁ne t) (inv_ne_zero (hPne s₁ (by linarith) t))
  have hsplit : winding (v s₁) = winding (u s₁) - winding (P s₁) := by
    refine Eq.trans (congrArg winding (funext fun t => ?_)) (winding_div
      ((hp.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
      ((hPs.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) hs₁ne
      (hPne s₁ (by linarith)))
    exact (div_eq_mul_inv _ _).symm
  rw [hsplit] at hwv
  linarith [hwp, hwu, hwv]

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
private abbrev part {n : ℕ} (a : Fin n) (x : Fin 2) : Fin (n * 2) :=
  finProdFinEquiv (a, x)

private theorem part_divNat_modNat {n : ℕ} (i : Fin (n * 2)) : part i.divNat i.modNat = i :=
  finProdFinEquiv.apply_symm_apply i

private theorem divNat_part {n : ℕ} (a : Fin n) (x : Fin 2) : (part a x).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

private theorem sum_part {β : Type*} [AddCommMonoid β] {n : ℕ} (f : Fin (n * 2) → β) :
    ∑ i, f i = ∑ a, (f (part a 0) + f (part a 1)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fin.sum_univ_two _

/-- The complex numbers of the added unknowns of a complex border. -/
def pairNumber {a : ℕ} (p : Fin (a * 2) → ℝ) (j : Fin a) : ℂ :=
  (p (part j 0) : ℂ) + (p (part j 1) : ℂ) * Complex.I

/-- Zero unknowns give the complex numbers zero. -/
theorem pairNumber_zero {a : ℕ} (j : Fin a) : pairNumber (0 : Fin (a * 2) → ℝ) j = 0 := by
  simp [pairNumber]

/-- The vectors of the border of a class combine as the complex ones. -/
theorem sum_endBorder_ψ (p : Fin ((leftDegree σ - (k + 1)).toNat * 2) → ℝ) (s t : ℝ) :
    (∑ i : Fin ((leftDegree σ - (k + 1)).toNat * 2), p i • (endBorder σ k).ψ i) s t =
      deriv (fun s' : ℝ => (Real.smoothTransition (s' + 3) : ℂ)) s *
        ∑ j, pairNumber p j * leftMode σ (k + 1 + (j : ℕ)) s t := by
  rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, sum_part]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply]
  simp only [endBorder, Border.ofComplex, Border.ψ, divNat_part, modNat_part, Fin.val_zero,
    Fin.val_one, one_ne_zero, if_true, if_false, Complex.real_smul, pairNumber]
  ring

/-- The matrix of the border of a class is zero. -/
theorem mulVec_endBorder (p : Fin (endBorder σ k).m → ℝ) : (endBorder σ k).M.mulVec p = 0 := by
  funext i
  show ∑ j : Fin (endBorder σ k).m, (endBorder σ k).M i j * p j = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  show (endBorder σ k).M i j * p j = 0
  simp [endBorder, Border.ofComplex, Border.M]
  exact Or.inl rfl

/-- The functions of the border of a class are the parts of the values far back. -/
theorem endBorder_Q_eq_iff (u : CylinderField) (y : Fin (endBorder σ k).n → ℝ) :
    (endBorder σ k).Q u = y ↔ ∀ i : Fin (k + 1 - leftDegree σ).toNat,
      u (-3) ((i : ℕ) / ((k + 1 - leftDegree σ).toNat : ℝ)) = pairNumber y i := by
  have e : ∀ i : Fin (k + 1 - leftDegree σ).toNat,
      u (-3) ((i : ℕ) / ((k + 1 - leftDegree σ).toNat : ℝ)) =
        pairNumber ((endBorder σ k).Q u) i := fun i => by
    simp only [endBorder, Border.ofComplex, Border.Q, pairNumber, divNat_part, modNat_part,
      Fin.val_zero, Fin.val_one, one_ne_zero, if_true, if_false]
    exact (Complex.re_add_im _).symm
  simp only [e]
  refine ⟨fun h i => by rw [h], fun h => funext fun i => ?_⟩
  obtain ⟨j, m, rfl⟩ : ∃ (j : Fin (k + 1 - leftDegree σ).toNat) (m : Fin 2), part j m = i :=
    ⟨i.divNat, i.modNat, part_divNat_modNat i⟩
  have h1 := congrArg Complex.re (h j)
  have h2 := congrArg Complex.im (h j)
  fin_cases m
  · simpa [pairNumber] using h1
  · simpa [pairNumber] using h2

/-- The two components of the bordered equation of a class, in complex form. -/
theorem endBorder_rows {V : ℝ → ℝ → ℂ →L[ℝ] ℂ} {u : CylinderField}
    {p : Fin ((leftDegree σ - (k + 1)).toNat * 2) → ℝ}
    (h : Border.extend (cylinderOperator V) (endBorder σ k).ψ (endBorder σ k).Q (endBorder σ k).M
      (u, p) = 0) :
    (∀ s t, cylinderOperator V u s t + deriv (fun s' : ℝ => (Real.smoothTransition (s' + 3) : ℂ)) s *
        ∑ j, pairNumber p j * leftMode σ (k + 1 + (j : ℕ)) s t = 0) ∧
      ∀ i : Fin (k + 1 - leftDegree σ).toNat,
        u (-3) ((i : ℕ) / ((k + 1 - leftDegree σ).toNat : ℝ)) = 0 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine ⟨fun s t => by rw [← sum_endBorder_ψ]; exact congrFun (congrFun h1 s) t, fun i => ?_⟩
  have e : (endBorder σ k).Q u + (endBorder σ k).M.mulVec p = 0 := h2
  rw [show (endBorder σ k).M.mulVec p = 0 from mulVec_endBorder p, add_zero,
    endBorder_Q_eq_iff] at e
  exact (e i).trans (pairNumber_zero i)

/-- The border of a class is injective on a switched equation that rotates below the class. -/
theorem endBorder_injective (hV : IsSwitched V S σ) (hk : RotatesBelow S k)
    (x : CylinderField × (Fin (endBorder σ k).m → ℝ)) (hx : x.1 ∈ cylinderFields)
    (h : Border.extend (cylinderOperator V) (endBorder σ k).ψ (endBorder σ k).Q (endBorder σ k).M x
      = 0) : x = 0 := by
  obtain ⟨u, p⟩ := x
  replace hx : u ∈ cylinderFields := hx
  obtain ⟨hσ, hσp⟩ := contDiff_of_isSwitched hV
  obtain ⟨hD, hQ⟩ := endBorder_rows h
  set a := (leftDegree σ - (k + 1)).toNat with ha
  set b := (k + 1 - leftDegree σ).toNat with hb
  set c : Fin a → ℂ := pairNumber p with hc
  have hp := isPeriodicField_of_mem hx
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (s + 3)
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hχ0 : ∀ s ≤ -3, χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ s ≥ -2, χ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
  let W : CylinderField := fun s t => ∑ j, c j * leftMode σ (k + 1 + (j : ℕ)) s t
  have hW : IsPeriodicField W :=
    ⟨ContDiff.sum fun j _ => contDiff_const.mul (isPeriodicField_leftMode hσ hσp _).smooth,
      fun s t => by simp only [W, (isPeriodicField_leftMode hσ hσp _).periodic s t]⟩
  have hWd : ∀ s t, dbarField W s t = -(σ t : ℂ) * W s t := fun s t => by
    simp only [W, dbarField, timeDerivative, circleDerivative]
    rw [deriv_fun_sum fun j _ => ((hasDerivAt_leftMode_fst σ _ s t).differentiableAt.const_mul _),
      deriv_fun_sum fun j _ =>
        ((hasDerivAt_leftMode_snd hσ.continuous _ s t).differentiableAt.const_mul _),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := dbarField_leftMode hσ.continuous (k + 1 + (j : ℕ)) s t
    simp only [dbarField, timeDerivative, circleDerivative] at this
    rw [deriv_const_mul_field, deriv_const_mul_field]
    linear_combination c j * this
  let U : CylinderField := fun s t => u s t + (χ s : ℂ) * W s t
  have hU : IsPeriodicField U :=
    ⟨hp.smooth.add (((Complex.ofRealCLM.contDiff.comp (hχs.comp contDiff_fst))).mul hW.smooth),
      fun s t => by simp only [U, hp.periodic s t, hW.periodic s t]⟩
  have hUd : ∀ s < -1, ∀ t, dbarField U s t + σ t * U s t = 0 := fun s hs t => by
    have hz := ((hχs.differentiable (by simp) s).hasDerivAt.ofReal_comp)
    have e1 : timeDerivative U s t = timeDerivative u s t +
        (((deriv χ s : ℝ) : ℂ) * W s t + (χ s : ℂ) * timeDerivative W s t) :=
      ((hp.hasDerivAt_fst s t).differentiableAt.hasDerivAt.fun_add
        (hz.fun_mul (hW.hasDerivAt_fst s t).differentiableAt.hasDerivAt)).deriv
    have e2 : circleDerivative U s t =
        circleDerivative u s t + (χ s : ℂ) * circleDerivative W s t :=
      ((hp.hasDerivAt_snd s t).differentiableAt.hasDerivAt.fun_add
        ((hW.hasDerivAt_snd s t).differentiableAt.hasDerivAt.const_mul _)).deriv
    have e3 := hD s t
    have ez : deriv (fun s' : ℝ => (Real.smoothTransition (s' + 3) : ℂ)) s =
        ((deriv χ s : ℝ) : ℂ) := hz.deriv
    rw [ez] at e3
    have e4 : cylinderOperator V u s t = dbarField u s t + σ t * u s t := by
      show _ + V s t (u s t) = _
      rw [hV.neg s hs.le t]
      rfl
    have e5 := hWd s t
    rw [e4] at e3
    simp only [dbarField] at e3 e5 ⊢
    rw [e1, e2]
    simp only [U]
    linear_combination e3 + (χ s : ℂ) * e5
  have hUg : ∀ η > 0, ∃ C : ℝ, ∀ s < (-1 : ℝ), ∀ t, ‖U s t‖ ≤ C * Real.exp (-η * s) := by
    intro η hη
    obtain ⟨C₁, hC₁⟩ := hx.2.2.2 η hη
    obtain ⟨C₂, hC₂⟩ := hU.exists_bound 3
    refine ⟨max (max C₁ C₂) 0, fun s hs t => ?_⟩
    rcases le_or_gt s (-3) with hs3 | hs3
    · simp only [U, hχ0 s hs3, Complex.ofReal_zero, zero_mul, add_zero]
      exact (hC₁ s (by linarith) t).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left (le_max_left _ _)) (Real.exp_pos _).le)
    · refine (hC₂ s t (abs_le.2 ⟨by linarith, by linarith⟩)).trans
        ((le_max_of_le_left (le_max_right C₁ C₂)).trans (le_mul_of_one_le_right (le_max_right _ _)
          (Real.one_le_exp (by nlinarith))))
  obtain ⟨f, hf, hUf⟩ := exists_disc_of_left hσ hσp hU hUd hUg
  set B : Set ℂ := Metric.ball 0 (Real.exp (2 * Real.pi * -1)) with hB
  have hmid : ∀ s, -2 ≤ s → s < -1 → ∀ t, u s t =
      leftMode σ (leftDegree σ) s t * f (discPoint s t) - W s t := fun s h2 h1 t => by
    rw [← hUf s h1 t]
    simp only [U, hχ1 s h2, Complex.ofReal_one, one_mul, add_sub_cancel_right]
  have hdχ : ∀ s > -2, deriv χ s = 0 := fun s hs =>
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs] with y hy using hχ1 y hy.le)).deriv
  have hDu : ∀ s > -2, ∀ t, cylinderOperator V u s t = 0 := fun s hs t => by
    have ez : deriv (fun s' : ℝ => (Real.smoothTransition (s' + 3) : ℂ)) s = 0 := by
      rw [show (0 : ℂ) = ((deriv χ s : ℝ) : ℂ) by rw [hdχ s hs, Complex.ofReal_zero]]
      exact ((hχs.differentiable (by simp) s).hasDerivAt.ofReal_comp).deriv
    simpa [ez] using hD s t
  have hdeg : a ≠ 0 → leftDegree σ = k + 1 + (a : ℤ) := fun h0 => by
    rw [ha] at h0 ⊢; omega
  have hWz : ∀ s t, a ≠ 0 → W s t = leftMode σ (k + 1) s t * ∑ j, c j * discPoint s t ^ (j : ℕ) :=
    fun s t _ => by
      simp only [W, leftMode_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hu0 : ∀ t, u 0 t = 0 := by
    by_cases h0 : a = 0
    · have hW0 : ∀ s t, W s t = 0 := fun s t => Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)
      have hz : ∀ i : Fin b, f (discPoint (-3) ((i : ℕ) / (b : ℝ))) = 0 := fun i => by
        have e := hUf (-3) (by norm_num) ((i : ℕ) / (b : ℝ))
        simp only [U, hW0, mul_zero, add_zero, hQ i] at e
        exact (mul_eq_zero.1 e.symm).resolve_left (leftMode_ne_zero σ _ _ _)
      have hinj : Function.Injective fun i : Fin b => discPoint (-3) ((i : ℕ) / (b : ℝ)) := by
        intro i j e
        have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 i.pos
        simp only [discPoint_eq_exp, Complex.exp_eq_exp_iff_exists_int] at e
        obtain ⟨n, hn⟩ := e
        have e' := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, add_zero, zero_add,
          sub_zero] at e'
        field_simp at e'
        have e'' : ((i : ℕ) : ℤ) = (j : ℕ) + n * b := by exact_mod_cast (by linarith [e'] :
          ((i : ℕ) : ℝ) = (j : ℕ) + n * b)
        have hn0 : n = 0 := by
          have h1 := i.2
          have h2 := j.2
          rcases lt_trichotomy n 0 with hl | rfl | hl
          · nlinarith
          · rfl
          · nlinarith
        rw [hn0] at e''
        exact Fin.ext (by omega)
      obtain ⟨H, hH, eH⟩ := exists_eq_prod_mul Metric.isOpen_ball hf _ hinj (fun i => by
        rw [mem_ball_zero_iff, norm_discPoint]
        exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])) hz
      refine eq_zero_of_rotatesBelow hV hk hx hDu (leftDegree σ) (N := b) ?_
        (fun i => discPoint (-3) ((i : ℕ) / (b : ℝ))) (fun i => norm_discPoint _ _) hH fun t => ?_
      · rw [ha] at h0; rw [hb]; omega
      · rw [hmid _ (by norm_num) (by norm_num), hW0, sub_zero, eH, mul_assoc]
    · refine eq_zero_of_rotatesBelow hV hk hx hDu (k + 1) (N := 0) (by simp) Fin.elim0
        (fun i => i.elim0) (H := fun z => z ^ a * f z - ∑ j, c j * z ^ (j : ℕ))
        ((((differentiable_pow a).differentiableOn).mul hf).sub
          (Differentiable.differentiableOn (by fun_prop))) fun t => ?_
      rw [hmid _ (by norm_num) (by norm_num), hWz _ _ h0, hdeg h0, leftMode_add,
        show ∀ g : Fin 0 → ℂ, ∏ i, g i = 1 from fun g => Fin.prod_univ_zero g]
      ring
  have hright := eq_zero_of_slice hV hp (c := -2) (by norm_num : (-2 : ℝ) < 0) hDu hu0
  have heq : ∀ z : ℂ, Real.exp (2 * Real.pi * -2) < ‖z‖ → z ∈ B →
      z ^ a * f z = ∑ j, c j * z ^ (j : ℕ) := fun z hz hzB => by
    have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz
    rw [hB, mem_ball_zero_iff] at hzB
    set s := Real.log ‖z‖ / (2 * Real.pi) with hs
    set t := Complex.arg z / (2 * Real.pi) with ht
    have e : discPoint s t = z := by
      rw [discPoint_eq_exp]
      conv_rhs => rw [← Complex.exp_log (norm_pos_iff.1 hz0)]
      congr 1
      rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im, hs, ht]
      push_cast
      field_simp
    have hs2 : -2 < s := by
      rw [hs, lt_div_iff₀ Real.two_pi_pos, Real.lt_log_iff_exp_lt hz0]
      rwa [mul_comm]
    have hs1 : s < -1 := by
      rw [hs, div_lt_iff₀ Real.two_pi_pos, Real.log_lt_iff_lt_exp hz0]
      rwa [mul_comm]
    have h1 := hmid s hs2.le hs1 t
    rw [hright s hs2 t, e] at h1
    by_cases h0 : a = 0
    · have hW0 : W s t = 0 := Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)
      rw [hW0, sub_zero, eq_comm, mul_eq_zero] at h1
      rw [h1.resolve_left (leftMode_ne_zero σ _ _ _), mul_zero]
      exact (Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)).symm
    · rw [hWz s t h0, hdeg h0, leftMode_add, e, mul_assoc, ← mul_sub, eq_comm, mul_eq_zero] at h1
      exact sub_eq_zero.1 (h1.resolve_left (leftMode_ne_zero σ _ _ _))
  have hana : EqOn (fun z => z ^ a * f z) (fun z => ∑ j, c j * z ^ (j : ℕ)) B := by
    obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, Real.exp (2 * Real.pi * -2) < ‖w‖ ∧ w ∈ B :=
      ⟨discPoint (-(3 / 2)) 0, by
        rw [norm_discPoint]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]), by
        rw [hB, mem_ball_zero_iff, norm_discPoint]
        exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])⟩
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((((differentiable_pow a).differentiableOn).mul hf).analyticOnNhd Metric.isOpen_ball)
      ((Differentiable.differentiableOn (by fun_prop)).analyticOnNhd Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected hw' ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw,
      Metric.isOpen_ball.mem_nhds hw'] with z hz hz' using heq z hz hz'
  have hball : B ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (Real.exp_pos _)
  have hc0 : ∀ j, c j = 0 := coeff_eq_zero_of_pow_mul_eq c (hf.continuousOn.continuousAt hball)
    (nhdsWithin_le_nhds (eventually_of_mem hball hana))
  have hp0 : p = 0 := funext fun i => by
    have e : pairNumber p i.divNat = 0 := hc0 i.divNat
    show p i = (0 : ℝ)
    rw [← part_divNat_modNat i]
    generalize i.modNat = m
    fin_cases m
    · simpa [pairNumber] using congrArg Complex.re e
    · simpa [pairNumber] using congrArg Complex.im e
  have hu : u = 0 := funext₂ fun s t => by
    rcases le_or_gt s (-2) with hs | hs
    · have hz : discPoint s t ∈ B := by
        rw [hB, mem_ball_zero_iff, norm_discPoint]
        exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      have e := hana hz
      simp only [hc0, zero_mul, Finset.sum_const_zero] at e
      have e' := hUf s (by linarith) t
      simp only [U, W, hc0, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at e'
      rw [e', (mul_eq_zero.1 e).resolve_left (pow_ne_zero a (discPoint_ne_zero s t)), mul_zero]
      rfl
    · exact hright s hs t
  exact Prod.ext hu hp0

end GaugeAnalysis

end
