/-
Holomorphic functions of moderate growth on the affine curve `y ^ 2 = p(x)`.
-/
import Canon.Published2.Hyperelliptic.AffineCurve
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Holomorphic functions on the affine curve `y ^ 2 = p(x)`

A holomorphic function on the affine curve that grows less than `x ^ g`, where the degree of `p` is
greater than `2 g`, is a polynomial in `x` of degree less than `g`.

## Main results

* `Published2.Hyperelliptic.exists_polynomial_of_growth`: the same for entire functions.
* `Published2.Hyperelliptic.exists_eq_eval`: the result for the affine curve.
-/

open Polynomial Set Filter Topology

namespace Published2.Hyperelliptic

/-- An entire function `f` for which `z f(z)` grows at most as `z ^ n` is a polynomial of degree
less than `n`. -/
theorem exists_polynomial_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ} {B : ℝ}
    (h : ∀ᶠ z in cocompact ℂ, ‖z‖ * ‖f z‖ ≤ B * ‖z‖ ^ n) :
    ∃ A : ℂ[X], A.degree < n ∧ ∀ z, f z = A.eval z := by
  have h₁ : ∀ᶠ z : ℂ in cocompact ℂ, 1 ≤ ‖z‖ :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1
  induction n generalizing f B with
  | zero =>
    refine ⟨0, by simp, fun z => ?_⟩
    rw [eval_zero]
    refine hf.apply_eq_of_tendsto_cocompact z ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h₂ : Tendsto (fun z : ℂ => B * ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa using ((tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop).const_mul B
    refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ h₂
    filter_upwards [h, h₁] with z hz hz'
    rw [pow_zero, mul_one] at hz
    rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans_le hz'), mul_comm]
    exact hz
  | succ n ih =>
    have hg : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
    obtain ⟨T, hT, hTe⟩ := ih hg (B := B + ‖f 0‖) (by
      filter_upwards [h, h₁] with z hz hz'
      have h₃ : z * dslope f 0 z = f z - f 0 := by
        simpa using sub_smul_dslope f 0 z
      rw [← norm_mul, h₃]
      have h₄ : ‖f z‖ ≤ B * ‖z‖ ^ n :=
        le_of_mul_le_mul_left (hz.trans_eq (by ring)) (zero_lt_one.trans_le hz')
      have h₅ : ‖f 0‖ ≤ ‖f 0‖ * ‖z‖ ^ n :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')
      linarith [norm_sub_le (f z) (f 0)])
    refine ⟨C (f 0) + X * T, ?_, fun z => ?_⟩
    · refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hm)
      rw [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
      exact (degree_lt_iff_coeff_zero _ _).1 hT k (by omega)
    · have h₃ : z * dslope f 0 z = f z - f 0 := by
        simpa using sub_smul_dslope f 0 z
      rw [eval_add, eval_C, eval_mul, eval_X, ← hTe, h₃]
      ring

variable {p : ℂ[X]} {K : affineCurve p → ℂ}

/-- A function that is holomorphic in the standard coordinates is continuous. -/
theorem continuous_of_coordinates (hp : p.Separable)
    (hK : ∀ e ∈ coordinates p, DifferentiableOn ℂ (K ∘ e.symm) e.target) : Continuous K := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨e, he, hw⟩ := exists_mem_coordinates hp w
  refine ((((hK e he).continuousOn).continuousAt (e.open_target.mem_nhds (e.map_source hw))).comp
    (e.continuousAt hw)).congr ?_
  filter_upwards [e.open_source.mem_nhds hw] with w' hw'
  exact congrArg K (e.left_inv hw')

/-- A function that is holomorphic in the standard coordinates is holomorphic along every section
`t ↦ (t, s(t))` of the projection to the plane. -/
theorem differentiableAt_section (hp : p.Separable)
    (hK : ∀ e ∈ coordinates p, DifferentiableOn ℂ (K ∘ e.symm) e.target) {s : ℂ → ℂ}
    (hs : ∀ t, (t, s t) ∈ affineCurve p) {t : ℂ} (ht : DifferentiableAt ℂ s t) :
    DifferentiableAt ℂ (fun t => K ⟨(t, s t), hs t⟩) t := by
  obtain ⟨e, he, hw⟩ := exists_mem_coordinates hp ⟨(t, s t), hs t⟩
  have hc : ContinuousAt (fun t => (⟨(t, s t), hs t⟩ : affineCurve p)) t :=
    (continuousAt_id.prodMk ht.continuousAt).codRestrict _
  have hN := hc.eventually_mem (e.open_source.mem_nhds hw)
  have h₁ : DifferentiableAt ℂ (fun t => e ⟨(t, s t), hs t⟩) t := by
    rcases he with he | he
    · exact differentiableAt_id.congr_of_eventuallyEq (hN.mono fun t' ht' => (he _ ht').1)
    · exact ht.congr_of_eventuallyEq (hN.mono fun t' ht' => (he _ ht').1)
  refine (((hK e he).differentiableAt (e.open_target.mem_nhds (e.map_source hw))).comp t
    h₁).congr_of_eventuallyEq (hN.mono fun t' ht' => ?_)
  exact congrArg K (e.left_inv ht').symm

/-- A symmetric expression in the values of a holomorphic function at the two points of the affine
curve over `t` is an entire function of `t`. -/
theorem differentiable_of_symmetric (hp : p.Separable)
    (hK : ∀ e ∈ coordinates p, DifferentiableOn ℂ (K ∘ e.symm) e.target) {r : ℂ → ℂ}
    (hr : ∀ t, (t, r t) ∈ affineCurve p) (hr' : ∀ t, (t, -r t) ∈ affineCurve p) {F : ℂ × ℂ → ℂ}
    (hF : Differentiable ℂ F) (hF' : ∀ z, F z.swap = F z) :
    Differentiable ℂ fun t => F (K ⟨(t, r t), hr t⟩, K ⟨(t, -r t), hr' t⟩) := by
  have h₁ (t : ℂ) (ht : p.eval t ≠ 0) :
      DifferentiableAt ℂ (fun t => F (K ⟨(t, r t), hr t⟩, K ⟨(t, -r t), hr' t⟩)) t := by
    let s (t' : ℂ) : ℂ := r t * (p.eval t' / p.eval t) ^ ((2 : ℕ) : ℂ)⁻¹
    have hs (t') : (t', s t') ∈ affineCurve p := by
      change (r t * _) ^ 2 = p.eval t'
      rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, show r t ^ 2 = p.eval t from hr t,
        mul_div_cancel₀ _ ht]
    have hs' (t') : (t', -s t') ∈ affineCurve p := (neg_sq _).trans (hs t')
    have hd : DifferentiableAt ℂ s t := by
      refine ((p.differentiableAt.div_const _).cpow (differentiableAt_const _) ?_).const_mul _
      rw [div_self ht]
      exact Complex.one_mem_slitPlane
    refine (hF.differentiableAt.comp t ((differentiableAt_section hp hK hs hd).prodMk
      (differentiableAt_section hp hK hs' hd.neg))).congr_of_eventuallyEq
        (Eventually.of_forall fun t' => ?_)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hr t').trans (hs t').symm) with h | h
    · have h : r t' = s t' := h
      simp only [Function.comp_apply, h]
    · have h : r t' = -s t' := h
      simp only [Function.comp_apply, h, neg_neg]
      exact hF' (_, _)
  intro t
  by_cases ht : p.eval t = 0
  · have hrt : r t = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((hr t).trans ht)
    have hc : ContinuousAt r t := by
      rw [ContinuousAt, hrt, tendsto_zero_iff_norm_tendsto_zero]
      have h₂ : Tendsto (fun t' => √‖p.eval t'‖) (𝓝 t) (𝓝 0) := by
        have h₃ : ContinuousAt (fun t' => √‖p.eval t'‖) t := by fun_prop
        simpa [ContinuousAt, ht] using h₃
      refine h₂.congr fun t' => ?_
      rw [← show r t' ^ 2 = p.eval t' from hr t', norm_pow, Real.sqrt_sq (norm_nonneg _)]
    have hKc := continuous_of_coordinates hp hK
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ?_).differentiableAt
    · have hN := (finite_setOfPred_isRoot hp.ne_zero).subset sdiff_subset (t := _ \ {t})
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hN.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with t' h₂ h₃
      exact h₁ t' fun h => h₃ ⟨h, h₂⟩
    · exact (hF.continuous.continuousAt.comp ((hKc.continuousAt.comp
        ((continuousAt_id.prodMk hc).codRestrict _)).prodMk (hKc.continuousAt.comp
          ((continuousAt_id.prodMk hc.neg).codRestrict _))))
  · exact h₁ t ht

/-- If the degree of `p` is greater than `2 g`, a holomorphic function `K` on the affine curve for
which `x K` grows at most as `x ^ g` is a polynomial in `x` of degree less than `g`. -/
theorem exists_eq_eval (hp : p.Separable) {g : ℕ} (hg : 2 * g < p.natDegree)
    (hK : ∀ e ∈ coordinates p, DifferentiableOn ℂ (K ∘ e.symm) e.target) {B : ℝ}
    (hB : ∀ᶠ t in cocompact ℂ, ∀ w : affineCurve p, w.1.1 = t → ‖t‖ * ‖K w‖ ≤ B * ‖t‖ ^ g) :
    ∃ A : ℂ[X], A.degree < g ∧ ∀ w, K w = A.eval w.1.1 := by
  choose r hr using fun t => IsAlgClosed.exists_pow_nat_eq (p.eval t) two_pos
  have hr' (t) : (t, -r t) ∈ affineCurve p := (neg_sq _).trans (hr t)
  have h₁ := differentiable_of_symmetric hp hK hr hr' (F := fun z => z.1 + z.2) (by fun_prop)
    fun z => add_comm _ _
  have h₂ := differentiable_of_symmetric hp hK hr hr' (F := fun z => (z.1 - z.2) ^ 2)
    (by fun_prop) fun z => sub_sq_comm _ _
  obtain ⟨A, hA, hA'⟩ := exists_polynomial_of_growth h₁ (n := g) (B := 2 * B) (by
    filter_upwards [hB] with t ht
    have := norm_add_le (K ⟨(t, r t), hr t⟩) (K ⟨(t, -r t), hr' t⟩)
    nlinarith [ht ⟨(t, r t), hr t⟩ rfl, ht ⟨(t, -r t), hr' t⟩ rfl, norm_nonneg t])
  obtain ⟨Q, hQ, hQ'⟩ := exists_polynomial_of_growth h₂ (n := 2 * g) (B := (2 * B) ^ 2) (by
    filter_upwards [hB, (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with t ht ht'
    have h₃ := norm_sub_le (K ⟨(t, r t), hr t⟩) (K ⟨(t, -r t), hr' t⟩)
    have h₄ : ‖t‖ * ‖K ⟨(t, r t), hr t⟩ - K ⟨(t, -r t), hr' t⟩‖ ≤ 2 * B * ‖t‖ ^ g := by
      nlinarith [ht ⟨(t, r t), hr t⟩ rfl, ht ⟨(t, -r t), hr' t⟩ rfl, norm_nonneg t]
    have h₅ := pow_le_pow_left₀ (by positivity) h₄ 2
    rw [norm_pow, pow_mul', ← mul_pow]
    refine le_trans ?_ h₅
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ ht' two_ne_zero) (by positivity))
  obtain rfl : Q = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero p.roots.toFinset ?_ fun t ht => ?_
    · rw [Multiset.toFinset_card_of_nodup (nodup_roots hp),
        splits_iff_card_roots.1 (IsAlgClosed.splits p)]
      exact hQ.trans (WithBot.coe_lt_coe.2 hg)
    · have h₀ : r t = 0 := pow_eq_zero_iff two_ne_zero |>.1
        ((hr t).trans (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht)))
      simp [← hQ', h₀]
  refine ⟨C 2⁻¹ * A, by rwa [degree_C_mul (by simp)], fun w => ?_⟩
  have h₃ : K ⟨(w.1.1, r w.1.1), hr _⟩ = K ⟨(w.1.1, -r w.1.1), hr' _⟩ := by
    simpa [sub_eq_zero] using hQ' w.1.1
  have h₄ : K w = K ⟨(w.1.1, r w.1.1), hr _⟩ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (w.2.trans (hr w.1.1).symm) with h | h
    · exact congrArg K (Subtype.ext (Prod.ext rfl h))
    · exact h₃ ▸ congrArg K (Subtype.ext (Prod.ext rfl h))
  rw [eval_mul, eval_C, ← hA', ← h₃, ← two_mul, inv_mul_cancel_left₀ two_ne_zero, h₄]

end Published2.Hyperelliptic
