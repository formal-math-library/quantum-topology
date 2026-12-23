/-
The conormal moved out by the flow, in the coordinates at the ends.
-/
import Canon.Lemmas.Analysis.DerivBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The end of the displaced conormal in coordinates

The point `(t, v)` of the conormal shifted along the velocity and moved out by the time `τ` has
the coordinates `(t, 0, τ + log (1 + |v|²) / 2, v / (√(1 + |v|²) + 1))`.  For
`v = e^{σ + iφ - τ}` these differ from `(t, 0, σ, e^{iφ})` by a term that decays like `e^{-σ}`
with all derivatives.

## Main definitions

* `ConifoldTransition.endPoint`, `ConifoldTransition.endLimit`: the two points.

## Main results

* `ConifoldTransition.derivBoundOn_endDeviation`: the decay.
* `DerivBoundOn.exp_clm`: the derivatives of the exponential of a linear form.
* `DerivBoundOn.fderiv_add_periodic`: derivatives of a linear map plus a periodic one.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

universe u

namespace DerivBoundOn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The exponential of a linear form is bounded by itself in all orders. -/
theorem exp_clm (L : E →L[ℝ] ℝ) (N : ℕ) (S : Set E) :
    DerivBoundOn N (fun x => Real.exp (L x)) (fun x => Real.exp (L x)) S := by
  refine comp (Φ := Real.exp) isOpen_univ (subset_univ _) isOpen_univ Subset.rfl
    Real.contDiff_exp.contDiffOn L.contDiff.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
    (v := Real.exp) (fun y _ => (Real.exp_pos y).le) (K := 1) (fun x _ => by simp)
    (iff_forall.2 fun k _ => ⟨1, fun y _ => ?_⟩) (fderiv_clm L S)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, Real.abs_exp, one_mul]

/-- A linear map plus a map invariant under translations with compact fundamental domain has
bounded derivatives of positive order. -/
theorem fderiv_add_periodic (L : E →L[ℝ] F) {p : E → F} (hp : ContDiff ℝ ∞ p) {K : Set E}
    (hK : IsCompact K) {S : Set E} (hcover : ∀ x ∈ S, ∃ τ, x - τ ∈ K ∧ ∀ y, p (y + τ) = p y)
    (N : ℕ) : DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ (fun x => L x + p x)) S := by
  have hfun : _root_.fderiv ℝ (fun x => L x + p x) = fun x => L + _root_.fderiv ℝ p x :=
    funext fun x => by
      rw [fderiv_fun_add L.differentiableAt (hp.differentiable (by simp) x), L.fderiv]
  rw [hfun]
  refine of_invariant isOpen_univ
    (contDiff_const.add (hp.fderiv_right (m := ∞) (by simp))).contDiffOn hK (subset_univ _)
    fun x hx => ?_
  obtain ⟨τ, hτ, hinv⟩ := hcover x hx
  refine ⟨τ, hτ, fun y => ?_⟩
  rw [← fderiv_comp_add_right, show (fun z => p (z + τ)) = p from funext hinv]

end DerivBoundOn

namespace ConifoldTransition

/-- The coordinates of the point `(t, v)` of the shifted conormal moved out by the time `τ`. -/
def endPoint (τ : ℝ) (x : ℝ × ℂ) : ℝ × ℂ × ℝ × ℂ :=
  (x.1, 0, τ + log (1 + ‖x.2‖ ^ 2) / 2, (√(1 + ‖x.2‖ ^ 2) + 1)⁻¹ • x.2)

/-- The point `(θ, 0, 0, e^{iφ})` of the unit conormal. -/
def endLimit (x : ℝ × ℝ × ℝ) : ℝ × ℂ × ℝ × ℂ :=
  (x.1, 0, 0, Complex.exp (x.2.1 * Complex.I))

theorem endPoint_periodic (τ t : ℝ) (v : ℂ) :
    endPoint τ (t + 2 * π, v) = endPoint τ (t, v) + (2 * π, 0, 0, 0) := by
  simp [endPoint]

theorem endPoint_eq_add (τ : ℝ) (x : ℝ × ℂ) :
    endPoint τ x = endPoint 0 x + (0, 0, τ, 0) := by
  simp [endPoint, add_comm]

theorem contDiff_endPoint (τ : ℝ) : ContDiff ℝ ∞ (endPoint τ) := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℂ => 1 + ‖x.2‖ ^ 2 :=
    contDiff_const.add (contDiff_snd.norm_sq ℝ)
  have h0 : ∀ x : ℝ × ℂ, (1 : ℝ) + ‖x.2‖ ^ 2 ≠ 0 := fun x => by positivity
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℂ => (√(1 + ‖x.2‖ ^ 2) + 1)⁻¹ :=
    ((h.sqrt h0).add contDiff_const).inv fun x => by positivity
  exact contDiff_fst.prodMk (contDiff_const.prodMk
    ((contDiff_const.add ((h.log h0).div_const 2)).prodMk (hs.smul contDiff_snd)))

/-- The radial coordinate is at least `τ` and the last one is in the open disc. -/
theorem endPoint_bounds (τ : ℝ) (x : ℝ × ℂ) :
    τ ≤ (endPoint τ x).2.2.1 ∧ ‖(endPoint τ x).2.2.2‖ < 1 := by
  refine ⟨le_add_of_nonneg_right (div_nonneg (log_nonneg ?_) two_pos.le), ?_⟩
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · simp only [endPoint]
    rw [norm_smul, norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity), mul_one]
    have h : ‖x.2‖ ≤ √(1 + ‖x.2‖ ^ 2) := le_sqrt_of_sq_le (by linarith)
    linarith

/-- The last coordinate determines `v`. -/
theorem endPoint_left_inverse (τ : ℝ) (x : ℝ × ℂ) :
    (2 / (1 - ‖(endPoint τ x).2.2.2‖ ^ 2)) • (endPoint τ x).2.2.2 = x.2 := by
  simp only [endPoint]
  have hr : √(1 + ‖x.2‖ ^ 2) ^ 2 = 1 + ‖x.2‖ ^ 2 := sq_sqrt (by positivity)
  have hr0 : 0 < √(1 + ‖x.2‖ ^ 2) := by positivity
  generalize √(1 + ‖x.2‖ ^ 2) = r at hr hr0
  have h : 1 - ‖(r + 1)⁻¹ • x.2‖ ^ 2 = 2 / (r + 1) := by
    rw [norm_smul, norm_of_nonneg (by positivity), mul_pow]
    field_simp
    linear_combination hr
  rw [h, smul_smul]
  convert one_smul ℝ x.2 using 2
  field_simp

/-- The coordinates are an immersion. -/
theorem injective_fderiv_endPoint (τ : ℝ) (x : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (endPoint τ) x) := by
  set G : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ := fun y => (y.1, (2 / (1 - ‖y.2.2.2‖ ^ 2)) • y.2.2.2) with hG
  have hid : G ∘ endPoint τ = id := funext fun y => Prod.ext rfl (endPoint_left_inverse τ y)
  have hne : 1 - ‖(endPoint τ x).2.2.2‖ ^ 2 ≠ 0 := by
    nlinarith [(endPoint_bounds τ x).2, norm_nonneg (endPoint τ x).2.2.2]
  have hGd : DifferentiableAt ℝ G (endPoint τ x) := by
    have hz : ContDiff ℝ ∞ fun y : ℝ × ℂ × ℝ × ℂ => y.2.2.2 := contDiff_snd.snd.snd
    have h1 : DifferentiableAt ℝ (fun y : ℝ × ℂ × ℝ × ℂ => 2 / (1 - ‖y.2.2.2‖ ^ 2))
        (endPoint τ x) :=
      ((contDiff_const.contDiffAt (n := ∞)).div
        ((contDiff_const.sub (hz.norm_sq ℝ)).contDiffAt) hne).differentiableAt (by simp)
    exact differentiableAt_fst.prodMk (h1.smul (hz.differentiable (by simp) _))
  have h := fderiv_comp x hGd ((contDiff_endPoint τ).differentiable (by simp) x)
  rw [hid, fderiv_id] at h
  intro a b hab
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at ha hb
  rw [ha, hb, hab]

/-- The deviation of the end point from its limit as a function of `φ` and `r = e^{τ - σ}`. -/
def endDeviation (p : ℝ × ℝ) : ℝ × ℂ × ℝ × ℂ :=
  (0, 0, log (1 + p.2 ^ 2) / 2,
    ((√(1 + p.2 ^ 2) + p.2)⁻¹ - 1) • Complex.exp (p.1 * Complex.I))

theorem sqrt_add_pos (r : ℝ) : 0 < √(1 + r ^ 2) + r := by
  have h : |r| < √(1 + r ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg r) (by linarith)
  linarith [neg_abs_le r]

/-- The end point at `v = e^{σ + iφ - τ}`. -/
theorem endPoint_exp (τ θ φ σ : ℝ) :
    endPoint τ (θ, exp (-τ) • Complex.exp (σ + φ * Complex.I)) =
      endLimit (θ, φ, σ) + (0, 0, σ, 0) + endDeviation (φ, exp τ * exp (-σ)) := by
  have hv : exp (-τ) • Complex.exp (σ + φ * Complex.I) =
      (exp τ * exp (-σ))⁻¹ • Complex.exp (φ * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← Complex.real_smul, smul_smul, mul_inv,
      ← exp_neg, ← exp_neg, neg_neg]
  have hs : σ = τ - log (exp τ * exp (-σ)) := by
    rw [← exp_add, log_exp]
    ring
  have hr0 : 0 < exp τ * exp (-σ) := by positivity
  generalize exp τ * exp (-σ) = r at hv hs hr0
  have hsq : (1 : ℝ) + r⁻¹ ^ 2 = (1 + r ^ 2) / r ^ 2 := by field_simp; ring
  have hn : ‖r⁻¹ • Complex.exp (φ * Complex.I)‖ = r⁻¹ := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_of_nonneg (by positivity)]
  rw [hv]
  simp only [endPoint, endLimit, endDeviation, hn, hsq, Prod.mk_add_mk, add_zero, zero_add]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · show τ + log ((1 + r ^ 2) / r ^ 2) / 2 = σ + log (1 + r ^ 2) / 2
    rw [log_div (by positivity) (by positivity), log_pow, hs]
    push_cast
    ring
  · show (√((1 + r ^ 2) / r ^ 2) + 1)⁻¹ • r⁻¹ • Complex.exp (φ * Complex.I) = _
    rw [sqrt_div' _ (sq_nonneg r), sqrt_sq hr0.le, smul_smul, sub_smul, one_smul, add_sub_cancel]
    congr 1
    have h := sqrt_add_pos r
    field_simp

/-- The deviation decays like `e^{-σ}`, with all derivatives. -/
theorem derivBoundOn_endDeviation (τ : ℝ) (N : ℕ) :
    DerivBoundOn N (fun x : ℝ × ℝ × ℝ => exp (-x.2.2))
      (fun x => endDeviation (x.2.1, exp τ * exp (-x.2.2))) {x | 0 ≤ x.2.2} := by
  have hGc : ContDiff ℝ ∞ endDeviation := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 + p.2 ^ 2 :=
      contDiff_const.add (contDiff_snd.pow 2)
    have h0 : ∀ p : ℝ × ℝ, (1 : ℝ) + p.2 ^ 2 ≠ 0 := fun p => by positivity
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (√(1 + p.2 ^ 2) + p.2)⁻¹ - 1 :=
      (((h.sqrt h0).add contDiff_snd).inv fun p => (sqrt_add_pos p.2).ne').sub contDiff_const
    have he : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (p.1 * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
    exact contDiff_const.prodMk (contDiff_const.prodMk
      (((h.log h0).div_const 2).prodMk (hs.smul he)))
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  set P : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0
  set J : ℝ →L[ℝ] ℝ × ℝ := exp τ • ContinuousLinearMap.inr ℝ ℝ ℝ
  have hg : ContDiff ℝ ∞ fun x => J (exp (L x)) := J.contDiff.comp L.contDiff.exp
  have hdec : ∀ M, DerivBoundOn M (fun x => exp (L x)) (fun x => J (exp (L x))) {x | 0 ≤ x.2.2} :=
    fun M => DerivBoundOn.clm isOpen_univ (subset_univ _) J L.contDiff.exp.contDiffOn
      (DerivBoundOn.exp_clm L M _)
  set box : Set (ℝ × ℝ) := univ ×ˢ Icc 0 (exp τ)
  have hw1 : ∀ x ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}, exp (L x) ≤ 1 := fun x hx =>
    exp_le_one_iff.2 (by simpa [L] using hx)
  have hbox : ∀ M, DerivBoundOn M (fun _ => 1) endDeviation box := fun M =>
    DerivBoundOn.of_invariant isOpen_univ hGc.contDiffOn (isCompact_Icc.prod isCompact_Icc)
      (subset_univ (Icc 0 (2 * π) ×ˢ Icc 0 (exp τ))) fun p hp => by
      refine ⟨(toIcoDiv two_pi_pos 0 p.1 * (2 * π), 0), ⟨?_, ?_⟩, fun y => ?_⟩
      · have h := toIcoMod_mem_Ico two_pi_pos 0 p.1
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
        exact Ico_subset_Icc_self h
      · simpa using hp.2
      · simp [endDeviation, add_mul, Complex.exp_add]
        left
        rw [mul_assoc]
        exact Complex.exp_int_mul_two_pi_mul_I _
  have h := DerivBoundOn.comp_add_sub_comp (b := P) (g := fun x => J (exp (L x)))
    (w := fun x => exp (L x)) isOpen_univ (subset_univ _) isOpen_univ (subset_univ box)
    (convex_univ.prod (convex_Icc _ _)) P.contDiff.contDiffOn hg.contDiffOn
    (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun x _ => ⟨mem_univ _, by simp [P, (exp_pos τ).le]⟩)
    (fun x hx => ⟨mem_univ _, by
      simpa [P, J] using ⟨(mul_nonneg (exp_pos τ).le (exp_pos (L x)).le),
        mul_le_of_le_one_right (exp_pos τ).le (hw1 x hx)⟩⟩)
    (fun x _ => (exp_pos _).le) hw1 (N := N) (DerivBoundOn.fderiv_clm P _) (hdec _)
    endDeviation hGc.contDiffOn (hbox _)
  refine h.congr_eventuallyEq fun x _ => Filter.Eventually.of_forall fun y => ?_
  simp [P, J, L, endDeviation]

end ConifoldTransition
