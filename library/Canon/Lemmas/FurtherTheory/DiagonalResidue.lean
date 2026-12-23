/-
Residues against the lattice kernel at a point where a difference of exponentials vanishes too.
-/
import Canon.Lemmas.ChernSimons.ExpKernelResidue

/-!
# Residues on the diagonal

Against `1 / (1 - exp (-2πi w))` the residue at the origin of an odd function is half its residue.
So the residue of a Gaussian over `exp (c (z - w)) - exp (-c (z - w))` and the kernels of `z` and
`w`, taken in `z` and then in `w` at the origin, changes its sign with the order of the variables.

## Main results

* `FurtherTheory.residue_odd_div_expKernel`
* `FurtherTheory.two_pi_I_sq_mul_residue_residue_diagonal`
-/

noncomputable section

open Complex Filter TopologicalRecursion Topology
open scoped Real

namespace FurtherTheory

open ChernSimons

/-- The residue at a simple zero of the denominator. -/
theorem residue_div_of_hasDerivAt {g D : ℂ → ℂ} {a d : ℂ} (hg : AnalyticAt ℂ g a)
    (hD : AnalyticAt ℂ D a) (h0 : D a = 0) (hd : HasDerivAt D d a) (hne : d ≠ 0) :
    residue (fun w => g w / D w) a = g a / d := by
  have hK : AnalyticAt ℂ (dslope D a) a := by
    obtain ⟨s, hs⟩ := hD
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have hKa : dslope D a a = d := by rw [dslope_same, hd.deriv]
  have he : (fun w => g w / D w) =ᶠ[𝓝[≠] a] fun w => g w / dslope D a w / (w - a) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [dslope_of_ne _ hw, slope_def_field, h0, sub_zero, div_div_eq_mul_div, div_div,
      mul_div_mul_right _ _ (sub_ne_zero.2 hw)]
  rw [residue_congr he, residue_div_sub (g := fun w => g w / dslope D a w)
    (hg.div hK (hKa ▸ hne)), hKa]

/-- Against the lattice kernel the residue of an odd function at the origin is half its residue. -/
theorem residue_odd_div_expKernel {F : ℂ → ℂ} (hF : MeromorphicAt F 0) (hodd : ∀ w, F (-w) = -F w) :
    2 * π * I * residue (fun w => F w / (1 - exp (-(2 * π * I) * w))) 0 = π * I * residue F 0 := by
  set G : ℂ → ℂ := fun w => F w / (1 - exp (-(2 * π * I) * w)) with hG
  have hmer : MeromorphicAt G 0 := by
    refine hF.div (AnalyticAt.meromorphicAt ?_)
    fun_prop
  have hmer' : MeromorphicAt (fun w => -G (-w)) 0 :=
    (MeromorphicAt.comp_analyticAt (f := G) (by simpa using hmer) analyticAt_id.neg).neg
  have hneg : residue (fun w => -G (-w)) 0 = residue G 0 := by
    have h := residue_comp_mul_deriv (ψ := fun w => -w) (b := 0) (a := 0) analyticAt_id.neg neg_zero
      (by simp) hmer
    simpa using h
  have hsum : (fun w => G w + -G (-w)) =ᶠ[𝓝[≠] 0] F := by
    have hd : HasDerivAt (fun w : ℂ => 1 - exp (-(2 * π * I) * w)) (2 * π * I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(2 * π * I))).cexp.const_sub 1
    filter_upwards [hd.eventually_ne (c := 0) two_pi_I_ne_zero] with w hw
    have e : exp (2 * π * I * w) = (exp (-(2 * π * I * w)))⁻¹ := by
      rw [← exp_neg, neg_neg]
    simp only [hG, hodd, mul_neg, neg_mul, neg_neg]
    rw [neg_mul] at hw
    rw [e]
    have h0 := exp_ne_zero (-(2 * π * I * w))
    generalize exp (-(2 * π * I * w)) = y at *
    rw [neg_div, neg_neg, show 1 - y⁻¹ = -(1 - y) / y by field_simp; ring]
    field_simp
    ring
  have hdouble : residue G 0 + residue G 0 = residue F 0 := by
    conv_lhs => arg 2; rw [← hneg]
    rw [← residue_add hmer hmer', residue_congr hsum]
  rw [← hdouble]
  ring

/-- A difference of exponentials has at the origin a simple zero. -/
theorem hasDerivAt_exp_sub_exp_neg (c : ℂ) :
    HasDerivAt (fun w : ℂ => exp (c * w) - exp (-(c * w))) (2 * c) 0 := by
  have h : ∀ b : ℂ, HasDerivAt (fun w : ℂ => exp (b * w)) b 0 := fun b => by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).cexp
  simpa [two_mul] using (h c).fun_sub (h (-c))

/-- On the diagonal the residue in one variable and then in the other. -/
theorem two_pi_I_sq_mul_residue_residue_diagonal (b : ℂ) {c : ℂ} (hc : c ≠ 0) :
    (2 * π * I) ^ 2 * residue (fun w : ℂ => residue (fun z => exp (b * (z ^ 2 + w ^ 2)) /
      (exp (c * (z - w)) - exp (-(c * (z - w)))) /
        ((1 - exp (-(2 * π * I) * z)) * (1 - exp (-(2 * π * I) * w)))) 0) 0 =
      -(π * I / (2 * c)) := by
  set F : ℂ → ℂ := fun w => exp (b * w ^ 2) / (exp (-c * w) - exp (-(-c * w))) with hF
  have hD : AnalyticAt ℂ (fun w : ℂ => exp (-c * w) - exp (-(-c * w))) 0 := by fun_prop
  have hmer : MeromorphicAt F 0 :=
    (AnalyticAt.meromorphicAt (by fun_prop)).div hD.meromorphicAt
  have hinner : (fun w : ℂ => residue (fun z => exp (b * (z ^ 2 + w ^ 2)) /
      (exp (c * (z - w)) - exp (-(c * (z - w)))) /
        ((1 - exp (-(2 * π * I) * z)) * (1 - exp (-(2 * π * I) * w)))) 0) =ᶠ[𝓝[≠] 0]
      fun w => (2 * π * I)⁻¹ * (F w / (1 - exp (-(2 * π * I) * w))) := by
    filter_upwards [(hasDerivAt_exp_sub_exp_neg (-c)).eventually_ne (c := 0) (by simpa using hc)]
      with w hw
    have hne : exp (c * (0 - w)) - exp (-(c * (0 - w))) ≠ 0 := by
      convert hw using 3 <;> ring_nf
    have hg : AnalyticAt ℂ (fun z => exp (b * (z ^ 2 + w ^ 2)) /
        (exp (c * (z - w)) - exp (-(c * (z - w)))) / (1 - exp (-(2 * π * I) * w))) 0 := by
      refine AnalyticAt.div_const ?_
      refine AnalyticAt.fun_div ?_ ?_ hne <;> fun_prop
    have h := two_pi_I_mul_residue_expKernel (δ := 0) 0 (by simp) hg
    simp only [sub_zero] at h
    rw [eq_inv_mul_iff_mul_eq₀ two_pi_I_ne_zero]
    refine Eq.trans ?_ (h.trans ?_)
    · refine congrArg _ (congrArg₂ _ (funext fun z => ?_) rfl)
      rw [div_div _ _ (1 - exp (-(2 * π * I) * z)), mul_comm (1 - exp (-(2 * π * I) * w))]
    · rw [hF]
      ring_nf
  have hres : residue F 0 = 1 / (2 * -c) := by
    refine (residue_div_of_hasDerivAt (g := fun w => exp (b * w ^ 2)) (by fun_prop) hD (by simp)
      (hasDerivAt_exp_sub_exp_neg (-c)) (mul_ne_zero two_ne_zero (neg_ne_zero.2 hc))).trans ?_
    simp
  have hodd : ∀ w, F (-w) = -F w := fun w => by
    simp only [hF, neg_sq, neg_mul, mul_neg, neg_neg]
    rw [← neg_sub, div_neg]
  have hker : MeromorphicAt (fun w => F w / (1 - exp (-(2 * π * I) * w))) 0 :=
    hmer.div (AnalyticAt.meromorphicAt (by fun_prop))
  rw [residue_congr hinner, residue_const_mul hker,
    pow_two, mul_assoc, mul_inv_cancel_left₀ two_pi_I_ne_zero, residue_odd_div_expKernel hmer hodd,
    hres]
  ring

end FurtherTheory

end
