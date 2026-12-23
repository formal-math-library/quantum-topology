/-
Division of a map of the plane by its zeros, under the Cauchy integral.
-/
import Canon.Lemmas.FloerAnalysis.TR.CauchyKernel

/-!
# Division by zeros

A map `v` of class `C¹` of the plane into a complex Banach space, with compact support, is the
Cauchy integral of `∂v/∂x + i ∂v/∂y`.  If it vanishes at the points of a finite set and `p` is the
polynomial with these zeros, `v / p` is the Cauchy integral of the quotient by `p`.

## Main results

* `HolomorphicCurve.integral_dbar`: the Cauchy integral.
* `HolomorphicCurve.smul_eq_integral_div`: the quotient.
-/

open MeasureTheory Set Filter
open scoped Topology Real

noncomputable section

namespace HolomorphicCurve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `∂f/∂x + i ∂f/∂y`. -/
def dbar (f : ℂ → F) (z : ℂ) : F := fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I

/-- The polynomial whose zeros are the points of a finite set. -/
def zeroPolynomial (S : Finset ℂ) (z : ℂ) : ℂ := ∏ s ∈ S, (z - s)

theorem zeroPolynomial_insert {S : Finset ℂ} {a : ℂ} (ha : a ∉ S) (z : ℂ) :
    zeroPolynomial (insert a S) z = (z - a) * zeroPolynomial S z :=
  Finset.prod_insert ha

theorem zeroPolynomial_ne_zero {S : Finset ℂ} {z : ℂ} (hz : z ∉ S) : zeroPolynomial S z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hs h => hz (sub_eq_zero.1 h ▸ hs)

/-- **The Cauchy integral.** -/
theorem integral_dbar [CompleteSpace F] {v : ℂ → F} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (z : ℂ) : ∫ ζ, (z - ζ)⁻¹ • dbar v ζ = (2 * π : ℝ) • v z := by
  have h1 := FloerAnalysis.integral_inv_smul_dbar (v := fun w => v (z + w))
    (hv.comp (contDiff_const.add contDiff_id)) (hc.comp_homeomorph (Homeomorph.addLeft z))
  simp only [fderiv_comp_add_left, add_zero] at h1
  have h2 := integral_add_left_eq_self (μ := volume) (fun ζ => (ζ - z)⁻¹ • dbar v ζ) z
  simp only [add_sub_cancel_left, dbar] at h2
  rw [h1] at h2
  have h3 : ∀ ζ, (z - ζ)⁻¹ • dbar v ζ = -((ζ - z)⁻¹ • dbar v ζ) := fun ζ => by
    rw [← neg_smul, ← inv_neg, neg_sub]
  simp only [h3, integral_neg]
  exact (congrArg Neg.neg h2.symm).trans (by rw [neg_smul, neg_neg])

/-- The derivative times the Cauchy kernel is integrable. -/
theorem integrable_dbar {v : ℂ → F} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (z : ℂ) :
    Integrable fun ζ => (z - ζ)⁻¹ • dbar v ζ := by
  have h1 := hv.continuous_fderiv one_ne_zero
  have h2 : Continuous (dbar v) :=
    (h1.clm_apply continuous_const).add ((h1.clm_apply continuous_const).const_smul _)
  have h3 : HasCompactSupport (dbar v) := hc.mono' fun z hz => by
    by_contra h
    exact hz (by simp [dbar, fderiv_of_notMem_tsupport ℝ h])
  have h4 := (FloerAnalysis.locallyIntegrable_inv.integrable_smul_right_of_hasCompactSupport
    (h2.comp (continuous_const.sub continuous_id)) (h3.comp_homeomorph
      (Homeomorph.subLeft z))).comp_sub_left z
  simpa using h4

/-- **Division by zeros.**  If the Cauchy integral of `b` vanishes at the points of a finite set,
its quotient by the polynomial with these zeros is the Cauchy integral of the quotient. -/
theorem integral_div {b : ℂ → F} (hb : ∀ z, Integrable fun ζ => (z - ζ)⁻¹ • b ζ) (S : Finset ℂ)
    (hS : ∀ s ∈ S, ∫ ζ, (s - ζ)⁻¹ • b ζ = 0) {z : ℂ} (hz : z ∉ S) :
    Integrable (fun ζ => (z - ζ)⁻¹ • (zeroPolynomial S ζ)⁻¹ • b ζ) ∧
      ∫ ζ, (z - ζ)⁻¹ • b ζ =
        zeroPolynomial S z • ∫ ζ, (z - ζ)⁻¹ • (zeroPolynomial S ζ)⁻¹ • b ζ := by
  induction S using Finset.induction_on generalizing z with
  | empty => simpa [zeroPolynomial] using hb z
  | insert a S ha ih =>
    have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self a S)
    have hS' : ∀ s ∈ S, ∫ ζ, (s - ζ)⁻¹ • b ζ = 0 := fun s hs => hS s (Finset.mem_insert_of_mem hs)
    obtain ⟨i1, e1⟩ := ih hS' fun h => hz (Finset.mem_insert_of_mem h)
    obtain ⟨i2, e2⟩ := ih hS' ha
    rw [hS a (Finset.mem_insert_self a S)] at e2
    have e3 := (smul_eq_zero.1 e2.symm).resolve_left (zeroPolynomial_ne_zero ha)
    have hae : ∀ᵐ ζ : ℂ, (z - ζ)⁻¹ • (zeroPolynomial (insert a S) ζ)⁻¹ • b ζ =
        (z - a)⁻¹ • ((z - ζ)⁻¹ • (zeroPolynomial S ζ)⁻¹ • b ζ -
          (a - ζ)⁻¹ • (zeroPolynomial S ζ)⁻¹ • b ζ) := by
      filter_upwards [(toFinite {z, a}).countable.ae_notMem volume] with ζ hζ
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hζ
      have h1 : z - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ.1)
      have h2 : a - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ.2)
      have h3 : z - a ≠ 0 := sub_ne_zero.2 hza
      have h4 : ζ - a ≠ 0 := sub_ne_zero.2 hζ.2
      rw [zeroPolynomial_insert ha, mul_inv, mul_smul, ← sub_smul, smul_smul, smul_smul, smul_smul,
        smul_smul]
      congr 1
      field_simp
      ring
    refine ⟨((i1.sub i2).smul (z - a)⁻¹).congr (hae.mono fun ζ h => h.symm), ?_⟩
    rw [integral_congr_ae hae, integral_smul, integral_sub i1 i2, e3, sub_zero, e1,
      zeroPolynomial_insert ha, smul_smul]
    congr 1
    have h3 : z - a ≠ 0 := sub_ne_zero.2 hza
    field_simp

/-- **The quotient of a map by some of its zeros** is a Cauchy integral. -/
theorem smul_eq_integral_div [CompleteSpace F] {v : ℂ → F} (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) (S : Finset ℂ) (hS : ∀ s ∈ S, v s = 0) {z : ℂ} (hz : z ∉ S) :
    (2 * π : ℝ) • v z =
      zeroPolynomial S z • ∫ ζ, (z - ζ)⁻¹ • (zeroPolynomial S ζ)⁻¹ • dbar v ζ := by
  rw [← integral_dbar hv hc]
  exact (integral_div (integrable_dbar hv hc) S (fun s hs => by
    rw [integral_dbar hv hc, hS s hs, smul_zero]) hz).2

end HolomorphicCurve
