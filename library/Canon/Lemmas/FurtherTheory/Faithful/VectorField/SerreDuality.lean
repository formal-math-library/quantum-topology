/-
Multiplicative functions with given simple poles on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeDecomposition
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Pole
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrix
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Multiplicative
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Serre duality for multiplicative functions

Numbers attached to finitely many points of different orbits are the residues of a multiplicative
function with phases `F⁻¹` when the weighted sum of the values of every holomorphic one-form with
phases `F` vanishes.

## Main definitions

* `FurtherTheory.Faithful.phaseRep`: the representation on the complex numbers by phases.

## Main results

* `FurtherTheory.Faithful.exists_residues`: Serre duality.
* `FurtherTheory.Faithful.exists_isMultiplicative_of_sum_eq_zero`: the same with divisors.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {F : Γ →* Circle} {S : Finset ℂ} {c : ℂ → ℂ}

/-- Phases as a unitary representation on the complex numbers. -/
def phaseRep (F : Γ →* Circle) : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun γ := ⟨LinearEquiv.smulOfNeZero ℂ ℂ (F γ : ℂ) (Circle.coe_ne_zero _), fun z => by
    rw [LinearEquiv.smulOfNeZero_apply, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]⟩
  map_one' := by ext; simp
  map_mul' γ δ := by ext; simp [mul_assoc]

/-- The representation multiplies with the phases. -/
theorem phaseRep_apply (γ : Γ) (z : ℂ) : phaseRep F γ z = F γ * z :=
  rfl

/-- A function with phases `F⁻¹` that is smooth but for simple poles with given residues, and whose
derivative `∂̄` is smooth. -/
theorem exists_polarPart (h : IsProperCocompact ι) (hU : ∀ x ∈ S, x ∈ upperHalfPlaneSet)
    (hS : ∀ x ∈ S, ∀ γ, moebius (ι γ) x ∈ S → γ = 1) (F : Γ →* Circle) (c : ℂ → ℂ) :
    ∃ f b : ℂ → ℂ, (∀ γ, ∀ z ∈ upperHalfPlaneSet, f (moebius (ι γ) z) = conj (F γ : ℂ) * f z) ∧
      ContDiffOn ℝ ∞ b upperHalfPlaneSet ∧ IsEquivariantForm ι (phaseRep F) b ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ S) →
        ContDiffAt ℝ ∞ f z ∧ dzbar f z = conj (b z)) ∧
      ∀ x ∈ S, ContDiffAt ℝ ∞ (fun z => f z - c x / (z - x)) x := by
  classical
  set R := phaseRep F⁻¹ with hR
  have hRa : ∀ γ z, R γ z = conj (F γ : ℂ) * z := fun γ z => by
    rw [hR, phaseRep_apply, MonoidHom.inv_apply, Circle.coe_inv_eq_conj]
  have hg : ∀ γ (i j : Fin 2), ContDiffAt ℝ ∞ (fun _ : ℝ => (ι γ).1 i j) 0 := fun _ _ _ =>
    contDiffAt_const
  have hr : ∀ γ, ContDiffAt ℝ ∞ (fun _ : ℝ => (R γ : ℂ →L[ℂ] ℂ)) 0 := fun _ => contDiffAt_const
  have he : ∀ z w : ℂ, ContDiffAt ℝ ∞ (fun y : ℂ => ((0 : ℝ), y, w)) z := fun z w => by fun_prop
  have hev : ContDiff ℝ ∞ fun L : ℂ →L[ℂ] ℂ => L 1 :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).contDiff
  -- one pole
  have h1 : ∀ x ∈ S, ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ x) →
      ContDiffAt ℝ ∞ (fun y => parametrix ι R y x) z := fun x hx z hz hne =>
    (contDiffAt_parametrix (ι := fun _ => ι) (R := fun _ => R) h hg hr hz
      (hU x hx) hne).comp z (f := fun y : ℂ => ((0 : ℝ), y, x)) (he z x)
  have h2 : ∀ x ∈ S, ∀ z ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun y => parametrixBar ι R y x 1) z := fun x hx z hz =>
    hev.contDiffAt.comp z ((contDiffAt_parametrixBar (ι := fun _ => ι) (R := fun _ => R) h hg hr hz
      (hU x hx)).comp z (f := fun y : ℂ => ((0 : ℝ), y, x)) (he z x))
  have h3 : ∀ x ∈ S, ContDiffAt ℝ ∞
      (fun y => parametrix ι R y x 1 - (Real.pi * (y - x) : ℂ)⁻¹) x := fun x hx => by
    have := hev.contDiffAt.comp x ((contDiffAt_parametrix_sub (ι := fun _ => ι) (R := fun _ => R) h
      hg hr (hU x hx) fun γ hγ => hS x hx γ (by rwa [hγ])).comp x
      (f := fun y : ℂ => ((0 : ℝ), y, x)) (he x x))
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
  refine ⟨fun z => ∑ x ∈ S, Real.pi * c x * parametrix ι R z x 1,
    fun z => conj (∑ x ∈ S, Real.pi * c x * parametrixBar ι R z x 1), fun γ z hz => ?_,
    fun z hz => ?_, fun γ z hz => ?_, fun z hz hn => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [parametrix_moebius h γ hz (hU x hx), ContinuousLinearMap.comp_apply, mul_left_comm]
    exact congrArg _ (hRa γ _)
  · exact (conjCLE.contDiff.contDiffAt.comp z (ContDiffAt.sum fun x hx =>
      contDiffAt_const.mul (h2 x hx z hz))).contDiffWithinAt
  · rw [phaseRep_apply, smul_eq_mul, ← conj_conj (deriv (moebius (ι γ)) z),
      ← conj_conj (F γ : ℂ), ← map_mul, ← map_mul, Finset.mul_sum, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
    have := DFunLike.congr_fun (parametrixBar_moebius (R := R) h γ hz (hU x hx)) 1
    rw [ContinuousLinearMap.comp_apply] at this
    rw [mul_left_comm, mul_left_comm (conj (F γ : ℂ))]
    exact congrArg _ (this.trans (hRa γ _))
  · exact ContDiffAt.sum fun x hx => contDiffAt_const.mul (hev.contDiffAt.comp z
      (h1 x hx z hz fun γ hγ => hn γ (hγ ▸ hx)))
  · rw [conj_conj]
    have hd : ∀ x ∈ S, HasFDerivAt (fun y => Real.pi * c x * parametrix ι R y x 1) _ z :=
      fun x hx => (((hev.contDiffAt.comp z (h1 x hx z hz fun γ hγ =>
        hn γ (hγ ▸ hx))).differentiableAt (by simp)).const_mul _).hasFDerivAt
    refine (dz_eq_of_hasFDerivAt (HasFDerivAt.fun_sum hd)
      (a := ∑ x ∈ S, dz (fun y => Real.pi * c x * parametrix ι R y x 1) z) fun v => ?_).2
    simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx1 := fun γ (hγ : moebius (ι γ) z = x) => hn γ (hγ ▸ hx)
    have e := (dz_clm ((Real.pi * c x : ℂ) • ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))
      ((h1 x hx z hz hx1).differentiableAt (by simp))).2
    rw [dzbar_parametrix h hz (hU x hx) hx1] at e
    rw [fderiv_apply_eq_dz]
    exact congrArg _ (congrArg _ e)
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun z => Real.pi * c x *
      (parametrix ι R z x 1 - (Real.pi * (z - x) : ℂ)⁻¹) +
        ∑ y ∈ S.erase x, Real.pi * c y * parametrix ι R z y 1)
      ((contDiffAt_const.mul (h3 x hx)).add (ContDiffAt.sum fun y hy => contDiffAt_const.mul
        (hev.contDiffAt.comp x (h1 y (Finset.mem_of_mem_erase hy) x (hU x hx) fun γ hγ => ?_))))
      (Eventually.of_forall fun z => ?_)
    · have h0 := hS x hx γ (hγ ▸ Finset.mem_of_mem_erase hy)
      rw [h0, map_one, moebius_one (hU x hx)] at hγ
      exact Finset.ne_of_mem_erase hy hγ.symm
    · have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have e : (Real.pi : ℂ) * c x * (Real.pi * (z - x) : ℂ)⁻¹ = c x / (z - x) := by
        rw [mul_inv, div_eq_mul_inv]
        field_simp
      simp only
      rw [← Finset.add_sum_erase S _ hx, mul_sub, e]
      ring

/-- **Serre duality**: numbers at finitely many points of different orbits are the residues of a
function with phases `F⁻¹` when the weighted sum of the values of every holomorphic one-form with
phases `F` vanishes. -/
theorem exists_residues (h : IsProperCocompact ι) (hU : ∀ x ∈ S, x ∈ upperHalfPlaneSet)
    (hS : ∀ x ∈ S, ∀ γ, moebius (ι γ) x ∈ S → γ = 1)
    (hc : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, φ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = F γ * φ z) →
      ∑ x ∈ S, c x * φ x = 0) :
    ∃ f : ℂ → ℂ, (∀ γ, ∀ z ∈ upperHalfPlaneSet, f (moebius (ι γ) z) = conj (F γ : ℂ) * f z) ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ S) → AnalyticAt ℂ f z) ∧
      ∀ x ∈ S, ∃ s, AnalyticAt ℂ s x ∧ ∀ z, f z = c x / (z - x) + s z := by
  have hH := isOpen_upperHalfPlaneSet
  obtain ⟨f, b, hf, hb, hbe, hfb, hfx⟩ := exists_polarPart h hU hS F c
  obtain ⟨u, a, hu, ha, hua⟩ := exists_eq_dz_add h hb hbe
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := h.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨h1, h2, h3, h4, h5⟩
  have hae : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      a (moebius (ι γ) z) * deriv (moebius (ι γ)) z = F γ * a z := fun γ z hz => by
    have e1 := hbe γ z hz
    have e2 := (hu.1.dz_moebius (hu.2.of_le (by norm_num)) γ hz).1
    rw [hua _ (moebius_mem _ hz), hua z hz, smul_add, e2, map_add, add_right_inj, smul_eq_mul,
      phaseRep_apply, mul_comm] at e1
    exact e1
  have has : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ a z := fun z hz =>
    ((ha.analyticOnNhd hH z hz).contDiffAt).restrict_scalars ℝ
  have hus : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun y => conj (u y)) z := fun z hz =>
    conjCLE.contDiff.contDiffAt.comp z (hu.2.contDiffAt (hH.mem_nhds hz))
  set q : ℂ → ℂ := fun z => f z - conj (u z) with hq
  have hqa : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ S) →
      ContDiffAt ℝ ∞ q z ∧ dzbar q z = conj (a z) := fun z hz hn => by
    obtain ⟨e1, e2⟩ := hfb z hz hn
    have e3 : q = fun w => f w + -1 * conj (u w) := funext fun w => by ring
    have e4 : DifferentiableAt ℝ (fun y => conj (u y)) z := (hus z hz).differentiableAt (by simp)
    refine ⟨e1.sub (hus z hz), ?_⟩
    rw [dzbar_eq_wirtingerBar, e3, (wirtinger_add (e1.differentiableAt (by simp))
      (e4.const_mul (-1))).2, (wirtinger_const_mul (-1) e4).2, (wirtinger_conj
      ((hu.2.contDiffAt (hH.mem_nhds hz)).differentiableAt (by simp))).2, ← dzbar_eq_wirtingerBar,
      e2, ← dz_eq_wirtinger, hua z hz, map_add]
    ring
  have hqγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, q (moebius (ι γ) z) = conj (F γ : ℂ) * q z :=
    fun γ z hz => by
      have := hu.1 γ z hz
      simp only [hq]
      rw [hf γ z hz, this, Pi.zero_apply, zero_add, phaseRep_apply, map_mul, mul_sub]
  have hqx : ∀ x ∈ S, ContDiffAt ℝ ∞ (fun z => q z - c x / (z - x)) x := fun x hx =>
    ((hfx x hx).sub (hus x (hU x hx))).congr_of_eventuallyEq (Eventually.of_forall fun z => by
      simp only [hq]; ring)
  have hoff : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ y in 𝓝[≠] z, y ∈ upperHalfPlaneSet ∧
      ∀ δ, moebius (ι δ) y ∉ S := fun z hz => by
    filter_upwards [(Finset.eventually_all S).2 fun x hx => eventually_moebius_ne h (hU x hx) hz,
      mem_nhdsWithin_of_mem_nhds (hH.mem_nhds hz)] with y hy hyU
    exact ⟨hyU, fun δ hδ => (hy _ hδ).2 δ rfl⟩
  -- the holomorphic part vanishes
  have key : ∫ z, χ z • (a z * conj (a z)) = 0 := by
    have := (hχ.integral_eq_residue h hU hS (a := fun z => a z * q z)
      (D := fun z => a z * conj (a z))
      (c := fun x z => a z * (c x + (z - x) * (q z - c x / (z - x)))) (fun z hz hn => ?_)
      (fun z hz hn γ => ?_) (fun x hx => ?_) fun x hx => ?_).2
    · rw [this, Finset.sum_congr rfl fun x _ => show a x * (c x + (x - x) * (q x - c x / (x - x))) =
        c x * a x by ring, hc a ha hae, smul_zero]
    · refine ⟨((has z hz).mul (hqa z hz hn).1).of_le (by norm_num), ?_⟩
      have e1 := ha.differentiableAt (hH.mem_nhds hz)
      rw [dzbar_eq_wirtingerBar, (wirtinger_mul (e1.restrictScalars ℝ)
        ((hqa z hz hn).1.differentiableAt (by simp))).2, (wirtinger_of_differentiableAt e1).2,
        zero_mul, zero_add, ← dzbar_eq_wirtingerBar, (hqa z hz hn).2]
    · have e1 : (F γ : ℂ) * conj (F γ : ℂ) = 1 := by
        rw [mul_conj, normSq_eq_norm_sq, Circle.norm_coe]; simp
      rw [smul_eq_mul, hqγ γ z hz]
      linear_combination conj (F γ : ℂ) * q z * hae γ z hz + a z * q z * e1
    · exact ((has x (hU x hx)).mul (contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).mul
        (hqx x hx)))).of_le (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have := sub_ne_zero.2 hz
      rw [smul_eq_mul]
      field_simp
      ring
  have ha0 : ∀ z ∈ upperHalfPlaneSet, a z = 0 := fun z hz => by
    have e1 : ∫ z, χ z * ‖a z‖ ^ 2 = 0 := by
      refine ofReal_injective ((integral_ofReal (f := fun z => χ z * ‖a z‖ ^ 2)).symm.trans
        (Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) key))
      simp only [mul_conj, normSq_eq_norm_sq, real_smul]
      exact ofReal_mul _ _
    have e2 := hχ.eq_zero_of_integral (η := fun z => ‖a z‖ ^ 2) (ha.continuousOn.norm.pow 2)
      (fun z _ => sq_nonneg _) (fun γ z hz h0 => ?_) e1 hz
    · simpa using e2
    · have e3 := hae γ z hz
      have e4 : a (moebius (ι γ) z) = 0 := by simpa using h0
      rw [e4, zero_mul, eq_comm, mul_eq_zero, or_iff_right (Circle.coe_ne_zero _)] at e3
      simp [e3]
  have hqd : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ S) → DifferentiableAt ℂ q z :=
    fun z hz hn => differentiableAt_of_dzbar_eq_zero ((hqa z hz hn).1.differentiableAt (by simp))
      (by rw [(hqa z hz hn).2, ha0 z hz, map_zero])
  refine ⟨q, hqγ, fun z hz hn => ?_, fun x hx => ⟨fun z => q z - c x / (z - x), ?_, fun z => by
    ring⟩⟩
  · refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (hoff z hz)] with y hy
    rcases eq_or_ne y z with rfl | hne
    · exact hqd y hz hn
    · exact hqd y (hy hne).1 (hy hne).2
  · refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (hqx x hx).continuousAt
    filter_upwards [hoff x (hU x hx), self_mem_nhdsWithin] with y hy hne
    exact (hqd y hy.1 hy.2).sub ((differentiableAt_const _).div
      (differentiableAt_id.sub_const x) (sub_ne_zero.2 hne))

/-- **Serre duality with divisors**: when the weighted sum of the values of every holomorphic
one-form with phases `F` at finitely many points of different orbits vanishes, with all weights
different from zero, there is a function with phases `F⁻¹` that has simple poles at the points and
no other poles up to translations. -/
theorem exists_isMultiplicative_of_sum_eq_zero (h : IsProperCocompact ι)
    (hU : ∀ x ∈ S, x ∈ upperHalfPlaneSet) (hS : ∀ x ∈ S, ∀ γ, moebius (ι γ) x ∈ S → γ = 1)
    (hS0 : S.Nonempty) (hc0 : ∀ x ∈ S, c x ≠ 0)
    (hc : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, φ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = F γ * φ z) →
      ∑ x ∈ S, c x * φ x = 0) :
    ∃ D f, IsMultiplicative ι F⁻¹ D f ∧ (∀ x ∈ S, D x = -1) ∧
      ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + ∑ x ∈ S, orbitDivisor ι x z := by
  obtain ⟨f, hf, hfa, hfx⟩ := exists_residues h hU hS hc
  have hx : ∀ x ∈ S, MeromorphicAt f x ∧ meromorphicOrderAt f x = (-1 : ℤ) := fun x hx => by
    obtain ⟨s, hs, hfs⟩ := hfx x hx
    have hm : MeromorphicAt f x := by
      rw [funext hfs]
      exact ((MeromorphicAt.const (c x) x).fun_div (MeromorphicAt.id x |>.fun_sub
        (MeromorphicAt.const x x))).fun_add hs.meromorphicAt
    refine ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨fun z => c x + (z - x) * s z,
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hs), by simpa using hc0 x hx,
      ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have := sub_ne_zero.2 hz
    rw [hfs z, zpow_neg_one, smul_eq_mul]
    field_simp
  have hm : MeromorphicOn f upperHalfPlaneSet := fun z hz => by
    by_cases hn : ∀ γ, moebius (ι γ) z ∉ S
    · exact (hfa z hz hn).meromorphicAt
    · push Not at hn
      obtain ⟨γ, hγ⟩ := hn
      have h1 := ((hx _ hγ).1.comp_analyticAt (analyticAt_moebius (ι γ) hz).1)
      have h2 := (MeromorphicAt.const (F γ : ℂ) z).mul h1
      refine h2.congr ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
      rw [Pi.mul_apply, Function.comp_apply, hf γ w hw, ← mul_assoc, mul_conj, normSq_eq_norm_sq,
        Circle.norm_coe]
      simp
  have hM : IsMultiplicative ι F⁻¹ (fun z => (meromorphicOrderAt f z).untop₀) f := by
    refine ⟨hm, fun γ z hz => ?_, fun z hz => ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
      rw [hf γ w hw, MonoidHom.inv_apply, Circle.coe_inv_eq_conj]
    · obtain ⟨x, hxS⟩ := hS0
      exact (WithTop.coe_untop₀_of_ne_top (hm.meromorphicOrderAt_ne_top_of_isPreconnected
        (convex_halfSpace_im_gt 0).isPreconnected (hU x hxS) hz (by rw [(hx x hxS).2]; simp))).symm
  have hD : ∀ x ∈ S, (meromorphicOrderAt f x).untop₀ = -1 := fun x hxS => by
    rw [(hx x hxS).2]
    rfl
  refine ⟨_, f, hM, hD, fun z hz => ?_⟩
  have h0 : ∀ x ∈ S, 0 ≤ orbitDivisor ι x z := fun x _ => orbitDivisor_nonneg x z
  by_cases hn : ∀ γ, moebius (ι γ) z ∉ S
  · refine add_nonneg ?_ (Finset.sum_nonneg h0)
    exact WithTop.untop₀_nonneg.2 (hfa z hz hn).meromorphicOrderAt_nonneg
  · push Not at hn
    obtain ⟨γ, hγ⟩ := hn
    have h1 := Finset.single_le_sum h0 hγ
    rw [orbitDivisor_of_mem (exists_moebius_symm hz ⟨γ, rfl⟩)] at h1
    have h2 := hD _ hγ
    rw [hM.divisor_moebius γ hz] at h2
    omega

/-- A point where all holomorphic one-forms with phases `F` vanish is the simple pole of a function
with phases `F⁻¹`. -/
theorem exists_isMultiplicative_of_eq_zero (h : IsProperCocompact ι) {x : ℂ}
    (hx : x ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι γ) x = x → γ = 1)
    (hc : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, φ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = F γ * φ z) →
      φ x = 0) :
    ∃ D f, IsMultiplicative ι F⁻¹ D f ∧ D x = -1 ∧
      ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι x z := by
  obtain ⟨D, f, hf, h1, h2⟩ := exists_isMultiplicative_of_sum_eq_zero (S := {x}) (c := 1) h
    (by simpa) (by simpa) (by simp) (by simp) fun φ h1 h2 => by simp [hc φ h1 h2]
  exact ⟨D, f, hf, h1 x (by simp), by simpa using h2⟩

/-- Two points of different orbits where the values of all holomorphic one-forms with phases `F`
have one ratio are the simple poles of a function with phases `F⁻¹`. -/
theorem exists_isMultiplicative_of_add_eq_zero (h : IsProperCocompact ι) {x y : ℂ}
    (hx : x ∈ upperHalfPlaneSet) (hy : y ∈ upperHalfPlaneSet) (hxy : ¬∃ γ, moebius (ι γ) x = y)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, φ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = F γ * φ z) →
      a * φ x + b * φ y = 0) :
    ∃ D f, IsMultiplicative ι F⁻¹ D f ∧ D x = -1 ∧ D y = -1 ∧
      ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι x z + orbitDivisor ι y z := by
  classical
  have hne : x ≠ y := fun e => hxy ⟨1, by rw [map_one, moebius_one hx, e]⟩
  have hU : ∀ z ∈ ({x, y} : Finset ℂ), z ∈ upperHalfPlaneSet := fun z hz => by
    obtain rfl | rfl : z = x ∨ z = y := by simpa using hz
    exacts [hx, hy]
  have hS : ∀ z ∈ ({x, y} : Finset ℂ), ∀ γ, moebius (ι γ) z ∈ ({x, y} : Finset ℂ) → γ = 1 :=
    fun z hz γ hγ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hγ
      obtain rfl | rfl := hz <;> obtain hγ | hγ := hγ
      · exact hfree γ _ hx hγ
      · exact absurd ⟨γ, hγ⟩ hxy
      · exact absurd (exists_moebius_symm hy ⟨γ, hγ⟩) hxy
      · exact hfree γ _ hy hγ
  obtain ⟨D, f, hf, h1, h2⟩ := exists_isMultiplicative_of_sum_eq_zero
    (c := fun z => if z = x then a else b) h hU hS (by simp)
    (fun z _ => by split_ifs <;> assumption) fun φ h1 h2 => by
      simpa [Finset.sum_pair hne, hne.symm] using hc φ h1 h2
  refine ⟨D, f, hf, h1 x (by simp), h1 y (by simp), fun z hz => ?_⟩
  simpa [Finset.sum_pair hne, add_assoc] using h2 z hz

end FurtherTheory.Faithful
