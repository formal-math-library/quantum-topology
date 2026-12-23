/-
The section of Ahlfors and Weill on the disc.
-/
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.Kleinian.Schwarzian.LinearEquation
import Canon.Lemmas.Kleinian.Schwarzian.Reflection
import Canon.Lemmas.Kleinian.Schwarzian.SphereInjective
import Canon.Lemmas.MeasurableRiemannMapping.NormalisedSolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The Ahlfors–Weill theorem for a function analytic on the closed disc

If `p` is analytic on a disc larger than the unit disc and `(1 - |z|²)² |p z| ≤ 2 k < 2` inside,
the extended quotient of two solutions of `η'' + (p / 2) η = 0` is a local homeomorphism of the
sphere, hence a homeomorphism.  So the normalised solution with the coefficient
`discCoefficient p` is holomorphic and univalent on the disc, with Schwarzian derivative `p`.

## Main results

* `Kleinian.Schwarzian.exists_normalised_schwarzian`
-/

open Complex Filter Function Matrix Metric OnePoint Set StableMappingClass.Moduli Topology
open Kleinian.Deformation TopologicalRecursion
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Schwarzian

variable {p η₁ η₂ : ℂ → ℂ} {R k : ℝ}

/-- The matrix of the inversion of the sphere. -/
def inversion : SL(2, ℂ) :=
  ⟨!![0, I; I, 0], by rw [Matrix.det_fin_two_of]; simp⟩

/-- The inversion of the sphere on a finite non-zero point. -/
theorem moebiusHomeomorph_inversion_coe {z : ℂ} (hz : z ≠ 0) :
    moebiusHomeomorph inversion (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [moebiusHomeomorph_apply, moebiusAtInfinity_coe_of_ne (by simp [inversion, hz])]
  simp [moebiusMap, inversion]
  field_simp

/-- The inversion of the sphere sends `0` to `∞`. -/
theorem moebiusHomeomorph_inversion_zero :
    moebiusHomeomorph inversion ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [moebiusHomeomorph_apply, moebiusAtInfinity_coe, if_pos (by simp [inversion])]

/-- A map of the sphere which is, in the coordinates of two homeomorphisms, a `C¹` map with
positive Jacobian at a point is a homeomorphism near it. -/
theorem exists_chart {G : OnePoint ℂ → OnePoint ℂ} (A B : OnePoint ℂ ≃ₜ OnePoint ℂ)
    {f : ℂ → ℂ} {w₀ : ℂ} (hf : ContDiffAt ℝ 1 f w₀)
    (hpos : normSq (wirtingerBar f w₀) < normSq (wirtinger f w₀))
    (heq : ∀ᶠ w : ℂ in 𝓝 w₀, G (A (w : OnePoint ℂ)) = B ((f w : ℂ) : OnePoint ℂ)) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) (OnePoint ℂ),
      A w₀ ∈ e.source ∧ EqOn G e e.source := by
  have hdet : (fderiv ℝ f w₀).det ≠ 0 := by rw [det_fderiv]; linarith
  set L : ℂ ≃L[ℝ] ℂ :=
    (LinearMap.equivOfDetNeZero (fderiv ℝ f w₀ : ℂ →ₗ[ℝ] ℂ) hdet).toContinuousLinearEquiv
  have hL : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ f w₀ := ContinuousLinearMap.ext fun v => rfl
  have hd : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) w₀ := hL ▸ (hf.differentiableAt one_ne_zero).hasFDerivAt
  set φ := hf.toOpenPartialHomeomorph f hd one_ne_zero
  obtain ⟨W, hW, hWo, hw₀⟩ := _root_.eventually_nhds_iff.1 heq
  set c := (OnePoint.isOpenEmbedding_coe (X := ℂ)).toOpenPartialHomeomorph
  have hcs : c.source = univ := by simp [c]
  have hct : c.target = range OnePoint.some := by simp [c]
  have hcw : ∀ w : ℂ, c.symm (w : OnePoint ℂ) = w := fun w => c.left_inv (hcs ▸ mem_univ w)
  refine ⟨(((A.symm.toOpenPartialHomeomorph.trans c.symm).trans
      (φ.restrOpen W hWo)).trans c).trans B.toOpenPartialHomeomorph, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restrOpen_source, mem_inter_iff, mem_preimage, Function.comp_apply,
      A.symm_apply_apply, hct, hcs, hcw]
    simp [φ, hw₀, hf.mem_toOpenPartialHomeomorph_source hd one_ne_zero]
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restrOpen_source, mem_inter_iff, mem_preimage, Function.comp_apply,
      hct, hcs] at hx
    obtain ⟨⟨⟨⟨-, w, hw⟩, -, hxW⟩, -⟩, -⟩ := hx
    obtain rfl : x = A w := by rw [hw, A.apply_symm_apply]
    rw [A.symm_apply_apply, hcw] at hxW
    rw [hW w hxW]
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, A.symm_apply_apply, hcw]
    rfl

/-- The quotient rule for the two Wirtinger derivatives. -/
theorem wirtinger_div {N D : ℂ → ℂ} {z : ℂ} (hN : ContDiffAt ℝ 1 N z) (hD : ContDiffAt ℝ 1 D z)
    (h0 : D z ≠ 0) :
    wirtinger (fun u => N u / D u) z = (D z * wirtinger N z - N z * wirtinger D z) / D z ^ 2 ∧
      wirtingerBar (fun u => N u / D u) z =
        (D z * wirtingerBar N z - N z * wirtingerBar D z) / D z ^ 2 ∧
      ContDiffAt ℝ 1 (fun u => N u / D u) z := by
  have hq : ContDiffAt ℝ 1 (fun u => N u / D u) z := hN.mul (hD.inv h0)
  have hev : (fun u => N u / D u * D u) =ᶠ[𝓝 z] N :=
    (hD.continuousAt.eventually_ne h0).mono fun u hu => div_mul_cancel₀ _ hu
  obtain ⟨e1, e2⟩ := wirtinger_mul (hq.differentiableAt one_ne_zero)
    (hD.differentiableAt one_ne_zero)
  obtain ⟨c1, c2⟩ := wirtinger_congr hev
  rw [c1] at e1
  rw [c2] at e2
  refine ⟨?_, ?_, hq⟩
  · rw [e1]
    field_simp
    ring
  · rw [e2]
    field_simp
    ring

/-- The sense-preserving condition for a quotient with cross products `c` and `d * c`. -/
theorem normSq_lt_of_cross {N D : ℂ → ℂ} {z c d : ℂ} (hN : ContDiffAt ℝ 1 N z)
    (hD : ContDiffAt ℝ 1 D z) (h0 : D z ≠ 0) (hc : c ≠ 0) (hd : ‖d‖ < 1)
    (h1 : D z * wirtinger N z - N z * wirtinger D z = c)
    (h2 : D z * wirtingerBar N z - N z * wirtingerBar D z = d * c) :
    normSq (wirtingerBar (fun u => N u / D u) z) < normSq (wirtinger (fun u => N u / D u) z) := by
  obtain ⟨e1, e2, -⟩ := wirtinger_div hN hD h0
  rw [e1, e2, h1, h2, mul_div_assoc, map_mul]
  refine mul_lt_of_lt_one_left (normSq_pos.2 (div_ne_zero hc (pow_ne_zero 2 h0))) ?_
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg d]

namespace IsSolutionPair

open scoped Classical in
/-- The quotient of the two extensions as a map of the sphere. -/
def sphereMap (η₁ η₂ : ℂ → ℂ) : OnePoint ℂ → OnePoint ℂ
  | .infty => ∞
  | .some z => if extend η₂ z = 0 then ∞ else ((extend η₁ z / extend η₂ z : ℂ) : OnePoint ℂ)

variable (h : IsSolutionPair p η₁ η₂ R) (hk0 : 0 ≤ k) (hk : k < 1)
  (hp : ∀ z : ℂ, ‖z‖ < 1 → (1 - ‖z‖ ^ 2) ^ 2 * ‖p z‖ ≤ 2 * k)
include h hk0 hk hp

/-- The quotient is a local homeomorphism of the sphere. -/
theorem isLocalHomeomorph_sphereMap : IsLocalHomeomorph (sphereMap η₁ η₂) := by
  have hcD := h.contDiff_extend.2
  have hcN := h.contDiff_extend.1
  refine IsLocalHomeomorph.mk _ fun x => ?_
  induction x using OnePoint.rec with
  | coe z =>
    obtain ⟨hc1, hc2⟩ := h.cross z
    have hν := norm_discCoefficient_le hk0 hp z
    by_cases hD : extend η₂ z = 0
    · have hN : extend η₁ z ≠ 0 := fun hN => by simp [hD, hN] at hc1
      refine exists_chart (Homeomorph.refl _) (moebiusHomeomorph inversion)
        (wirtinger_div hcD.contDiffAt hcN.contDiffAt hN).2.2
        (normSq_lt_of_cross hcD.contDiffAt hcN.contDiffAt hN (neg_ne_zero.2 one_ne_zero)
          (lt_of_le_of_lt hν hk) (by linear_combination -hc1) (by linear_combination -hc2)) ?_
      filter_upwards [hcN.continuous.continuousAt.eventually_ne hN] with u hu
      show (if extend η₂ u = 0 then ∞ else _) = _
      split_ifs with hu'
      · rw [hu', zero_div, moebiusHomeomorph_inversion_zero]
      · rw [moebiusHomeomorph_inversion_coe (div_ne_zero hu' hu), inv_div]
    · refine exists_chart (Homeomorph.refl _) (Homeomorph.refl _)
        (wirtinger_div hcN.contDiffAt hcD.contDiffAt hD).2.2
        (normSq_lt_of_cross hcN.contDiffAt hcD.contDiffAt hD one_ne_zero
          (lt_of_le_of_lt hν hk) hc1 (by rw [hc2, mul_one])) ?_
      filter_upwards [hcD.continuous.continuousAt.eventually_ne hD] with u hu
      exact if_neg hu
  | infty =>
    have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (zero_lt_one.trans h.one_lt)
    obtain ⟨ha₁, ha₂⟩ := h.analyticAt h0R
    obtain ⟨hc1, hc2⟩ := h.cross_outer h0R
    have hC₁ : ContDiffAt ℝ 1 (outer η₁) 0 := (wirtinger_outer (by simpa using ha₁)).2.2
    have hC₂ : ContDiffAt ℝ 1 (outer η₂) 0 := (wirtinger_outer (by simpa using ha₂)).2.2
    have hN0 : outer η₁ 0 = 1 := by simp [outer, h.initial.2.1]
    have hD0 : outer η₂ 0 = 0 := by simp [outer, h.initial.2.2.2]
    have hν : ‖outerCoefficient p 0‖ ≤ k := by
      have := hp 0 (by simp)
      simp [outerCoefficient] at this ⊢
      linarith
    obtain ⟨e, he, he'⟩ := exists_chart (G := sphereMap η₁ η₂) (moebiusHomeomorph inversion)
      (moebiusHomeomorph inversion) (wirtinger_div hC₂ hC₁ (hN0 ▸ one_ne_zero)).2.2
      (normSq_lt_of_cross hC₂ hC₁ (hN0 ▸ one_ne_zero) one_ne_zero (lt_of_le_of_lt hν hk)
        (by linear_combination -hc1) (by linear_combination -hc2)) (by
        filter_upwards [hC₁.continuousAt.eventually_ne (hN0 ▸ one_ne_zero),
          (continuous_norm (E := ℂ)).continuousAt.eventually
            (Iio_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with u hu hu1
        rcases eq_or_ne u 0 with rfl | hu0
        · rw [moebiusHomeomorph_inversion_zero, hD0, zero_div, moebiusHomeomorph_inversion_zero]
          rfl
        · rw [moebiusHomeomorph_inversion_coe hu0]
          have hgt : ¬‖u⁻¹‖ ≤ 1 := by
            rw [norm_inv, not_le]
            exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hu0, hu1⟩
          show (if extend η₂ u⁻¹ = 0 then ∞ else _) = _
          simp only [extend, if_neg hgt, inv_inv]
          split_ifs with hu'
          · rw [(mul_eq_zero.1 hu').resolve_left (inv_ne_zero hu0), zero_div,
              moebiusHomeomorph_inversion_zero]
          · have h2 : outer η₂ u ≠ 0 := fun e => hu' (by rw [e, mul_zero])
            rw [moebiusHomeomorph_inversion_coe (div_ne_zero h2 hu), inv_div,
              mul_div_mul_left _ _ (inv_ne_zero hu0)])
    exact ⟨e, moebiusHomeomorph_inversion_zero ▸ he, he'⟩

/-- The denominator has no zero in the plane, and the quotient is a bijection of the plane. -/
theorem bijective_div : (∀ z, extend η₂ z ≠ 0) ∧
    Bijective fun z => extend η₁ z / extend η₂ z := by
  have hb := bijective_of_isLocalHomeomorph (h.isLocalHomeomorph_sphereMap hk0 hk hp)
  have hne : ∀ z : ℂ, extend η₂ z ≠ 0 := fun z hz =>
    OnePoint.coe_ne_infty z (hb.1 ((if_pos hz : sphereMap η₁ η₂ (z : OnePoint ℂ) = ∞).trans rfl))
  have hG : ∀ z : ℂ, sphereMap η₁ η₂ (z : OnePoint ℂ) =
      ((extend η₁ z / extend η₂ z : ℂ) : OnePoint ℂ) := fun z => if_neg (hne z)
  refine ⟨hne, fun a b hab => OnePoint.coe_injective (hb.1 ?_), fun y => ?_⟩
  · rw [hG, hG]
    exact congrArg OnePoint.some hab
  · obtain ⟨x, hx⟩ := hb.2 (y : OnePoint ℂ)
    induction x using OnePoint.rec with
    | infty => exact absurd hx (OnePoint.infty_ne_coe y)
    | coe z => exact ⟨z, OnePoint.coe_injective ((hG z).symm.trans hx)⟩

end IsSolutionPair

/-- **Ahlfors–Weill.**  A function analytic on the closed disc with `(1 - |z|²)² |p z| ≤ 2 k < 2`
is the Schwarzian derivative on the disc of the normalised solution with the coefficient
`discCoefficient p`, which is holomorphic there with derivative nowhere zero. -/
theorem exists_normalised_schwarzian (hk0 : 0 ≤ k) (hk : k < 1) (hR : 1 < R)
    (hd : DifferentiableOn ℂ p (ball 0 R))
    (hp : ∀ z : ℂ, ‖z‖ < 1 → (1 - ‖z‖ ^ 2) ^ 2 * ‖p z‖ ≤ 2 * k) :
    ∃ e : ℂ ≃ₜ ℂ, MeasurableRiemann.IsNormalised k e ∧
      (∀ z, wirtingerBar e z = discCoefficient p z * wirtinger e z) ∧
      DifferentiableOn ℂ e (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv e z ≠ 0 ∧ schwarzianOf (deriv e) z = p z := by
  obtain ⟨r, h1r, hrR⟩ := exists_between hR
  have hc : DifferentiableOn ℂ (fun z => -(p z / 2)) (ball 0 R) := (hd.div_const 2).neg
  obtain ⟨η₁, a₁, b₁, d₁, e₁⟩ := exists_solution hc hrR (zero_lt_one.trans h1r) 0 1
  obtain ⟨η₂, a₂, b₂, d₂, e₂⟩ := exists_solution hc hrR (zero_lt_one.trans h1r) 1 0
  have h : IsSolutionPair p η₁ η₂ r :=
    ⟨h1r, d₁, d₂, fun z hz => ⟨e₁ z hz, e₂ z hz⟩, a₁, b₁, a₂, b₂⟩
  obtain ⟨hne, hbij⟩ := h.bijective_div hk0 hk hp
  set F := fun z => extend η₁ z / extend η₂ z
  have hq := fun z => wirtinger_div (h.contDiff_extend.1.contDiffAt (x := z))
    h.contDiff_extend.2.contDiffAt (hne z)
  have hν := norm_discCoefficient_le hk0 hp
  have hpos : ∀ z, normSq (wirtingerBar F z) < normSq (wirtinger F z) := fun z =>
    normSq_lt_of_cross h.contDiff_extend.1.contDiffAt h.contDiff_extend.2.contDiffAt (hne z)
      one_ne_zero ((hν z).trans_lt hk) (h.cross z).1 ((h.cross z).2.trans (mul_one _).symm)
  have hbel : ∀ z, wirtingerBar F z = discCoefficient p z * wirtinger F z := fun z => by
    rw [(hq z).1, (hq z).2.1, (h.cross z).1, (h.cross z).2]
    ring
  have hF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.2 fun z => (hq z).2.2
  obtain ⟨e, he, hek, heb⟩ := MeasurableRiemann.exists_isNormalised hF hbij hpos hbel hν
  refine ⟨e, hek, heb, ?_, ?_⟩
  · intro z hz
    refine (differentiableAt_of_wirtingerBar_eq_zero (hek.contDiff.differentiable one_ne_zero z)
      ?_).differentiableWithinAt
    rw [heb, discCoefficient, if_pos (mem_ball_zero_iff.1 hz).le, zero_mul]
  intro z hz
  have hzr : z ∈ ball (0 : ℂ) r := ball_subset_ball h1r.le hz
  obtain ⟨ha₁, ha₂⟩ := h.analyticAt hzr
  have hη₂ : η₂ z ≠ 0 := by
    simpa [extend, (mem_ball_zero_iff.1 hz).le] using hne z
  set c := (F 1 - F 0)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (sub_ne_zero.2 fun h01 => one_ne_zero (hbij.1 h01))
  have hev : ⇑e =ᶠ[𝓝 z] fun w => (c * (η₁ w / η₂ w) + -(c * F 0)) / (0 * (η₁ w / η₂ w) + 1) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [he, c, F, extend, if_pos (mem_ball_zero_iff.1 hw).le]
    ring
  have hfa : AnalyticAt ℂ (fun w => η₁ w / η₂ w) z := ha₁.div ha₂ hη₂
  have hW : wronskian η₁ η₂ z = 1 := h.wronskian_eq_one hzr
  have hdq : HasDerivAt (fun w => η₁ w / η₂ w) (1 / η₂ z ^ 2) z :=
    (ha₁.differentiableAt.hasDerivAt.div ha₂.differentiableAt.hasDerivAt hη₂).congr_deriv
      (by rw [← hW, wronskian]; ring)
  have hq' : deriv (fun w => η₁ w / η₂ w) z ≠ 0 := by
    rw [hdq.deriv]
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 hη₂)
  refine ⟨?_, ?_⟩
  · rw [hev.deriv_eq,
      show (fun w => (c * (η₁ w / η₂ w) + -(c * F 0)) / (0 * (η₁ w / η₂ w) + 1)) =
        fun w => c * (η₁ w / η₂ w) + -(c * F 0) by simp,
      ((hdq.const_mul c).add_const _).deriv]
    exact mul_ne_zero hc0 (hdq.deriv ▸ hq')
  · rw [schwarzianOf_congr hev, schwarzianOf_moebius_comp (by simpa using hc0) hfa hq' (by simp),
      schwarzianOf_div ?_ ?_ hη₂ (hW ▸ one_ne_zero)]
    · filter_upwards [isOpen_ball.mem_nhds hzr] with w hw using h.analyticAt hw
    · filter_upwards [isOpen_ball.mem_nhds hzr] with w hw using h.equation w hw

end Kleinian.Schwarzian
