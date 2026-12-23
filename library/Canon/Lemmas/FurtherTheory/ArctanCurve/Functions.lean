/-
Two functions on the sphere that the inversion inverts.
-/
import Canon.Lemmas.FurtherTheory.SphereForms
import Canon.Lemmas.StatementNotions.EynardOrantin.Plane

/-!
# The functions `m² = (s² - i) / (1 - i s²)` and `ℓ = (1 - i s) / (s - i)` on the sphere

Up to constants `u = (log m²) / 2` is `i arctan s²` and `v = log ℓ` is `-2i arctan s`.  The
inversion `s ↦ 1 / s` inverts both functions, and `u` is ramified at `0` and `∞`.

## Main definitions

* `FurtherTheory.ArctanCurve.x`, `FurtherTheory.ArctanCurve.ℓ`: the functions.

## Main results

* `FurtherTheory.ArctanCurve.du_eq`, `FurtherTheory.ArctanCurve.dv_eq`: the differentials.
* `FurtherTheory.ArctanCurve.mem_ramification_iff`: the ramification points.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold OnePoint ContDiff

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The sphere has no cycles. -/
abbrev noCycles : Fin 0 → ℝ → OnePoint ℂ := Fin.elim0

/-- The function `m²`. -/
def x (p : OnePoint ℂ) : ℂ :=
  p.elim Complex.I fun s => (s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2)

/-- The function `ℓ`. -/
def ℓ (p : OnePoint ℂ) : ℂ := p.elim (-Complex.I) fun s => (1 - Complex.I * s) / (s - Complex.I)

/-- The inversion inverts `m²`. -/
theorem x_sphereInv (p : OnePoint ℂ) : x (sphereInv p) = (x p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty => simp [x]
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · simp [x]
    · rw [sphereInv_coe_of_ne hs]
      show (s⁻¹ ^ 2 - Complex.I) / (1 - Complex.I * s⁻¹ ^ 2) =
        ((s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2))⁻¹
      rw [inv_div, show s⁻¹ ^ 2 - Complex.I = (1 - Complex.I * s ^ 2) / s ^ 2 by field_simp,
        show 1 - Complex.I * s⁻¹ ^ 2 = (s ^ 2 - Complex.I) / s ^ 2 by field_simp]
      exact div_div_div_cancel_right₀ (pow_ne_zero 2 hs) _ _

/-- The inversion inverts `ℓ`. -/
theorem ℓ_sphereInv (p : OnePoint ℂ) : ℓ (sphereInv p) = (ℓ p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty => simp [ℓ]
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · simp [ℓ]
    · rw [sphereInv_coe_of_ne hs]
      show (1 - Complex.I * s⁻¹) / (s⁻¹ - Complex.I) = ((1 - Complex.I * s) / (s - Complex.I))⁻¹
      rw [inv_div, show s⁻¹ - Complex.I = (1 - Complex.I * s) / s by field_simp,
        show 1 - Complex.I * s⁻¹ = (s - Complex.I) / s by field_simp]
      exact div_div_div_cancel_right₀ hs _ _

/-- The inversion of the sphere is holomorphic. -/
theorem contMDiff_sphereInv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω sphereInv := fun p => by
  refine contMDiffAt_iff.2 ⟨continuous_sphereInv.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
  induction p using OnePoint.rec with
  | infty =>
    refine contDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show chartZero (sphereInv (sphereInv (w : OnePoint ℂ))) = w
    rw [sphereInv_sphereInv, chartZero_coe]
  | coe a =>
    rcases eq_or_ne a 0 with rfl | ha
    · refine contDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      show (extChartAt 𝓘(ℂ) (sphereInv ((0 : ℂ) : OnePoint ℂ))) (sphereInv (w : OnePoint ℂ)) = w
      rw [sphereInv_zero]
      show chartZero (sphereInv (sphereInv (w : OnePoint ℂ))) = w
      rw [sphereInv_sphereInv, chartZero_coe]
    · rw [SphereForms.extChartAt_coe]
      refine (contDiffAt_inv ℂ (n := ω) ha).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds ha] with w hw
      show (extChartAt 𝓘(ℂ) (sphereInv (a : OnePoint ℂ))) (sphereInv (w : OnePoint ℂ)) = w⁻¹
      rw [sphereInv_coe_of_ne ha, sphereInv_coe_of_ne hw]
      exact chartZero_coe _

/-- The differential of `u`. -/
def dx (p : OnePoint ℂ) : ℂ := p.elim 0 fun s => 2 * Complex.I * s / (1 + s ^ 4)

/-- The differential of `v`. -/
def dy (p : OnePoint ℂ) : ℂ := p.elim (2 * Complex.I) fun s => -2 * Complex.I / (1 + s ^ 2)

/-- In the coordinate at infinity `du` changes its sign. -/
theorem chartCoeff_dx_infty :
    chartCoeff dx (∞ : OnePoint ℂ) = fun w => -(2 * Complex.I * w / (1 + w ^ 4)) := by
  funext w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [chartCoeff_infty_zero]
    simp [dx]
  · rw [chartCoeff_infty _ hw]
    show -(2 * Complex.I * w⁻¹ / (1 + w⁻¹ ^ 4)) / w ^ 2 = _
    rw [show 1 + w⁻¹ ^ 4 = (1 + w ^ 4) / w ^ 4 by field_simp; ring]
    rcases eq_or_ne (1 + w ^ 4) 0 with h | h
    · simp [h]
    · field_simp

/-- In the coordinate at infinity `dv` changes its sign. -/
theorem chartCoeff_dy_infty :
    chartCoeff dy (∞ : OnePoint ℂ) = fun w => 2 * Complex.I / (1 + w ^ 2) := by
  funext w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [chartCoeff_infty_zero]
    simp [dy]
  · rw [chartCoeff_infty _ hw]
    show -(-2 * Complex.I / (1 + w⁻¹ ^ 2)) / w ^ 2 = _
    rw [show 1 + w⁻¹ ^ 2 = (1 + w ^ 2) / w ^ 2 by field_simp; ring]
    rcases eq_or_ne (1 + w ^ 2) 0 with h | h
    · simp [h]
    · field_simp

/-- The differential of `u` is analytic at `0` and has a simple zero there. -/
theorem isDeckInvolution_neg (k : ℂ) (hk : k ≠ 0) :
    IsDeckInvolution (fun s => k * s / (1 + s ^ 4)) 0 fun s => -s := by
  have h1 : HasDerivAt (fun s : ℂ => k * s / (1 + s ^ 4)) k 0 := by
    refine (((hasDerivAt_id (0 : ℂ)).const_mul k).div
      (((hasDerivAt_id (0 : ℂ)).pow 4).const_add 1) (by simp)).congr_deriv ?_
    simp
  refine ⟨neg_zero, analyticAt_id.neg, by simp, Eventually.of_forall fun z => ?_,
    AnalyticAt.div (by fun_prop) (by fun_prop) (by simp), by simp, by rwa [h1.deriv]⟩
  simp only [deriv_neg'']
  rw [show (-z) ^ 4 = z ^ 4 by ring]
  ring

/-- A quotient in the logarithmic derivatives. -/
theorem div_sq_div_div {D N E k : ℂ} (h0 : D * N = -Complex.I * E) (h : D ≠ 0) (h4 : E ≠ 0) :
    k / D ^ 2 / (N / D) = k * Complex.I / E := by
  have e : D ^ 2 * (N / D) = D * N := by field_simp
  rw [div_div, e, h0, div_eq_div_iff (by simp [h4]) h4]
  linear_combination (k * E) * Complex.I_sq

/-- The logarithmic derivative of `m²` in the plane. -/
theorem logDeriv_x (a : ℂ) :
    logDeriv (fun s : ℂ => (s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2)) a / 2 = dx a := by
  show _ = 2 * Complex.I * a / (1 + a ^ 4)
  have h0 : (1 - Complex.I * a ^ 2) * (a ^ 2 - Complex.I) = -Complex.I * (1 + a ^ 4) := by
    linear_combination (a ^ 2) * Complex.I_sq
  by_cases h4 : 1 + a ^ 4 = 0
  · rw [logDeriv_apply]
    rcases mul_eq_zero.1 (h0.trans (by simp [h4])) with h | h <;> simp [h, h4]
  have h : 1 - Complex.I * a ^ 2 ≠ 0 := fun e => h4 (by simpa [e] using h0.symm)
  have h1 : HasDerivAt (fun s : ℂ => (s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2))
      (4 * a / (1 - Complex.I * a ^ 2) ^ 2) a := by
    refine ((((hasDerivAt_id a).pow 2).sub_const Complex.I).div
      ((((hasDerivAt_id a).pow 2).const_mul Complex.I).const_sub 1) h).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    congr 1
    simp
    linear_combination (-2 * a) * Complex.I_sq
  rw [logDeriv_apply, h1.deriv, div_sq_div_div h0 h h4]
  ring

/-- The logarithmic derivative of `ℓ` in the plane. -/
theorem logDeriv_ℓ (a : ℂ) :
    logDeriv (fun s : ℂ => (1 - Complex.I * s) / (s - Complex.I)) a = dy a := by
  show _ = -2 * Complex.I / (1 + a ^ 2)
  have h0 : (a - Complex.I) * (1 - Complex.I * a) = -Complex.I * (1 + a ^ 2) := by
    linear_combination a * Complex.I_sq
  by_cases h4 : 1 + a ^ 2 = 0
  · rw [logDeriv_apply]
    rcases mul_eq_zero.1 (h0.trans (by simp [h4])) with h | h <;> simp [h, h4]
  have h : a - Complex.I ≠ 0 := fun e => h4 (by simpa [e] using h0.symm)
  have h1 : HasDerivAt (fun s : ℂ => (1 - Complex.I * s) / (s - Complex.I))
      (-2 / (a - Complex.I) ^ 2) a := by
    refine ((((hasDerivAt_id a).const_mul Complex.I).const_sub 1).div
      ((hasDerivAt_id a).sub_const Complex.I) h).congr_deriv ?_
    congr 1
    simp
    linear_combination Complex.I_sq
  rw [logDeriv_apply, h1.deriv, div_sq_div_div h0 h h4]

/-- In the coordinate at infinity a function that the inversion inverts is the inverse. -/
theorem comp_extChartAt_infty {f : OnePoint ℂ → ℂ} (hf : ∀ p, f (sphereInv p) = (f p)⁻¹) :
    f ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => (f w)⁻¹ :=
  funext fun w => hf w

/-- The logarithmic derivative of such a function at infinity. -/
theorem dlog_infty {f : OnePoint ℂ → ℂ} (hf : ∀ p, f (sphereInv p) = (f p)⁻¹)
    (hd : DifferentiableAt ℂ (fun w : ℂ => f w) 0) (h0 : f (0 : ℂ) ≠ 0) :
    dlog f ∞ = -logDeriv (fun w : ℂ => f w) 0 := by
  have h : deriv (fun w : ℂ => (f w)⁻¹) 0 = -deriv (fun w : ℂ => f w) 0 / f (0 : ℂ) ^ 2 :=
    (hd.hasDerivAt.fun_inv h0).deriv
  rw [dlog, comp_extChartAt_infty hf, SphereForms.extChartAt_infty, logDeriv_apply, logDeriv_apply,
    h]
  field_simp

/-- The function `m²` is meromorphic in the plane. -/
theorem meromorphicAt_x (a : ℂ) : MeromorphicAt (fun s : ℂ => x s) a := by
  show MeromorphicAt (fun s : ℂ => (s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2)) a
  fun_prop

/-- So is `ℓ`. -/
theorem meromorphicAt_ℓ (a : ℂ) : MeromorphicAt (fun s : ℂ => ℓ s) a := by
  show MeromorphicAt (fun s : ℂ => (1 - Complex.I * s) / (s - Complex.I)) a
  fun_prop

/-- The differential of `u`. -/
theorem du_eq : (fun p => dlog x p / 2) = dx := funext fun p => by
  induction p using OnePoint.rec with
  | infty =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => (s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2)) 0 :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)
    have h := logDeriv_x 0
    rw [dlog_infty x_sphereInv hd (by simp [x]), neg_div]
    refine (congrArg Neg.neg h).trans ?_
    simp [dx]
  | coe a =>
    rw [dlog, SphereForms.extChartAt_coe]
    exact logDeriv_x a

/-- The differential of `v`. -/
theorem dv_eq : dlog ℓ = dy := funext fun p => by
  induction p using OnePoint.rec with
  | infty =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => (1 - Complex.I * s) / (s - Complex.I)) 0 :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)
    have h := logDeriv_ℓ 0
    rw [dlog_infty ℓ_sphereInv hd (by simp [ℓ])]
    refine (congrArg Neg.neg h).trans ?_
    simp [dy]
  | coe a =>
    rw [dlog, SphereForms.extChartAt_coe]
    exact logDeriv_ℓ a

/-- The function `ℓ` takes no value twice, except for the pole. -/
theorem injOn_ℓ : InjOn ℓ {((Complex.I : ℂ) : OnePoint ℂ)}ᶜ := by
  have h1 : ∀ s : ℂ, (s : OnePoint ℂ) ∈ ({((Complex.I : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) →
      s - Complex.I ≠ 0 := fun s hs h => hs (by rw [sub_eq_zero.1 h]; rfl)
  have h2 : ∀ s : ℂ, (s : OnePoint ℂ) ∈ ({((Complex.I : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) →
      ℓ s ≠ ℓ ∞ := fun s hs h => by
    have h3 : (1 - Complex.I * s) / (s - Complex.I) = -Complex.I := h
    rw [div_eq_iff (h1 s hs)] at h3
    have h4 : (2 : ℂ) = 0 := by linear_combination h3 + Complex.I_sq
    norm_num at h4
  intro p hp q hq h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe t => exact absurd h.symm (h2 t hq)
  | coe s =>
    induction q using OnePoint.rec with
    | infty => exact absurd h (h2 s hp)
    | coe t =>
      have h3 : (1 - Complex.I * s) / (s - Complex.I) = (1 - Complex.I * t) / (t - Complex.I) := h
      rw [div_eq_div_iff (h1 s hp) (h1 t hq)] at h3
      have h4 : 2 * (t - s) = 0 := by linear_combination h3 + (t - s) * Complex.I_sq
      rw [sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left two_ne_zero)]

/-- The functions are meromorphic. -/
theorem meromorphic (p : OnePoint ℂ) :
    MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [comp_extChartAt_infty x_sphereInv, comp_extChartAt_infty ℓ_sphereInv]
    exact ⟨(meromorphicAt_x _).inv, (meromorphicAt_ℓ _).inv⟩
  | coe a => exact ⟨meromorphicAt_x _, meromorphicAt_ℓ _⟩

/-- They separate all but one point. -/
theorem exists_finite_injOn : ∃ s : Set (OnePoint ℂ), s.Finite ∧ InjOn (fun p => (x p, ℓ p)) sᶜ :=
  ⟨_, finite_singleton _, fun _ hp _ hq h => injOn_ℓ hp hq (congrArg Prod.snd h)⟩

/-- The ramification points of `u`. -/
def ramification : Finset (OnePoint ℂ) :=
  Finset.cons ((0 : ℂ) : OnePoint ℂ) {(∞ : OnePoint ℂ)} (by simp)

/-- They are the zeros of `du`. -/
theorem mem_ramification_iff (p : OnePoint ℂ) : p ∈ ramification ↔
    0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / 2) p) (extChartAt 𝓘(ℂ) p p) := by
  rw [du_eq, ramification]
  induction p using OnePoint.rec with
  | infty =>
    rw [chartCoeff_dx_infty, SphereForms.extChartAt_infty, meromorphicOrderAt_pos_iff
      (f := fun w => -(2 * Complex.I * w / (1 + w ^ 4)))
      (AnalyticAt.neg (AnalyticAt.div (by fun_prop) (by fun_prop) (by simp)))]
    simp
  | coe a =>
    rw [funext (chartCoeff_coe dx a), SphereForms.extChartAt_coe]
    show _ ↔ 0 < meromorphicOrderAt (fun s : ℂ => 2 * Complex.I * s / (1 + s ^ 4)) a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [meromorphicOrderAt_pos_iff (f := fun s : ℂ => 2 * Complex.I * s / (1 + s ^ 4))
        (AnalyticAt.div (by fun_prop) (by fun_prop) (by simp))]
      simp
    · refine iff_of_false (by simp [ha]) fun h => ?_
      have h1 := (tendsto_zero_of_meromorphicOrderAt_pos h).mul
        ((Continuous.tendsto (f := fun s : ℂ => 1 + s ^ 4) (by fun_prop) a).mono_left
          nhdsWithin_le_nhds)
      have h2 : ∀ᶠ s : ℂ in 𝓝[≠] a, 1 + s ^ 4 ≠ 0 :=
        (((hasDerivAt_id a).pow 4).const_add 1).eventually_ne (by simp [ha])
      have h3 : Tendsto (fun s : ℂ => 2 * Complex.I * s) (𝓝[≠] a) (𝓝 (2 * Complex.I * a)) :=
        (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h1
      refine absurd (tendsto_nhds_unique (h1.congr' ?_) h3) (by simp [ha])
      filter_upwards [h2] with s hs
      field_simp

/-- In both charts the local involution is `z ↦ -z`. -/
theorem isDeckInvolution {p : OnePoint ℂ} (hp : p ∈ ramification) :
    IsDeckInvolution (chartCoeff (fun p => dlog x p / 2) p) (extChartAt 𝓘(ℂ) p p) fun z => -z := by
  rw [du_eq]
  rcases Finset.mem_cons.1 hp with rfl | hp
  · rw [funext (chartCoeff_coe dx 0), SphereForms.extChartAt_coe]
    exact isDeckInvolution_neg _ (by simp)
  · obtain rfl := Finset.mem_singleton.1 hp
    rw [chartCoeff_dx_infty, SphereForms.extChartAt_infty]
    convert isDeckInvolution_neg (-(2 * Complex.I)) (by simp) using 1
    funext w
    ring

/-- At the ramification points `ℓ` has neither a zero nor a pole. -/
theorem regular {p : OnePoint ℂ} (hp : p ∈ ramification) :
    AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ ℓ p ≠ 0 := by
  have h : AnalyticAt ℂ (fun s : ℂ => ℓ s) 0 :=
    AnalyticAt.div (f := fun s : ℂ => 1 - Complex.I * s) (g := fun s : ℂ => s - Complex.I)
      (by fun_prop) (by fun_prop) (by simp)
  have h0 : ℓ (0 : ℂ) ≠ 0 := by simp [ℓ]
  rcases Finset.mem_cons.1 hp with rfl | hp
  · rw [SphereForms.extChartAt_coe]
    exact ⟨h, h0⟩
  · obtain rfl := Finset.mem_singleton.1 hp
    rw [comp_extChartAt_infty ℓ_sphereInv, SphereForms.extChartAt_infty]
    exact ⟨h.inv h0, by simp [ℓ]⟩

/-- At the ramification points the differential of `v` is not zero. -/
theorem dlog_ℓ_ne_zero {p : OnePoint ℂ} (hp : p ∈ ramification) : dlog ℓ p ≠ 0 := by
  rw [dv_eq]
  rcases Finset.mem_cons.1 hp with rfl | hp
  · simp [dy]
  · obtain rfl := Finset.mem_singleton.1 hp
    simp [dy]

end FurtherTheory.ArctanCurve

end
