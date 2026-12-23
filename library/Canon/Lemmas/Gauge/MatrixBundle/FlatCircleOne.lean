/-
The cohomology of degree one of the flat bundles over the circle.
-/
import Canon.Lemmas.Gauge.MatrixBundle.FlatCircle
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The first cohomology of the flat bundle over the circle with a given holonomy

Let `P` be the flat bundle of holonomy `ρ` over the circle.  A one-form with values in the adjoint
bundle has a period, its integral around the circle; the form is exact exactly when the period is
`C - ρ⁻¹ C ρ` for an element `C` of the span of the Lie algebra.  Hence the cohomology of degree one
is the quotient of this span by the elements `C - ρ⁻¹ C ρ`, and has the dimension of the cohomology
of degree zero.

## Main definitions

* `Gauge.MatrixBundle.circleCoeff α`: the coefficient of a one-form along `t ↦ exp (i t)`.
* `Gauge.MatrixBundle.circlePeriod ρ η`: the period of a one-form with values in the adjoint bundle.
* `Gauge.MatrixBundle.flatCircleOneEquiv ρ hρ hρ'`: the cohomology of degree one.

## Main results

* `Gauge.MatrixBundle.exists_covariantExtDeriv_eq_of_circlePeriod_eq`: the criterion for exactness.
* `Gauge.MatrixBundle.finrank_twistedCohomology_one_flatCircle`: the dimension; for `SU(2)` it is
  one if `ρ` is not `1` or `-1` (`finrank_twistedCohomology_one_flatCircle_of_ne`), and three
  otherwise (`finrank_twistedCohomology_one_flatCircle_of_eq`).
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle

/-! ### One-forms on the circle -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficient of a one-form on the circle along the curve `t ↦ exp (i t)`. -/
def circleCoeff (α : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] V) (t : ℝ) : V :=
  α (Circle.exp t) ![Manifold.circleExpVelocity t]

/-- The value of an alternating one-form on a multiple of a vector. -/
theorem _root_.ContinuousAlternatingMap.map_smul_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E [⋀^Fin 1]→L[ℝ] V) (c : ℝ) (v : E) : f ![c • v] = c • f ![v] := by
  have h := f.map_smul_univ (fun _ => c) ![v]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
  exact (congrArg f (funext fun k => by fin_cases k; rfl)).trans h

/-- Two alternating one-forms on a tangent line of the circle agree if they agree on the
velocity. -/
theorem ext_circleExpVelocity {t : ℝ} {a b : TangentSpace (𝓡 1) (Circle.exp t) [⋀^Fin 1]→L[ℝ] V}
    (h : a ![Manifold.circleExpVelocity t] = b ![Manifold.circleExpVelocity t]) : a = b := by
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  obtain ⟨c, rfl⟩ := Manifold.exists_eq_smul_circleExpVelocity t v
  exact (a.map_smul_one c _).trans ((congrArg (c • ·) h).trans (b.map_smul_one c _).symm)

/-- The coefficient of a one-form is smooth where the form is. -/
theorem contDiffAt_circleCoeff {α : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] V} {t : ℝ}
    (h : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 1) (Circle.exp t) α) (range (𝓡 1))
      (extChartAt (𝓡 1) (Circle.exp t) (Circle.exp t))) : ContDiffAt ℝ ∞ (circleCoeff α) t := by
  have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, ℝ)) (f := Circle.exp)
    (Eventually.of_forall fun s => contMDiff_circleExp s) h
  rw [Manifold.formInChart_modelSpace] at h1
  simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe_symm] at h1
  let g : ℝ → ℝ [⋀^Fin 1]→L[ℝ] V := fun s => Manifold.pullback 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp α s
  have h2 : ContDiffAt ℝ ∞ g t := h1
  have h3 : ContDiffAt ℝ ∞ (fun s => g s ![1]) t :=
    (ContinuousAlternatingMap.apply ℝ ℝ V ![(1 : ℝ)]).contDiff.contDiffAt.comp t h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  refine (congrArg (α (Circle.exp s)) (funext fun k => ?_)).trans
    (Manifold.pullback_apply Circle.exp α s ![(1 : ℝ)]).symm
  fin_cases k
  rfl

/-- The velocity of `t ↦ exp (i t)` is periodic. -/
theorem _root_.Manifold.circleExpVelocity_add_two_pi (t : ℝ) :
    Manifold.circleExpVelocity (t + 2 * Real.pi) = Manifold.circleExpVelocity t := by
  have hexp : (fun s : ℝ => Circle.exp (s + 2 * Real.pi)) = Circle.exp :=
    funext Circle.exp_add_two_pi
  have h1 := congrArg (fun f : ℝ → Circle =>
    (show EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t (1 : ℝ))) hexp
  refine Eq.trans ?_ h1
  have hd : HasDerivAt (fun s : ℝ => s + 2 * Real.pi) 1 t := (hasDerivAt_id t).add_const _
  have h2 := mfderiv_comp t (Manifold.mdifferentiableAt_circleExp (t + 2 * Real.pi))
    hd.differentiableAt.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + 2 * Real.pi) t (1 : ℝ) = (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact hd.deriv
  exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L (1 : ℝ)) h2).trans
    (congrArg (fun c : ℝ => (show EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + 2 * Real.pi) c)) h3)).symm

/-- The coefficient of a one-form is periodic. -/
theorem circleCoeff_add_two_pi (α : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] V) (t : ℝ) :
    circleCoeff α (t + 2 * Real.pi) = circleCoeff α t := by
  have key : ∀ z w : Circle, z = w → ∀ u v : EuclideanSpace ℝ (Fin 1), u = v →
      α z ![u] = α w ![v] := by
    rintro z _ rfl u _ rfl
    rfl
  exact key _ _ (Circle.exp_add_two_pi t) _ _ (Manifold.circleExpVelocity_add_two_pi t)

/-! ### Primitives on an interval -/

/-- A smooth function on an open interval has the smooth primitive `t ↦ ∫ s in t₀..t, h s`. -/
theorem hasDerivAt_integral_of_contDiffOn [CompleteSpace V] {h : ℝ → V} {a b t₀ t : ℝ}
    (hh : ContDiffOn ℝ ∞ h (Ioo a b)) (h₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun u => ∫ s in t₀..u, h s) (h t) t := by
  have hsub : uIcc t₀ t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset h₀ ht
  exact intervalIntegral.integral_hasDerivAt_right (hh.continuousOn.mono hsub).intervalIntegrable
    (hh.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hh.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- This primitive is smooth. -/
theorem contDiffOn_integral_of_contDiffOn [CompleteSpace V] {h : ℝ → V} {a b t₀ : ℝ}
    (hh : ContDiffOn ℝ ∞ h (Ioo a b)) (h₀ : t₀ ∈ Ioo a b) :
    ContDiffOn ℝ ∞ (fun u => ∫ s in t₀..u, h s) (Ioo a b) := by
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun u => ∫ s in t₀..u, h s) (h t) t := fun _ ht =>
    hasDerivAt_integral_of_contDiffOn hh h₀ ht
  exact (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
    ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
      hh.congr fun t ht => (hd t ht).deriv⟩

/-- The integral of a function with values in a subspace of a finite-dimensional space lies in this
subspace. -/
theorem integral_mem_of_forall_mem [FiniteDimensional ℝ V] (S : Submodule ℝ V) {h : ℝ → V}
    {a b : ℝ} (hi : IntervalIntegrable h volume a b) (hS : ∀ t, h t ∈ S) :
    ∫ t in a..b, h t ∈ S := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have h1 := (S.subtypeL.comp p).intervalIntegral_comp_comm hi
  have h2 : (fun t => (S.subtypeL.comp p) (h t)) = h :=
    funext fun t => congrArg Subtype.val (hp ⟨_, hS t⟩)
  rw [h2] at h1
  rw [h1]
  exact (p _).2

/-! ### Functions on the arcs -/

/-- The branch of the argument on an arc. -/
def circleArcArg (b : Bool) (z : Circle) : ℝ :=
  Complex.arg ((z : ℂ) * (Circle.exp (if b then 0 else Real.pi) : ℂ)⁻¹) + if b then 0 else Real.pi

/-- The interval of an arc in terms of its centre. -/
theorem circleArcInterval_eq (b : Bool) : circleArcInterval b =
    Ioo ((if b then 0 else Real.pi) - Real.pi) ((if b then 0 else Real.pi) + Real.pi) := by
  cases b
  · simp [circleArcInterval, two_mul]
  · simp [circleArcInterval]

/-- The interval of an arc is open. -/
theorem isOpen_circleArcInterval (b : Bool) : IsOpen (circleArcInterval b) := by
  rw [circleArcInterval_eq]
  exact isOpen_Ioo

/-- The branch of the argument inverts `t ↦ exp (i t)` on the interval of the arc. -/
theorem circleArcArg_exp {b : Bool} {t : ℝ} (ht : t ∈ circleArcInterval b) :
    circleArcArg b (Circle.exp t) = t :=
  Manifold.arg_circleExp_mul_inv_add (circleArcInterval_eq b ▸ ht)

/-- The branch of the argument is smooth on the arc. -/
theorem contMDiffAt_circleArcArg {b : Bool} {z : Circle} (hz : z ∈ circleArc b) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleArcArg b) z := by
  obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_circleArc hz
  refine (Manifold.contMDiffOn_arg_mul_inv_add _).contMDiffAt
    ((Complex.isOpen_slitPlane.preimage (by fun_prop)).mem_nhds ?_)
  exact Manifold.circleExp_mul_inv_mem_slitPlane (circleArcInterval_eq b ▸ ht)

/-- A smooth function on the interval of an arc gives a smooth function on the arc. -/
theorem contMDiffAt_comp_circleArcArg {b : Bool} {F : ℝ → V}
    (hF : ContDiffOn ℝ ∞ F (circleArcInterval b)) {z : Circle} (hz : z ∈ circleArc b) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, V) ∞ (fun w => F (circleArcArg b w)) z := by
  have h1 := contMDiffAt_circleArcArg hz
  obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_circleArc hz
  refine ContDiffAt.comp_contMDiffAt (g := F) ?_ h1
  rw [circleArcArg_exp ht]
  exact hF.contDiffAt ((isOpen_circleArcInterval b).mem_nhds ht)

/-- A point of both arcs is `exp (i t)` with `0 < t < π` on the upper half circle, or with
`-π < t < 0` on the lower half circle. -/
theorem exists_of_mem_circleArc {z : Circle} (h₀ : z ∈ circleArc false) (h₁ : z ∈ circleArc true) :
    (∃ t ∈ Ioo 0 Real.pi, Circle.exp t = z ∧ 0 < (z : ℂ).im) ∨
      ∃ t ∈ Ioo (-Real.pi) 0, Circle.exp t = z ∧ ¬ 0 < (z : ℂ).im := by
  obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_circleArc h₁
  have ht' : t ∈ Ioo (-Real.pi) Real.pi := ht
  have him : (Circle.exp t : ℂ).im = Real.sin t := by simp [Complex.exp_ofReal_mul_I_im]
  rw [him]
  rcases lt_trichotomy t 0 with h | h | h
  · exact Or.inr ⟨t, ⟨ht'.1, h⟩, rfl, (Real.sin_neg_of_neg_of_neg_pi_lt h ht'.1).le.not_gt⟩
  · exact absurd (by simp [h]) h₀
  · exact Or.inl ⟨t, ⟨h, ht'.2⟩, rfl, Real.sin_pos_of_pos_of_lt_pi h ht'.2⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {ρ : 𝔸ˣ}
  {hρ : (ρ : 𝔸) ∈ G} {hρ' : ((ρ⁻¹ : 𝔸ˣ) : 𝔸) ∈ G}

/-- Smooth functions on the two intervals that agree on `(0, π)` and are conjugate by `ρ` on
`(-π, 0)` make a section of the adjoint bundle. -/
theorem zeroForm_circleArcArg_mem {F : Bool → ℝ → 𝔸}
    (hF : ∀ b, ContDiffOn ℝ ∞ (F b) (circleArcInterval b))
    (hm : ∀ b, ∀ t ∈ circleArcInterval b, F b t ∈ Submodule.span ℝ (lieAlgebra G))
    (h₁ : ∀ t ∈ Ioo 0 Real.pi, F true t = F false t)
    (h₂ : ∀ t ∈ Ioo (-Real.pi) 0, F true t = (ρ⁻¹ : 𝔸ˣ) * F false (t + 2 * Real.pi) * ρ) :
    (flatCircle ρ hρ hρ').zeroForm (fun b z => F b (circleArcArg b z)) ∈
      (flatCircle ρ hρ hρ').adjointForms 0 := by
  have key : ∀ z, z ∈ circleArc false → z ∈ circleArc true → F true (circleArcArg true z) =
      circleTransition ρ true false z * F false (circleArcArg false z) *
        circleTransition ρ false true z := by
    intro z hz₀ hz₁
    rcases exists_of_mem_circleArc hz₀ hz₁ with ⟨t, ht, rfl, him⟩ | ⟨t, ht, rfl, him⟩
    · have e1 : circleArcArg true (Circle.exp t) = t :=
        circleArcArg_exp (show t ∈ Ioo (-Real.pi) Real.pi from ⟨by linarith [ht.1, ht.2], ht.2⟩)
      have e2 : circleArcArg false (Circle.exp t) = t :=
        circleArcArg_exp (show t ∈ Ioo 0 (2 * Real.pi) from ⟨ht.1, by linarith [ht.1, ht.2]⟩)
      rw [circleTransition_mul_mul_of_pos ρ him, e1, e2, h₁ t ht]
    · have e1 : circleArcArg true (Circle.exp t) = t :=
        circleArcArg_exp (show t ∈ Ioo (-Real.pi) Real.pi from ⟨ht.1, by linarith [ht.1, ht.2]⟩)
      have e2 : circleArcArg false (Circle.exp t) = t + 2 * Real.pi := by
        rw [← Circle.exp_add_two_pi t]
        exact circleArcArg_exp (show t + 2 * Real.pi ∈ Ioo 0 (2 * Real.pi) from
          ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩)
      rw [circleTransition_mul_mul_of_not_pos ρ him, e1, e2, h₂ t ht]
  refine zeroForm_mem_adjointForms (fun b z hz => contMDiffAt_comp_circleArcArg (hF b) hz)
    (fun b z hz => ?_) fun i j z hz => ?_
  · obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_circleArc hz
    rw [circleArcArg_exp ht]
    exact hm b t ht
  · have hmul := (flatCircle ρ hρ hρ').transition_mul
    have hself := (flatCircle ρ hρ hρ').transition_self
    cases i <;> cases j
    · rw [hself false z hz.1, one_mul, mul_one]
    · exact key z hz.1 hz.2
    · have h3 := key z hz.2 hz.1
      have h4 : circleTransition ρ false true z * circleTransition ρ true false z = 1 :=
        (hmul false true false z ⟨hz.symm, hz.2⟩).trans (hself false z hz.2)
      rw [h3]
      show _ = circleTransition ρ false true z * _ * circleTransition ρ true false z
      rw [← mul_assoc, ← mul_assoc, h4, one_mul, mul_assoc, h4, mul_one]
    · rw [hself true z hz.1, one_mul, mul_one]

/-! ### The period of a one-form -/

/-- On the upper half circle the two coefficients of a one-form with values in the adjoint bundle
agree. -/
theorem circleCoeff_of_mem_upper (η : (flatCircle ρ hρ hρ').adjointForms 1) {t : ℝ}
    (ht : t ∈ Ioo 0 Real.pi) : circleCoeff (η.1 true) t = circleCoeff (η.1 false) t := by
  have h₀ : Circle.exp t ∈ circleArc false :=
    circleExp_mem_circleArc (show t ∈ Ioo 0 (2 * Real.pi) from ⟨ht.1, by linarith [ht.1, ht.2]⟩)
  have h₁ : Circle.exp t ∈ circleArc true := circleExp_mem_circleArc
    (show t ∈ Ioo (-Real.pi) Real.pi from ⟨by linarith [ht.1, ht.2], ht.2⟩)
  have him : 0 < (Circle.exp t : ℂ).im := by
    have := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    simpa [Complex.exp_ofReal_mul_I_im] using this
  exact (η.2.2.2.2 false true _ ⟨h₀, h₁⟩ _).trans (circleTransition_mul_mul_of_pos ρ him _)

/-- On the lower half circle the two coefficients of a one-form with values in the adjoint bundle
are conjugate by `ρ`. -/
theorem circleCoeff_of_mem_lower (η : (flatCircle ρ hρ hρ').adjointForms 1) {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) 0) : circleCoeff (η.1 true) t =
      (ρ⁻¹ : 𝔸ˣ) * circleCoeff (η.1 false) (t + 2 * Real.pi) * ρ := by
  have h₀ : Circle.exp t ∈ circleArc false := by
    rw [← Circle.exp_add_two_pi t]
    exact circleExp_mem_circleArc (show t + 2 * Real.pi ∈ Ioo 0 (2 * Real.pi) from
      ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩)
  have h₁ : Circle.exp t ∈ circleArc true := circleExp_mem_circleArc
    (show t ∈ Ioo (-Real.pi) Real.pi from ⟨ht.1, by linarith [ht.1, ht.2]⟩)
  have him : ¬ 0 < (Circle.exp t : ℂ).im := by
    have := Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1
    simpa [Complex.exp_ofReal_mul_I_im] using this.le
  rw [circleCoeff_add_two_pi]
  exact (η.2.2.2.2 false true _ ⟨h₀, h₁⟩ _).trans (circleTransition_mul_mul_of_not_pos ρ him _)

/-- The coefficients of a one-form with values in the adjoint bundle are smooth. -/
theorem contDiffOn_circleCoeff (η : (flatCircle ρ hρ hρ').adjointForms 1) (b : Bool) :
    ContDiffOn ℝ ∞ (circleCoeff (η.1 b)) (circleArcInterval b) := fun _ ht =>
  (contDiffAt_circleCoeff
    (contDiffOn_chartDomain_iff.1 (η.2.1 b) _ (circleExp_mem_circleArc ht))).contDiffWithinAt

variable (ρ) in
/-- The period of a one-form with values in the adjoint bundle of the flat bundle: its integral
around the circle from `i` to `i`, on the two arcs, transported to the fibre at `i` on the arc
`true`. -/
def circlePeriod (η : Bool → (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] 𝔸) : 𝔸 :=
  (∫ t in -(Real.pi / 2)..Real.pi / 2, circleCoeff (η true) t) +
    (ρ⁻¹ : 𝔸ˣ) * (∫ t in Real.pi / 2..3 * Real.pi / 2, circleCoeff (η false) t) * ρ

/-- The coefficient of `d ζ`, for a section `ζ` of the adjoint bundle. -/
theorem circleCoeff_covariantExtDeriv
    {ζ : Bool → (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 0]→L[ℝ] 𝔸}
    (hζ : ζ ∈ (flatCircle ρ hρ hρ').adjointForms 0) {b : Bool} {t : ℝ}
    (ht : t ∈ circleArcInterval b) : HasDerivAt (fun s => ζ b (Circle.exp s) ![])
      (circleCoeff ((flatCircleConnection ρ hρ hρ').covariantExtDeriv ζ b) t) t := by
  have hz := circleExp_mem_circleArc ht
  refine (hasDerivAt_apply_circleExp
    (contDiffOn_chartDomain_iff.1 (hζ.1 b) _ hz)).congr_deriv ?_
  exact (congrArg (fun F : TangentSpace (𝓡 1) (Circle.exp t) [⋀^Fin 1]→L[ℝ] 𝔸 =>
    F ![Manifold.circleExpVelocity t])
    (Connection.covariantExtDeriv_ofLocallyConstant (P := flatCircle ρ hρ hρ') ζ hz)).symm

/-- The coefficients are integrable over the half circles on which the period is computed. -/
theorem intervalIntegrable_circleCoeff (η : (flatCircle ρ hρ hρ').adjointForms 1) :
    IntervalIntegrable (circleCoeff (η.1 true)) volume (-(Real.pi / 2)) (Real.pi / 2) ∧
      IntervalIntegrable (circleCoeff (η.1 false)) volume (Real.pi / 2) (3 * Real.pi / 2) := by
  have hpi := Real.pi_pos
  constructor
  · refine ((contDiffOn_circleCoeff η true).continuousOn.mono fun t ht => ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith)] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine ((contDiffOn_circleCoeff η false).continuousOn.mono fun t ht => ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith)] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The period of `d ζ` is `C - ρ⁻¹ C ρ` for the value `C` of `ζ` at `i`. -/
theorem circlePeriod_covariantExtDeriv [FiniteDimensional ℝ 𝔸]
    {ζ : Bool → (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 0]→L[ℝ] 𝔸}
    (hζ : ζ ∈ (flatCircle ρ hρ hρ').adjointForms 0) :
    circlePeriod ρ ((flatCircleConnection ρ hρ hρ').covariantExtDeriv ζ) =
      ζ true (Circle.exp (Real.pi / 2)) ![] -
        (ρ⁻¹ : 𝔸ˣ) * ζ true (Circle.exp (Real.pi / 2)) ![] * ρ := by
  have := FiniteDimensional.complete ℝ 𝔸
  have hpi := Real.pi_pos
  have hint := intervalIntegrable_circleCoeff (⟨_,
    (flatCircleConnection ρ hρ hρ').covariantExtDeriv_mem_adjointForms hζ⟩ :
    (flatCircle ρ hρ hρ').adjointForms 1)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    circleCoeff_covariantExtDeriv hζ (b := true) (t := t) (by
      rw [uIcc_of_le (by linarith)] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)) hint.1
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    circleCoeff_covariantExtDeriv hζ (b := false) (t := t) (by
      rw [uIcc_of_le (by linarith)] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)) hint.2
  have hq : Circle.exp (3 * Real.pi / 2) = Circle.exp (-(Real.pi / 2)) := by
    rw [← Circle.exp_add_two_pi (-(Real.pi / 2))]
    congr 1
    ring
  have hpm := circleExp_pi_div_two_mem
  have hqm := circleExp_neg_pi_div_two_mem
  have e1 : ζ true (Circle.exp (Real.pi / 2)) ![] = ζ false (Circle.exp (Real.pi / 2)) ![] :=
    (hζ.2.2.2 false true _ ⟨(hpm false).1, (hpm true).1⟩ ![]).trans
      (circleTransition_mul_mul_of_pos ρ (hpm true).2 _)
  have e2 : ζ true (Circle.exp (-(Real.pi / 2))) ![] =
      (ρ⁻¹ : 𝔸ˣ) * ζ false (Circle.exp (-(Real.pi / 2))) ![] * ρ :=
    (hζ.2.2.2 false true _ ⟨(hqm false).1, (hqm true).1⟩ ![]).trans
      (circleTransition_mul_mul_of_not_pos ρ (hqm true).2 _)
  refine (congrArg₂ (fun X Y : 𝔸 => X + (ρ⁻¹ : 𝔸ˣ) * Y * ρ) h1 h2).trans ?_
  rw [hq, e2, e1, mul_sub, sub_mul]
  abel

/-- A one-form with values in the adjoint bundle whose period is `C - ρ⁻¹ C ρ` for an element `C` of
the span of the Lie algebra is exact. -/
theorem exists_covariantExtDeriv_eq_of_circlePeriod_eq [FiniteDimensional ℝ 𝔸]
    (η : (flatCircle ρ hρ hρ').adjointForms 1) {C : 𝔸}
    (hC : C ∈ Submodule.span ℝ (lieAlgebra G))
    (h : circlePeriod ρ η.1 = C - (ρ⁻¹ : 𝔸ˣ) * C * ρ) :
    ∃ ζ ∈ (flatCircle ρ hρ hρ').adjointForms 0,
      (flatCircleConnection ρ hρ hρ').covariantExtDeriv ζ = η.1 := by
  have := FiniteDimensional.complete ℝ 𝔸
  have hpi := Real.pi_pos
  have hmid : ∀ b, Real.pi / 2 ∈ circleArcInterval b := by
    rintro (_ | _)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hcoeff : ∀ b, ContDiffOn ℝ ∞ (circleCoeff (η.1 b)) (circleArcInterval b) :=
    contDiffOn_circleCoeff η
  let F : Bool → ℝ → 𝔸 := fun b u => C + ∫ s in Real.pi / 2..u, circleCoeff (η.1 b) s
  have hF : ∀ b, ContDiffOn ℝ ∞ (F b) (circleArcInterval b) := fun b => by
    have h1 := hcoeff b
    have h2 := hmid b
    rw [circleArcInterval_eq] at h1 h2 ⊢
    exact contDiffOn_const.add (contDiffOn_integral_of_contDiffOn h1 h2)
  have hFd : ∀ b, ∀ t ∈ circleArcInterval b, HasDerivAt (F b) (circleCoeff (η.1 b) t) t :=
    fun b t ht => by
    have h1 := hcoeff b
    have h2 := hmid b
    rw [circleArcInterval_eq] at h1 h2 ht
    exact (hasDerivAt_integral_of_contDiffOn h1 h2 ht).const_add C
  have hFm : ∀ b, ∀ t ∈ circleArcInterval b, F b t ∈ Submodule.span ℝ (lieAlgebra G) :=
    fun b t ht => by
    refine Submodule.add_mem _ hC (integral_mem_of_forall_mem _ ?_ fun s => η.2.2.1 b _ _)
    have h1 := (hcoeff b).continuousOn
    have h2 := hmid b
    rw [circleArcInterval_eq] at h1 h2 ht
    exact (h1.mono (ordConnected_Ioo.uIcc_subset h2 ht)).intervalIntegrable
  have h₁ : ∀ t ∈ Ioo 0 Real.pi, F true t = F false t := fun t ht => by
    refine congrArg (C + ·) (intervalIntegral.integral_congr fun s hs => ?_)
    exact circleCoeff_of_mem_upper η
      (ordConnected_Ioo.uIcc_subset (show Real.pi / 2 ∈ Ioo 0 Real.pi from
        ⟨by linarith, by linarith⟩) ht hs)
  have h₂ : ∀ t ∈ Ioo (-Real.pi) 0,
      F true t = (ρ⁻¹ : 𝔸ˣ) * F false (t + 2 * Real.pi) * ρ := by
    intro t ht
    have hd : ∀ s ∈ Ioo (-Real.pi) 0, HasDerivAt
        (fun u => F true u - (ρ⁻¹ : 𝔸ˣ) * F false (u + 2 * Real.pi) * ρ) 0 s := fun s hs => by
      have d1 := hFd true s ⟨hs.1, by linarith [hs.2]⟩
      have d2 := (hFd false (s + 2 * Real.pi)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_add_const s (2 * Real.pi)
      refine (d1.sub ((d2.const_mul _).mul_const _)).congr_deriv ?_
      rw [circleCoeff_of_mem_lower η hs, sub_self]
    have hs : -(Real.pi / 2) ∈ Ioo (-Real.pi) 0 := ⟨by linarith, by linarith⟩
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht hs
    refine sub_eq_zero.1 (hconst.trans ?_)
    have e1 : F true (-(Real.pi / 2)) =
        C - ∫ s in -(Real.pi / 2)..Real.pi / 2, circleCoeff (η.1 true) s := by
      rw [sub_eq_add_neg, ← intervalIntegral.integral_symm]
    have e2 : F false (-(Real.pi / 2) + 2 * Real.pi) =
        C + ∫ s in Real.pi / 2..3 * Real.pi / 2, circleCoeff (η.1 false) s := by
      rw [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring]
    have h3 : C = (∫ s in -(Real.pi / 2)..Real.pi / 2, circleCoeff (η.1 true) s) +
        (ρ⁻¹ : 𝔸ˣ) * (∫ s in Real.pi / 2..3 * Real.pi / 2, circleCoeff (η.1 false) s) * ρ +
        (ρ⁻¹ : 𝔸ˣ) * C * ρ := eq_add_of_sub_eq h.symm
    show F true (-(Real.pi / 2)) - (ρ⁻¹ : 𝔸ˣ) * F false (-(Real.pi / 2) + 2 * Real.pi) * ρ = 0
    rw [e1, e2, mul_add, add_mul]
    nth_rewrite 1 [h3]
    abel
  have hζ := zeroForm_circleArcArg_mem (ρ := ρ) (hρ := hρ) (hρ' := hρ') hF hFm h₁ h₂
  refine ⟨_, hζ, funext fun b => funext fun z => ?_⟩
  by_cases hz : z ∈ circleArc b
  · obtain ⟨t, ht, rfl⟩ := exists_mem_Ioo_of_mem_circleArc hz
    refine ext_circleExpVelocity ((circleCoeff_covariantExtDeriv hζ ht).unique
      ((hFd b t ht).congr_of_eventuallyEq ?_))
    filter_upwards [(isOpen_circleArcInterval b).mem_nhds ht] with s hs
    refine (congrArg (fun G : TangentSpace (𝓡 1) (Circle.exp s) [⋀^Fin 0]→L[ℝ] 𝔸 => G ![])
      (if_pos (circleExp_mem_circleArc hs))).trans ?_
    exact congrArg (F b) (circleArcArg_exp hs)
  · exact (if_neg hz).trans (η.2.2.2.1 b z hz).symm

/-- The period lies in the span of the Lie algebra. -/
theorem circlePeriod_mem [FiniteDimensional ℝ 𝔸] (η : (flatCircle ρ hρ hρ').adjointForms 1) :
    circlePeriod ρ η.1 ∈ Submodule.span ℝ (lieAlgebra G) := by
  have := FiniteDimensional.complete ℝ 𝔸
  have h := intervalIntegrable_circleCoeff η
  have h2 := units_conj_mem_span_lieAlgebra ρ⁻¹ hρ' (by rwa [inv_inv])
    (integral_mem_of_forall_mem _ h.2 fun s => η.2.2.1 false _ _)
  rw [inv_inv] at h2
  exact Submodule.add_mem _ (integral_mem_of_forall_mem _ h.1 fun s => η.2.2.1 true _ _) h2

/-- The period is additive. -/
theorem circlePeriod_add (η θ : (flatCircle ρ hρ hρ').adjointForms 1) :
    circlePeriod ρ (η.1 + θ.1) = circlePeriod ρ η.1 + circlePeriod ρ θ.1 := by
  have h := intervalIntegrable_circleCoeff η
  have h' := intervalIntegrable_circleCoeff θ
  refine (congrArg₂ (fun X Y : 𝔸 => X + (ρ⁻¹ : 𝔸ˣ) * Y * ρ)
    (intervalIntegral.integral_add h.1 h'.1) (intervalIntegral.integral_add h.2 h'.2)).trans ?_
  simp only [mul_add, add_mul]
  exact add_add_add_comm _ _ _ _

/-- The period is linear. -/
theorem circlePeriod_smul (c : ℝ)
    (η : Bool → (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] 𝔸) :
    circlePeriod ρ (c • η) = c • circlePeriod ρ η := by
  refine (congrArg₂ (fun X Y : 𝔸 => X + (ρ⁻¹ : 𝔸ˣ) * Y * ρ)
    (intervalIntegral.integral_smul c (circleCoeff (η true)))
    (intervalIntegral.integral_smul c (circleCoeff (η false)))).trans ?_
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
  rfl

/-! ### A one-form with given period -/

/-- A smooth function on the circle that is positive exactly on the open quarter circle between `1`
and `i`. -/
def quarterBump (z : Circle) : ℝ :=
  Real.smoothTransition (z : ℂ).im * Real.smoothTransition (z : ℂ).re

/-- The function is smooth. -/
theorem contMDiff_quarterBump : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ quarterBump := by
  have h : ContDiff ℝ ∞ fun w : ℂ => Real.smoothTransition w.im * Real.smoothTransition w.re :=
    (Real.smoothTransition.contDiff.comp Complex.imCLM.contDiff).mul
      (Real.smoothTransition.contDiff.comp Complex.reCLM.contDiff)
  exact h.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The function vanishes off the open upper half circle. -/
theorem quarterBump_eq_zero {z : Circle} (h : ¬ 0 < (z : ℂ).im) : quarterBump z = 0 := by
  rw [quarterBump, Real.smoothTransition.zero_of_nonpos (not_lt.1 h), zero_mul]

/-- The one-form with values in the multiples of `X` that is supported in the quarter circle between
`1` and `i`. -/
def quarterForm (X : 𝔸) (z : Circle) : TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] 𝔸 :=
  quarterBump z • Manifold.extDeriv (𝓡 1) (fun w : Circle =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) w) (Fin 0) ((w : ℂ).im • X)) z

/-- The form is smooth. -/
theorem isSmoothForm_quarterForm (X : 𝔸) : Manifold.IsSmoothForm (𝓡 1) (quarterForm X) := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, 𝔸) ∞ fun w : Circle => (w : ℂ).im • X := by
    have h1 : ContDiff ℝ ∞ fun w : ℂ => w.im • X := Complex.imCLM.contDiff.smul contDiff_const
    exact h1.contMDiff.comp Manifold.contMDiff_circle_coe
  exact Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) contMDiff_quarterBump
    ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 h).extDeriv

/-- The coefficient of the form. -/
theorem circleCoeff_quarterForm (X : 𝔸) (t : ℝ) :
    circleCoeff (quarterForm X) t = (quarterBump (Circle.exp t) * Real.cos t) • X := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, 𝔸) ∞ fun w : Circle => (w : ℂ).im • X := by
    have h1 : ContDiff ℝ ∞ fun w : ℂ => w.im • X := Complex.imCLM.contDiff.smul contDiff_const
    exact h1.contMDiff.comp Manifold.contMDiff_circle_coe
  have h2 := hasDerivAt_apply_circleExp (t := t)
    ((Manifold.contDiffWithinAt_formInChart_constOfIsEmpty_iff _ _).2 (h (Circle.exp t)))
  have h3 : HasDerivAt (fun s => (Circle.exp s : ℂ).im • X) (Real.cos t • X) t := by
    have h4 : (fun s => (Circle.exp s : ℂ).im • X) = fun s => Real.sin s • X :=
      funext fun s => by simp [Complex.exp_ofReal_mul_I_im]
    rw [h4]
    exact (Real.hasDerivAt_sin t).smul_const X
  rw [mul_smul, ← h2.unique h3]
  rfl

/-! ### The cohomology of degree one -/

variable [FiniteDimensional ℝ 𝔸] (ρ hρ hρ')

/-- The period, as a linear map on the one-forms with values in the adjoint bundle. -/
def circlePeriodLinear :
    (flatCircle ρ hρ hρ').adjointForms 1 →ₗ[ℝ] Submodule.span ℝ (lieAlgebra G) where
  toFun η := ⟨circlePeriod ρ η.1, circlePeriod_mem η⟩
  map_add' η θ := Subtype.ext (circlePeriod_add η θ)
  map_smul' c η := Subtype.ext (circlePeriod_smul c η.1)

/-- The class of the period modulo the elements `C - ρ⁻¹ C ρ`, as a linear map on the closed
one-forms with values in the adjoint bundle. -/
def circlePeriodClass :
    LinearMap.ker ((flatCircleConnection ρ hρ hρ').covariantExtDerivLinear 1) →ₗ[ℝ]
      Submodule.span ℝ (lieAlgebra G) ⧸ LinearMap.range (subConj ρ hρ hρ') :=
  (Submodule.mkQ _).comp ((circlePeriodLinear ρ hρ hρ').comp (Submodule.subtype _))

/-- The period of a closed form is of the form `C - ρ⁻¹ C ρ` exactly when the form is exact. -/
theorem mem_ker_circlePeriodClass_iff
    (η : LinearMap.ker ((flatCircleConnection ρ hρ hρ').covariantExtDerivLinear 1)) :
    η ∈ LinearMap.ker (circlePeriodClass ρ hρ hρ') ↔
      η.1.1 ∈ (flatCircleConnection ρ hρ hρ').coboundaries 1 := by
  rw [LinearMap.mem_ker]
  refine (Submodule.Quotient.mk_eq_zero _ (x := circlePeriodLinear ρ hρ hρ' η.1)).trans
    ⟨fun ⟨C, hC⟩ => ?_, fun ⟨ζ, hζ⟩ => ?_⟩
  · obtain ⟨ζ, hζ, h⟩ := exists_covariantExtDeriv_eq_of_circlePeriod_eq η.1 C.2
      (congrArg Subtype.val hC).symm
    exact ⟨⟨ζ, hζ⟩, h⟩
  · refine ⟨⟨ζ.1 true (Circle.exp (Real.pi / 2)) ![], ζ.2.2.1 true _ _⟩, Subtype.ext ?_⟩
    exact (circlePeriod_covariantExtDeriv ζ.2).symm.trans (congrArg (circlePeriod ρ) hζ)

/-- The form has values in the adjoint bundle, for `X` in the span of the Lie algebra. -/
theorem quarterForm_mem_adjointForms {X : 𝔸} (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    (fun _ => quarterForm X) ∈ (flatCircle ρ hρ hρ').adjointForms 1 := by
  have h0 : ∀ z : Circle, ¬ 0 < (z : ℂ).im → quarterForm X z = 0 := fun z hz => by
    rw [quarterForm, quarterBump_eq_zero hz, zero_smul]
  refine ⟨fun _ x₀ => (isSmoothForm_quarterForm X x₀).mono inter_subset_left, fun _ z v => ?_,
    fun b z hz => h0 z ?_, fun i j z hz v => ?_⟩
  · have h : ContMDiff (𝓡 1) 𝓘(ℝ, 𝔸) ∞ fun w : Circle => (w : ℂ).im • X := by
      have h1 : ContDiff ℝ ∞ fun w : ℂ => w.im • X := Complex.imCLM.contDiff.smul contDiff_const
      exact h1.contMDiff.comp Manifold.contMDiff_circle_coe
    refine Submodule.smul_mem _ _ (Manifold.extDeriv_mem_of_forall_mem _ (fun w _ =>
      Submodule.smul_mem _ _ hX) ?_ v)
    exact ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 h).differentiableWithinAt z
  · cases b
    · rw [show (z : ℂ) = 1 from not_not.1 hz]
      simp
    · rw [show (z : ℂ) = -1 from not_not.1 hz]
      simp
  · show quarterForm X z v =
      circleTransition ρ j i z * quarterForm X z v * circleTransition ρ i j z
    by_cases him : 0 < (z : ℂ).im
    · simp [circleTransition, him]
    · rw [h0 z him]
      simp

/-- The period of the form is a fixed multiple of `X`. -/
theorem exists_circlePeriod_quarterForm_eq :
    ∃ m : ℝ, m ≠ 0 ∧ ∀ X : 𝔸, circlePeriod ρ (fun _ => quarterForm X) = m • X := by
  have := FiniteDimensional.complete ℝ 𝔸
  have hpi := Real.pi_pos
  have him : ∀ t, (Circle.exp t : ℂ).im = Real.sin t := fun t => by
    simp [Complex.exp_ofReal_mul_I_im]
  have hre : ∀ t, (Circle.exp t : ℂ).re = Real.cos t := fun t => by
    simp [Complex.exp_ofReal_mul_I_re]
  refine ⟨∫ t in -(Real.pi / 2)..Real.pi / 2, quarterBump (Circle.exp t) * Real.cos t, ?_,
    fun X => ?_⟩
  · refine (intervalIntegral.integral_pos (by linarith) ?_ (fun t ht => ?_)
      ⟨Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩).ne'
    · exact ((contMDiff_quarterBump.continuous.comp Circle.exp.continuous).mul
        Real.continuous_cos).continuousOn
    · exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _)) (Real.cos_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩)
    · have h1 : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
      have h2 : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
      exact mul_pos (mul_pos (Real.smoothTransition.pos_of_pos (him _ ▸ h2))
        (Real.smoothTransition.pos_of_pos (hre _ ▸ h1))) h1
  · have h1 : (∫ t in Real.pi / 2..3 * Real.pi / 2, circleCoeff (quarterForm X) t) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : 𝔸)) fun t ht => ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at ht
      have h2 : (Circle.exp t : ℂ).re ≤ 0 := by
        rw [hre]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
      show circleCoeff (quarterForm X) t = 0
      rw [circleCoeff_quarterForm, quarterBump, Real.smoothTransition.zero_of_nonpos h2]
      simp
    have h3 : (∫ t in -(Real.pi / 2)..Real.pi / 2, circleCoeff (quarterForm X) t) =
        (∫ t in -(Real.pi / 2)..Real.pi / 2, quarterBump (Circle.exp t) * Real.cos t) • X := by
      rw [← intervalIntegral.integral_smul_const]
      exact intervalIntegral.integral_congr fun t _ => circleCoeff_quarterForm X t
    rw [circlePeriod, h1, h3, mul_zero, zero_mul, add_zero]

/-- Every class of periods is taken. -/
theorem circlePeriodClass_surjective : Function.Surjective (circlePeriodClass ρ hρ hρ') := by
  intro q
  obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨m, hm, h⟩ := exists_circlePeriod_quarterForm_eq (𝔸 := 𝔸) ρ
  have hX : m⁻¹ • X.1 ∈ Submodule.span ℝ (lieAlgebra G) := Submodule.smul_mem _ _ X.2
  refine ⟨⟨⟨_, quarterForm_mem_adjointForms ρ hρ hρ' hX⟩, LinearMap.mem_ker.2 (funext fun b =>
    Manifold.eq_zero_of_finrank_lt (by simp) _)⟩, congrArg (Submodule.Quotient.mk) (Subtype.ext ?_)⟩
  exact (h _).trans (smul_inv_smul₀ hm _)

/-- **The cohomology of degree one of the flat bundle of holonomy `ρ` over the circle** is the
quotient of the span of the Lie algebra by the elements `C - ρ⁻¹ C ρ`. -/
def flatCircleOneEquiv : (flatCircleConnection ρ hρ hρ').twistedCohomology 1 ≃ₗ[ℝ]
    Submodule.span ℝ (lieAlgebra G) ⧸ LinearMap.range (subConj ρ hρ hρ') :=
  (Submodule.quotEquivOfEq _ _ (Submodule.ext fun η =>
    (mem_ker_circlePeriodClass_iff ρ hρ hρ' η).symm)).trans
    ((circlePeriodClass ρ hρ hρ').quotKerEquivOfSurjective
      (circlePeriodClass_surjective ρ hρ hρ'))

/-- The cohomologies of degree zero and one of a flat bundle over the circle have the same
dimension. -/
theorem finrank_twistedCohomology_one_flatCircle :
    Module.finrank ℝ ((flatCircleConnection ρ hρ hρ').twistedCohomology 1) =
      Module.finrank ℝ ((flatCircleConnection ρ hρ hρ').twistedCohomology 0) := by
  rw [(flatCircleOneEquiv ρ hρ hρ').finrank_eq, ← (flatCircleZeroEquiv ρ hρ hρ').finrank_eq]
  have h1 := (subConj ρ hρ hρ').finrank_range_add_finrank_ker
  have h2 := (LinearMap.range (subConj ρ hρ hρ')).finrank_quotient_add_finrank
  omega

section SU2

open scoped Matrix.Norms.L2Operator

variable (U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
  (hU : (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
  (hU' : ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
    Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- The flat `SU(2)`-bundle over the circle of holonomy different from `1` and `-1` has cohomology
of dimension one in degree one. -/
theorem finrank_twistedCohomology_one_flatCircle_of_ne
    (h1 : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1) (h2 : (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    Module.finrank ℝ ((flatCircleConnection U hU hU').twistedCohomology 1) = 1 := by
  rw [finrank_twistedCohomology_one_flatCircle,
    finrank_twistedCohomology_zero_flatCircle_of_ne U hU hU' h1 h2]

/-- The flat `SU(2)`-bundle over the circle of holonomy `1` or `-1` has cohomology of dimension
three in degree one. -/
theorem finrank_twistedCohomology_one_flatCircle_of_eq
    (h : (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (U : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    Module.finrank ℝ ((flatCircleConnection U hU hU').twistedCohomology 1) = 3 := by
  rw [finrank_twistedCohomology_one_flatCircle,
    finrank_twistedCohomology_zero_flatCircle_of_eq U hU hU' h]

end SU2

end Gauge.MatrixBundle

end
