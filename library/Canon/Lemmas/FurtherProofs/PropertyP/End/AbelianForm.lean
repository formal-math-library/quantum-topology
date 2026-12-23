/-
Flat connections with values in a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TwistedDegree
import Canon.Lemmas.FurtherProofs.PropertyP.End.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialDegree
import Canon.Lemmas.Topology.CircleDegree

/-!
# Abelian forms

Let `κ` be a locally constant square root of minus one in the quaternions, twisted by the group of a
covering, and let `v k` be finitely many invariant functions to the circle.  The sum of the
derivatives of their angles with the weights `t k`, times `κ`, is a flat twisted connection.  Over a
map on which the functions have angles its transport is the exponential of the sum of the angles
times `κ`.  The Chern-Simons function vanishes at these connections.

## Main definitions and results

* `FurtherProofs.PropertyP.circleUnit`: the circle of unit quaternions which commute with `κ`.
* `FurtherProofs.PropertyP.exists_conj_circleUnit`: commuting unit quaternions are conjugate to
  elements of this circle.
* `FurtherProofs.PropertyP.IsPhaseSystem`, `FurtherProofs.PropertyP.abelianForm`: the data and
  the connections.
* `FurtherProofs.PropertyP.IsPhaseSystem.isTransportPotential`: the transport.
* `FurtherProofs.PropertyP.IsPhaseSystem.exists_chernSimons_eq_card_mul`: the values of the
  Chern-Simons function at equivalent connections.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- The square roots of minus one are imaginary. -/
theorem star_eq_neg_of_mul_self {κ : ℍ[ℝ]} (hκ : κ * κ = -1) : star κ = -κ := by
  have h1 : ‖κ‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hκ, norm_neg, norm_one]
  rw [star_eq_inv_of_norm ((pow_eq_one_iff_of_nonneg (norm_nonneg κ) two_ne_zero).1 h1)]
  exact inv_eq_of_mul_eq_one_left (by rw [neg_mul, hκ, neg_neg])

section Phase

variable {κ : ℍ[ℝ]} (hκ : κ * κ = -1)

/-- The unit complex numbers in the quaternions, with `κ` for the imaginary unit. -/
def circleUnit : Circle →* unitary ℍ[ℝ] where
  toFun z := ⟨Complex.lift ⟨κ, hκ⟩ z, by
    have h : star (Complex.lift ⟨κ, hκ⟩ (z : ℂ)) = Complex.lift ⟨κ, hκ⟩ ((z⁻¹ : Circle) : ℂ) := by
      rw [Circle.coe_inv_eq_conj]
      simp [Complex.lift_apply, Complex.liftAux_apply, star_eq_neg_of_mul_self hκ]
    rw [Unitary.mem_iff, h, ← map_mul, ← map_mul, ← Circle.coe_mul, ← Circle.coe_mul,
      inv_mul_cancel, mul_inv_cancel]
    simp⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z w := Subtype.ext (map_mul _ _ _)

theorem coe_circleUnit (z : Circle) :
    (circleUnit hκ z : ℍ[ℝ]) = (z : ℂ).re • 1 + (z : ℂ).im • κ := by
  show Complex.lift ⟨κ, hκ⟩ (z : ℂ) = _
  rw [Complex.lift_apply, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

theorem coe_circleUnit_exp (s : ℝ) :
    (circleUnit hκ (Circle.exp s) : ℍ[ℝ]) = Real.cos s • 1 + Real.sin s • κ := by
  rw [coe_circleUnit, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem inv_circleUnit_mul (r s : ℝ) : (circleUnit hκ (Circle.exp r))⁻¹ *
    circleUnit hκ (Circle.exp s) = circleUnit hκ (Circle.exp (s - r)) := by
  rw [inv_mul_eq_iff_eq_mul, ← map_mul, ← Circle.exp_add, add_sub_cancel]

/-- The unit quaternions which commute with `κ` are those of the circle. -/
theorem exists_circleUnit_exp {x : unitary ℍ[ℝ]} (hx : (x : ℍ[ℝ]) * κ = κ * x) :
    ∃ s ∈ Ico 0 (2 * Real.pi), circleUnit hκ (Circle.exp s) = x := by
  obtain ⟨a, p⟩ := x
  have hk := star_eq_neg_of_mul_self hκ
  rw [Quaternion.star_eq_neg] at hk
  have hn := congrArg (fun z : ℍ[ℝ] => z.re) hκ
  have hp := congrArg (fun z : ℍ[ℝ] => z.re) (Unitary.mem_iff.1 p).1
  have h1 := congrArg (fun z : ℍ[ℝ] => z.imI) hx
  have h2 := congrArg (fun z : ℍ[ℝ] => z.imJ) hx
  have h3 := congrArg (fun z : ℍ[ℝ] => z.imK) hx
  simp [hk] at hn hp h1 h2 h3
  set m := a.imI * κ.imI + a.imJ * κ.imJ + a.imK * κ.imK
  have e1 : a.imI = m * κ.imI := by
    simp only [m]
    linear_combination (κ.imJ / 2) * h3 - (κ.imK / 2) * h2 + a.imI * hn
  have e2 : a.imJ = m * κ.imJ := by
    simp only [m]
    linear_combination (κ.imK / 2) * h1 - (κ.imI / 2) * h3 + a.imJ * hn
  have e3 : a.imK = m * κ.imK := by
    simp only [m]
    linear_combination (κ.imI / 2) * h2 - (κ.imJ / 2) * h1 + a.imK * hn
  have hm : a.re * a.re + m * m = 1 := by
    rw [e1, e2, e3] at hp
    linear_combination hp + m ^ 2 * hn
  let z : Circle := ⟨⟨a.re, m⟩, mem_sphere_zero_iff_norm.2 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      one_pow]
    exact hm)⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective z
  obtain ⟨r, hr, hrs⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos s
  refine ⟨r, hr, Subtype.ext ?_⟩
  rw [← hrs, hs, coe_circleUnit]
  ext <;> simp [z, hk, e1, e2, e3]

end Phase

/-- The unit quaternions which commute with one that is not central lie in a circle. -/
theorem exists_commute_of_notMem_center {y : unitary ℍ[ℝ]}
    (hy : y ∉ Subgroup.center (unitary ℍ[ℝ])) : ∃ κ : ℍ[ℝ], κ * κ = -1 ∧
      ∀ x : unitary ℍ[ℝ], Commute x y → (x : ℍ[ℝ]) * κ = κ * x := by
  have hy0 : (y : ℍ[ℝ]).im ≠ 0 := fun h => hy (Subgroup.mem_center_iff.2 fun x => Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← (y : ℍ[ℝ]).re_add_im, h, add_zero,
      Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]))
  refine ⟨‖(y : ℍ[ℝ]).im‖⁻¹ • (y : ℍ[ℝ]).im, ?_, fun x hx => ?_⟩
  · rw [smul_mul_smul_comm, ← sq, ← sq, Quaternion.im_sq, Quaternion.normSq_eq_norm_mul_self,
      ← sq, inv_pow, ← Quaternion.coe_neg, ← Quaternion.coe_smul, smul_neg, smul_eq_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy0)), Quaternion.coe_neg,
      Quaternion.coe_one]
  · have h1 : (x : ℍ[ℝ]) * y = y * x := congrArg Subtype.val hx.eq
    rw [mul_smul_comm, smul_mul_assoc, ← Quaternion.sub_re_self, mul_sub, sub_mul, h1,
      Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]

/-- The unit quaternions which commute with one that is not central commute. -/
theorem commute_of_notMem_center {x y z : unitary ℍ[ℝ]}
    (hy : y ∉ Subgroup.center (unitary ℍ[ℝ])) (hx : Commute x y) (hz : Commute z y) :
    Commute x z := by
  obtain ⟨κ, hκ, h⟩ := exists_commute_of_notMem_center hy
  obtain ⟨r, -, rfl⟩ := exists_circleUnit_exp hκ (h x hx)
  obtain ⟨s, -, rfl⟩ := exists_circleUnit_exp hκ (h z hz)
  exact (Commute.all _ _).map _

/-- Commuting unit quaternions are conjugate to elements of the circle of `κ`. -/
theorem exists_conj_circleUnit {κ : ℍ[ℝ]} (hκ : κ * κ = -1) {S : Set (unitary ℍ[ℝ])}
    (hS : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    ∃ c : unitary ℍ[ℝ], ∀ x ∈ S, ∃ s ∈ Ico 0 (2 * Real.pi),
      x * c = c * circleUnit hκ (Circle.exp s) := by
  obtain ⟨κ', h1, h2⟩ : ∃ κ' : ℍ[ℝ], κ' * κ' = -1 ∧ ∀ x ∈ S, (x : ℍ[ℝ]) * κ' = κ' * x := by
    by_cases h : ∀ x ∈ S, x ∈ Subgroup.center (unitary ℍ[ℝ])
    · refine ⟨κ, hκ, fun x hx => ?_⟩
      have h1 := Subgroup.mem_center_iff.1 (h x hx) (circleUnit hκ (Circle.exp (Real.pi / 2)))
      have h2 := congrArg Subtype.val h1
      simpa [coe_circleUnit_exp] using h2.symm
    · push Not at h
      obtain ⟨y, hy, hy0⟩ := h
      obtain ⟨κ', h1, h2⟩ := exists_commute_of_notMem_center hy0
      exact ⟨κ', h1, fun x hx => h2 x (hS x hx y hy)⟩
  obtain ⟨c, h3⟩ : ∃ c : unitary ℍ[ℝ], ∀ x : ℍ[ℝ], x * κ' = κ' * x →
      star (c : ℍ[ℝ]) * x * c * κ = κ * (star (c : ℍ[ℝ]) * x * c) := by
    rcases eq_or_ne (κ' + κ) 0 with h0 | h0
    · exact ⟨1, fun x hx => by
        simpa [eq_neg_of_add_eq_zero_left h0, star_one] using hx⟩
    · have h3 : ‖‖κ' + κ‖⁻¹ • (κ' + κ)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      obtain ⟨c, hc⟩ : ∃ c : unitary ℍ[ℝ], (c : ℍ[ℝ]) = ‖κ' + κ‖⁻¹ • (κ' + κ) :=
        ⟨⟨_, mem_unitary_of_norm h3⟩, rfl⟩
      have h4 : κ' * c = c * κ := by
        rw [hc, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1, hκ, add_comm (-1)]
      have h5 : star (c : ℍ[ℝ]) * κ' = κ * star (c : ℍ[ℝ]) := by
        have h6 := congrArg star h4
        rw [star_mul, star_mul, star_eq_neg_of_mul_self h1, star_eq_neg_of_mul_self hκ] at h6
        simpa using h6
      exact ⟨c, fun x hx => by
        rw [mul_assoc, ← h4, mul_assoc, ← mul_assoc x, hx, mul_assoc, ← mul_assoc, h5]
        simp only [mul_assoc]⟩
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨s, hs, hsx⟩ := exists_circleUnit_exp hκ (x := c⁻¹ * x * c) (h3 x (h2 x hx))
  exact ⟨s, hs, by rw [hsx]; group⟩

/-- Curves on the circle have angles. -/
theorem exists_angle_path {f : unitInterval → ℂ} (hf : Continuous f) (hf1 : ∀ s, ‖f s‖ = 1) :
    ∃ θ : C(unitInterval, ℝ), ∀ s, f s = Circle.exp (θ s) := by
  let g : C(unitInterval, Circle) :=
    ⟨fun s => ⟨f s, mem_sphere_zero_iff_norm.2 (hf1 s)⟩, hf.subtype_mk _⟩
  obtain ⟨r, hr⟩ := Circle.exp_surjective (g 0)
  obtain ⟨θ, h, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts g r hr.symm
  exact ⟨θ, fun s => congrArg Subtype.val (congrFun h s).symm⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {ι : Type*}

/-- A locally constant square root `κ` of minus one, twisted by `q`, and smooth invariant functions
`v k` to the circle. -/
structure IsPhaseSystem (q : G → ℍ[ℝ]) (κ : N → ℍ[ℝ]) (v : ι → N → ℂ) : Prop where
  mul_self (x : N) : κ x * κ x = -1
  isLocallyConstant : IsLocallyConstant κ
  isTwisted : IsTwisted q κ
  contMDiff (k : ι) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (v k)
  norm_eq_one (k : ι) (x : N) : ‖v k x‖ = 1
  smul_eq (k : ι) (g : G) (x : N) : v k (g • x) = v k x

variable {κ : N → ℍ[ℝ]} {v : ι → N → ℂ}

namespace IsPhaseSystem

theorem ne_zero (hv : IsPhaseSystem q κ v) (k : ι) (x : N) : v k x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hv.norm_eq_one]; exact one_ne_zero)

/-- `κ` is constant on the image of a connected space. -/
theorem apply_eq (hv : IsPhaseSystem q κ v) {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {j : X → N} (hj : Continuous j) (x y : X) : κ (j x) = κ (j y) :=
  (hv.isLocallyConstant.comp_continuous hj).apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ x) (mem_univ y)

/-- The points near `x` where `κ` is constant and the functions have angles. -/
theorem exists_isOpen_slitPlane [Finite ι] (hv : IsPhaseSystem q κ v) (x : N) :
    ∃ V : Set N, IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, κ y = κ x) ∧
      ∀ y ∈ V, ∀ k, v k y / v k x ∈ Complex.slitPlane := by
  refine ⟨κ ⁻¹' {κ x} ∩ ⋂ k, (fun y => v k y / v k x) ⁻¹' Complex.slitPlane,
    (hv.isLocallyConstant _).inter (isOpen_iInter_of_finite fun k =>
      Complex.isOpen_slitPlane.preimage ((hv.contMDiff k).continuous.div_const _)), ⟨rfl, ?_⟩,
    fun y hy => hy.1, fun y hy k => mem_iInter.1 hy.2 k⟩
  simp [hv.ne_zero]

end IsPhaseSystem

variable [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} (e : OrientedFrame o)

/-- The angle of a function near a point, and its derivative. -/
theorem frameDeriv_arg_div {v : N → ℂ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ v) {x y : N}
    (hy : v y / v x ∈ Complex.slitPlane) (i : Fin 3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun z => (v z / v x).arg) y ∧
      Manifold.frameDeriv e.toFun i (fun z => (v z / v x).arg) y =
        (Manifold.frameDeriv e.toFun i v y / v y).im := by
  have hx : v x ≠ 0 := fun h => by simp [h] at hy
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (z / v x).arg) (v y) := by
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z / v x)).im) (v y) :=
      Complex.imCLM.contDiff.contDiffAt.comp (v y)
        (((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp (v y)
          (contDiffAt_id.div_const (v x)))
    simpa only [Complex.log_im] using h2
  have h2 : HasFDerivAt (fun z : ℂ => (z / v x).arg)
      (Complex.imCLM.comp ((v y)⁻¹ • (1 : ℂ →L[ℝ] ℂ))) (v y) := by
    have h3 : HasDerivAt (fun z => Complex.log (z / v x)) (v y)⁻¹ (v y) := by
      refine ((Complex.hasDerivAt_log hy).comp (v y) ((hasDerivAt_id (v y)).div_const (v x))
        ).congr_deriv ?_
      field_simp
    exact (Complex.imCLM.hasFDerivAt.comp (v y) h3.complexToReal_fderiv).congr_of_eventuallyEq
      (.of_forall fun z => (Complex.log_im _).symm)
  refine ⟨h1.comp_contMDiffAt (hv y), ?_⟩
  rw [Manifold.frameDeriv,
    show (fun z => (v z / v x).arg) = (fun z : ℂ => (z / v x).arg) ∘ v from rfl,
    mfderiv_comp y h2.differentiableAt.mdifferentiableAt ((hv y).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, h2.fderiv]
  show ((v y)⁻¹ * _).im = _
  rw [mul_comm, ← div_eq_mul_inv]
  rfl

variable [Fintype ι]

/-- **Abelian forms.**  The one-form with values in the multiples of `κ` which is the sum of the
derivatives of the angles of the functions `v k`, times `t k`. -/
def abelianForm (κ : N → ℍ[ℝ]) (v : ι → N → ℂ) (t : ι → ℝ) : Form N := fun i x =>
  (∑ k, t k * (Manifold.frameDeriv e.toFun i (v k) x / v k x).im) • κ x

namespace IsPhaseSystem

variable (hv : IsPhaseSystem q κ v) (t : ι → ℝ)
include hv

/-- The form is a pure gauge where `κ` is constant and the functions have angles. -/
theorem isUnitGauge_abelianForm {V : Set N} {x : N} (hx : ∀ y ∈ V, κ y = κ x)
    (hy : ∀ y ∈ V, ∀ k, v k y / v k x ∈ Complex.slitPlane) :
    IsUnitGauge e (abelianForm e κ v t) V fun y =>
      circleUnit (hv.mul_self x) (Circle.exp (∑ k, t k * (v k y / v k x).arg)) := by
  have h1 : ∀ r, HasDerivAt (fun r => (circleUnit (hv.mul_self x) (Circle.exp r) : ℍ[ℝ]))
      (circleUnit (hv.mul_self x) (Circle.exp r) * κ x) r := fun r => by
    have h3 := ((Real.hasDerivAt_cos r).smul_const (1 : ℍ[ℝ])).add
      ((Real.hasDerivAt_sin r).smul_const (κ x))
    refine (h3.congr_of_eventuallyEq (.of_forall fun s => coe_circleUnit_exp _ s)).congr_deriv ?_
    rw [coe_circleUnit_exp, add_mul, smul_mul_assoc, smul_mul_assoc, hv.mul_self, one_mul, smul_neg,
      neg_smul, add_comm]
  have h2 : ∀ y ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => ∑ k, t k * (v k y / v k x).arg) y ∧
      ∀ i, Manifold.frameDeriv e.toFun i (fun y => ∑ k, t k * (v k y / v k x).arg) y =
        ∑ k, t k * (Manifold.frameDeriv e.toFun i (v k) y / v k y).im := fun y hyV => by
    have h3 := fun k i => frameDeriv_arg_div e (hv.contMDiff k) (hy y hyV k) i
    have h4 : ∀ k, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => t k * (v k y / v k x).arg) y := fun k =>
      contMDiffAt_const.mul (h3 k 0).1
    refine ⟨ContMDiffAt.sum fun k _ => h4 k, fun i => ?_⟩
    rw [Manifold.frameDeriv_finsetSum e.toFun i Finset.univ
      (f := fun k y => t k * (v k y / v k x).arg) fun k _ => (h4 k).mdifferentiableAt (by simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (h3 k i).2]
    exact Manifold.frameDeriv_clm_apply e.toFun i (ContinuousLinearMap.mul ℝ ℝ (t k))
      ((h3 k i).1.mdifferentiableAt (by simp))
  have h3 : ContDiff ℝ ∞ fun r => (circleUnit (hv.mul_self x) (Circle.exp r) : ℍ[ℝ]) := by
    simp only [coe_circleUnit_exp]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  refine ⟨fun y hyV => (h3.contDiffAt.comp_contMDiffAt (h2 y hyV).1).contMDiffWithinAt,
    fun y hyV i => ?_⟩
  set s : N → ℝ := fun y => ∑ k, t k * (v k y / v k x).arg
  have h4 : e.deriv i (fun y => (circleUnit (hv.mul_self x) (Circle.exp (s y)) : ℍ[ℝ])) y =
      Manifold.frameDeriv e.toFun i s y •
        (circleUnit (hv.mul_self x) (Circle.exp (s y)) * κ x) := by
    set f : ℝ → ℍ[ℝ] := fun r => circleUnit (hv.mul_self x) (Circle.exp r)
    rw [OrientedFrame.deriv, Manifold.frameDeriv, show (fun y => f (s y)) = f ∘ s from rfl,
      mfderiv_comp y (h1 _).differentiableAt.mdifferentiableAt
        ((h2 y hyV).1.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (h1 _).hasFDerivAt.fderiv]
    rfl
  rw [h4, (h2 y hyV).2, mul_smul_comm, ← mul_assoc, (Unitary.mem_iff.1 (circleUnit (hv.mul_self x)
    (Circle.exp (s y))).2).1, one_mul, ← hx y hyV]
  rfl

/-- Abelian forms are flat. -/
theorem starCurvature_eq_zero [T2Space N] (a : Fin 3) (x : N) :
    starCurvature e (abelianForm e κ v t) a x = 0 := by
  obtain ⟨V, hV, hxV, h1, h2⟩ := hv.exists_isOpen_slitPlane x
  have h3 := hv.isUnitGauge_abelianForm e t h1 h2
  refine (starCurvature_congr_germ e (fun b => ?_) a).trans
    (starCurvature_gaugeTransform_zero_of_mem e hV h3.1 (fun y _ => CStarRing.norm_coe_unitary _)
      hxV a)
  filter_upwards [hV.mem_nhds hxV] with y hy
  rw [h3.2 y hy b, InstantonFloer.Closed.gaugeTransform,
    ← star_eq_inv_of_norm (CStarRing.norm_coe_unitary _)]
  simp

/-- Abelian forms are twisted connections. -/
theorem isConnection (ht : IsTwist e.toFun q) : IsConnection (𝓡 3) q (abelianForm e κ v t) := by
  have hd : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (Manifold.frameDeriv e.toFun i (v k)) := fun i k =>
    Manifold.contMDiff_frameDeriv (contMDiffOn_univ.1 (e.isFrame.contMDiffOn i)) (hv.contMDiff k)
  refine fun i => ⟨?_, fun x => ?_, fun g x => ?_⟩
  · have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ κ := fun x =>
      (contMDiffAt_const (c := κ x)).congr_of_eventuallyEq
        ((hv.isLocallyConstant {κ x}).mem_nhds rfl)
    have h2 : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x =>
        (Manifold.frameDeriv e.toFun i (v k) x / v k x).im := fun k x =>
      Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt
        ((contDiff_mul (𝕜 := ℝ)).contDiffAt.comp_contMDiffAt ((hd i k x).prodMk_space
          ((contDiffAt_inv ℝ (hv.ne_zero k x)).comp_contMDiffAt (hv.contMDiff k x))))
    exact (ContMDiff.sum fun k _ => contMDiff_const.mul (h2 k)).smul h1
  · rw [abelianForm, Quaternion.re_smul,
      Quaternion.star_eq_neg.1 (star_eq_neg_of_mul_self (hv.mul_self x)), smul_zero]
  · have h1 : ∀ k, Manifold.frameDeriv e.toFun i (v k) (g • x) =
        Manifold.frameDeriv e.toFun i (v k) x := fun k => by
      have h := (ht.isFrameIdentification g).frameDeriv_comp (mem_univ x) i
        ((hv.contMDiff k _).mdifferentiableAt (by simp))
      exact h.symm.trans
        (congrArg (fun f => Manifold.frameDeriv e.toFun i f x) (funext (hv.smul_eq k g)))
    simp only [abelianForm, h1, hv.smul_eq, hv.isTwisted g x]
    simp

variable (ht : IsTwist e.toFun q)
include ht

/-- **Transport of abelian forms.**  Over a map on which `κ` is constant and the functions have
angles, the transport is given by the sum of the angles. -/
theorem isTransportPotential {X : Type} [TopologicalSpace X] {j : X → N} (hj : Continuous j)
    {κ₀ : ℍ[ℝ]} (hκ₀ : κ₀ * κ₀ = -1) (hjκ : ∀ x, κ (j x) = κ₀) {θ : ι → X → ℝ}
    (hθ : ∀ k, Continuous (θ k)) {c : ι → ℂ} (hjv : ∀ k x, v k (j x) = c k * Circle.exp (θ k x)) :
    IsTransportPotential e (abelianForm e κ v t) j fun x =>
      circleUnit hκ₀ (Circle.exp (∑ k, t k * θ k x)) := by
  set w : X → unitary ℍ[ℝ] := fun x => circleUnit hκ₀ (Circle.exp (∑ k, t k * θ k x))
  have hA := hv.isConnection e t ht
  refine ⟨(PathTransport.trivial X _).gauge w, .of_forall_exists
    (fun a => ⟨(hA a).1, (hA a).2.1⟩) hj fun x => ?_, fun a b γ _ =>
      PathTransport.trivial_gauge_toFun _ _⟩
  obtain ⟨V, hV, hxV, h1, h2⟩ := hv.exists_isOpen_slitPlane (j x)
  refine ⟨V, _, hV, hxV, hv.isUnitGauge_abelianForm e t h1 h2, fun a b γ hγ => ?_⟩
  have h3 : ∀ k, θ k b - θ k a = (v k (j b) / v k (j x)).arg - (v k (j a) / v k (j x)).arg :=
    fun k => by
      have hc : c k ≠ 0 := fun h => hv.ne_zero k (j x) (by rw [hjv, h, zero_mul])
      have hG : Continuous fun s : unitInterval => (v k (j (γ s)) / v k (j x)).arg + θ k x :=
        (continuous_iff_continuousAt.2 fun s => (Complex.continuousAt_arg (h2 _ (hγ s) k)).comp
          (f := fun s : unitInterval => v k (j (γ s)) / v k (j x))
          (((hv.contMDiff k).continuous.comp (hj.comp γ.continuous)).div_const _).continuousAt).add
            continuous_const
      obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq ((hθ k).comp γ.continuous) hG fun s => by
        rw [hjv, hjv, mul_div_mul_left _ _ hc, ← Circle.coe_div, Circle.exp_add, Circle.exp_arg,
          div_mul_cancel]
        rfl
      have e0 := hm 0
      have e1 := hm 1
      simp only [Function.comp_apply, γ.source, γ.target] at e0 e1
      linear_combination e1 - e0
  obtain rfl := hjκ x
  rw [PathTransport.trivial_gauge_toFun]
  simp only [w, Function.comp_apply, inv_circleUnit_mul, ← Finset.sum_sub_distrib, ← mul_sub, h3]

variable [T2Space N]

/-- The transports of abelian forms lie in a circle. -/
theorem exists_toFun_eq_circleUnit {X : Type} [TopologicalSpace X] {j : X → N} (hj : Continuous j)
    {τ : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e (abelianForm e κ v t) j τ)
    {a b : X} (γ : Path a b) : ∃ z, τ.toFun γ = circleUnit (hv.mul_self (j a)) z := by
  have h1 := fun k => exists_angle_path ((hv.contMDiff k).continuous.comp (hj.comp γ.continuous))
    fun s => hv.norm_eq_one k _
  choose θ hθ using h1
  have hA := hv.isConnection e t ht
  have hflat : ∀ s, (j ∘ γ) s ∈ flatPart e (abelianForm e κ v t) := fun s =>
    Eventually.of_forall fun y a => hv.starCurvature_eq_zero e t a y
  obtain ⟨τ', hτ', hw⟩ := hv.isTransportPotential e t ht (hj.comp γ.continuous)
    (hv.mul_self (j a)) (fun s => (hv.apply_eq (hj.comp γ.continuous) s 0).trans (by simp))
    (fun k => (θ k).continuous) (c := 1) fun k s => (hθ k s).trans (one_mul _).symm
  rw [toFun_eq_of_eq (fun a => ⟨(hA a).1, (hA a).2.1⟩) (hj.comp γ.continuous) hflat hτ' hτ
    (a := 0) (b := 1) ⟨ContinuousMap.id _, rfl, rfl⟩ γ fun s => rfl, hw _ fun _ => mem_univ _,
    inv_circleUnit_mul]
  exact ⟨_, rfl⟩

/-- The holonomies of abelian forms commute. -/
theorem commute_holonomyHom {X : Type} [TopologicalSpace X] {j : X → N} (hj : Continuous j)
    {τ : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e (abelianForm e κ v t) j τ) {a : X}
    (x y : FundamentalGroup X a) : Commute (τ.holonomyHom a x) (τ.holonomyHom a y) := by
  induction x using Quotient.inductionOn with | _ γ => ?_
  induction y using Quotient.inductionOn with | _ δ => ?_
  obtain ⟨z, hz⟩ := hv.exists_toFun_eq_circleUnit e t ht hj hτ γ
  obtain ⟨w, hw⟩ := hv.exists_toFun_eq_circleUnit e t ht hj hτ δ
  show Commute (τ.toFun γ)⁻¹ (τ.toFun δ)⁻¹
  rw [hz, hw]
  exact ((Commute.all z w).map _).inv_inv

variable [MeasurableSpace N] [BorelSpace N]

/-- The Chern-Simons function vanishes at abelian forms. -/
theorem chernSimons_eq_zero : chernSimons e (abelianForm e κ v t) = 0 := by
  rw [chernSimons_eq_of_starCurvature_eq_zero (fun a => (hv.isConnection e t ht a).2.1)
    (funext₂ fun a x => hv.starCurvature_eq_zero e t a x)]
  have h : ∀ (r s u : ℝ) x, inner ℝ (r • κ x) (s • κ x * u • κ x) = 0 := fun r s u x => by
    rw [smul_mul_smul_comm, hv.mul_self, real_inner_smul_left, real_inner_smul_right,
      Quaternion.inner_def]
    simp [Quaternion.star_eq_neg.1 (star_eq_neg_of_mul_self (hv.mul_self x))]
  simp only [abelianForm, h, integral_zero, mul_zero]

/-- **The values of the Chern-Simons function** at connections equivalent to abelian forms are
multiples of the order of the group. -/
theorem exists_chernSimons_eq_card_mul [CompactSpace N] [Finite G] {A : Form N}
    (hA : IsConnection (𝓡 3) q A) (h : IsGaugeEquivalent e.toFun q A (abelianForm e κ v t)) :
    ∃ k : ℤ, chernSimons e A = Nat.card G * k := by
  obtain ⟨u, hu, hAu⟩ := h
  obtain ⟨k, hk⟩ := exists_gaugeDegree_eq_card_mul ht hu
  have h1 := chernSimons_gaugeTransform e (fun a => ⟨(hA a).1, (hA a).2.1⟩) ⟨hu.1, hu.2.1⟩
  have h2 : chernSimons e (InstantonFloer.Closed.gaugeTransform e u A) = 0 :=
    (congrArg (chernSimons e) hAu).trans (hv.chernSimons_eq_zero e t ht)
  exact ⟨-k, by push_cast; linarith⟩

end IsPhaseSystem

end FurtherProofs.PropertyP

end
