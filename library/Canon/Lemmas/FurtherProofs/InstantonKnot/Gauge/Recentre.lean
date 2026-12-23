/-
A connection of a bundle of quaternion algebras as the reference connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Twist

/-!
# Change of the reference connection

Every connection of a bundle of quaternion algebras can be made the reference connection.  The
gauges and the smooth sections stay the same, and the covariant derivatives of sections and forms
for the connection become the derivatives of the new bundle.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.recentre`: the bundle with another reference
  connection.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.forms_deriv_twist`: derivatives of forms for another
  connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gradient_recentre`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.extDeriv_recentre`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.divergence_recentre`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- **Derivatives of forms for another connection.** -/
theorem MetricBundle.forms_deriv_twist [CompleteSpace E] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {b : Fin n → M → V →ₗ[ℝ] V} (hb : F.IsSkewForm b) (i : Fin n)
    (a : M → PiLp 2 fun _ : Fin n => V) (x : M) (j : Fin n) :
    (F.twist hb).forms.deriv i a x j = F.forms.deriv i a x j + b i x (a x j) := by
  set k := T.index x
  have h1 : (F.twist hb).forms.form k i x (F.forms.turn k x (a x)) =
      F.forms.form k i x (F.forms.turn k x (a x)) +
        F.forms.turn k x (WithLp.toLp 2 fun l => b i x (a x l)) := by
    refine PiLp.ext fun l => ?_
    rw [forms_form_apply, PiLp.add_apply, forms_form_apply]
    have h2 : (F.twist hb).form k i x (F.forms.turn k x (a x) l) =
        F.form k i x (F.forms.turn k x (a x) l) +
          F.forms.turn k x (WithLp.toLp 2 fun l => b i x (a x l)) l := by
      refine congrArg (F.form k i x (F.forms.turn k x (a x) l) + ·) ?_
      show F.turn k x (b i x ((F.turn k x).symm _)) = _
      simp only [forms_turn_apply, map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rw [h2]
    abel
  have h3 : (F.twist hb).forms.deriv i a x = (F.forms.turn k x).symm
      (frameDeriv T.frame i (F.forms.read k a) x +
        (F.twist hb).forms.form k i x (F.forms.turn k x (a x))) := rfl
  rw [h3, h1, ← add_assoc, map_add, LinearIsometryEquiv.symm_apply_apply]
  rfl

namespace QuaternionBundle

/-- The inner product of the quaternions is invariant. -/
private theorem inner_lie_add_inner_lie (a p q : ℍ[ℝ]) : ⟪⁅a, p⁆, q⟫ + ⟪p, ⁅a, q⁆⟫ = 0 := by
  simp only [Ring.lie_def, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_sub,
    Quaternion.re_star, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

variable {F : QuaternionBundle T} {A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]} {x : M}

/-- The brackets with a smooth form are a form with values in the skew maps. -/
theorem isSkewForm_bracket [CompleteSpace E] (hA : F.forms.IsSmooth A) : F.IsSkewForm fun i x =>
    LinearMap.mulLeft ℝ (A x i) - LinearMap.mulRight ℝ (A x i) where
  contMDiffOn k i p := by
    have h1 := MetricBundle.isSmooth_forms_iff.1 hA k i
    have h2 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun x => (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip).toContinuousBilinearMap
          (∑ j, T.turn k x i j • F.turn k x (A x j)) p) (T.source k) :=
      (ContinuousLinearMap.contMDiff _).comp_contMDiffOn h1 |>.clm_apply contMDiffOn_const
    refine h2.congr fun x _ => ?_
    show ∑ j, T.turn k x i j • F.turn k x (A x j * (F.turn k x).symm p -
      (F.turn k x).symm p * A x j) = (∑ j, T.turn k x i j • F.turn k x (A x j)) * p -
        p * ∑ j, T.turn k x i j • F.turn k x (A x j)
    simp only [map_sub, F.turn_mul, LinearIsometryEquiv.apply_symm_apply, Finset.sum_mul,
      Finset.mul_sum, smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
  inner i x p q := inner_lie_add_inner_lie _ p q

variable [FiniteDimensional ℝ E]

/-- The bundle with the connection `A` as its reference connection. -/
def recentre (F : QuaternionBundle T) (hA : F.forms.IsSmooth A) : QuaternionBundle T :=
  F.twist (isSkewForm_bracket hA) fun i x p q => by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    noncomm_ring

variable (hA : F.forms.IsSmooth A)

/-- The covariant derivative of a section along a vector of the frame. -/
theorem deriv_recentre (i : Fin n) (f : M → ℍ[ℝ]) (x : M) :
    (F.recentre hA).deriv i f x = F.deriv i f x + ⁅A x i, f x⁆ :=
  MetricBundle.deriv_twist (isSkewForm_bracket hA) i f x

/-- The covariant derivative of a section. -/
theorem gradient_recentre (f : M → ℍ[ℝ]) : (F.recentre hA).gradient f = F.covForm A f :=
  funext fun x => PiLp.ext fun i => deriv_recentre hA i f x

/-- The covariant derivative of a form. -/
theorem forms_deriv_recentre (i : Fin n) (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M)
    (j : Fin n) :
    (F.recentre hA).forms.deriv i a x j = F.forms.deriv i a x j + ⁅A x i, a x j⁆ :=
  MetricBundle.forms_deriv_twist (isSkewForm_bracket hA) i a x j

/-- The covariant exterior derivative. -/
theorem extDeriv_recentre (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : M) :
    (F.recentre hA).extDeriv a i j x = F.covExtDeriv A a i j x := by
  show (F.recentre hA).forms.deriv i a x j - (F.recentre hA).forms.deriv j a x i =
    F.forms.deriv i a x j - F.forms.deriv j a x i + ⁅A x i, a x j⁆ - ⁅A x j, a x i⁆
  rw [forms_deriv_recentre, forms_deriv_recentre]
  abel

/-- The covariant divergence. -/
theorem divergence_recentre (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    (F.recentre hA).divergence a x = F.divergence a x + ∑ i, ⁅A x i, a x i⁆ := by
  rw [MetricBundle.divergence, MetricBundle.divergence, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => forms_deriv_recentre hA i a x i

/-- The sections which are connections are the same. -/
theorem isConnection_recentre : (F.recentre hA).IsConnection a ↔ F.IsConnection a := .rfl

end QuaternionBundle

end FurtherProofs.InstantonKnot
