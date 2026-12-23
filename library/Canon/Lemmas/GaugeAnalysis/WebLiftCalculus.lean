/-
Smoothness and derivatives of unit quaternions over smooth rotations.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame

/-!
# Quaternions over smooth rotations

A continuous family of unit quaternions over a smooth family of rotations `R` is smooth, and where
the derivative of `R` is `R a - b R` for skew `a` and `b`, its derivative is
`g (spinValue a) - (spinValue b) g`.

## Main results

* `GaugeAnalysis.contDiffAt_of_liftsRotation`: smoothness.
* `GaugeAnalysis.fderiv_of_liftsRotation`: the derivative.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The conjugate of a real multiple of a quaternion is that multiple of the conjugate. -/
local instance starModule_quaternion_real : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r q => by simp [Quaternion.star_smul]⟩

/-- The quaternion read off the trace and the skew part of a map of vectors. -/
def quaternionPart (S : End3) : ℍ[ℝ] :=
  ((S (EuclideanSpace.single 0 1) 0 + S (EuclideanSpace.single 1 1) 1 +
      S (EuclideanSpace.single 2 1) 2 + 1) / 4) • (1 : ℍ[ℝ]) +
    ((S (EuclideanSpace.single 1 1) 2 - S (EuclideanSpace.single 2 1) 1) / 4) •
      imQuaternion (EuclideanSpace.single 0 1) +
    ((S (EuclideanSpace.single 2 1) 0 - S (EuclideanSpace.single 0 1) 2) / 4) •
      imQuaternion (EuclideanSpace.single 1 1) +
    ((S (EuclideanSpace.single 0 1) 1 - S (EuclideanSpace.single 1 1) 0) / 4) •
      imQuaternion (EuclideanSpace.single 2 1)

/-- The quaternion part of a rotation is the real part times the quaternion over it. -/
theorem quaternionPart_eq {q : ℍ[ℝ]} {S : End3} (h : LiftsRotation q S) :
    quaternionPart S = q.re • q := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h.1, one_mul]
  have e := fun l : Fin 3 => h.2 (EuclideanSpace.single l (1 : ℝ))
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [Quaternion.ext_iff, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at e0 e1 e2
  ext <;> simp [quaternionPart, im_re, im_imI, im_imJ, im_imK] <;> linarith

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Z → ℍ[ℝ]} {R : Z → End3}
  {z : Z}

/-- **A continuous family of quaternions over smooth rotations is smooth.** -/
theorem contDiffAt_of_liftsRotation (hg : ContinuousAt g z) (hR : ContDiffAt ℝ ∞ R z)
    (hl : ∀ᶠ r in 𝓝 z, LiftsRotation (g r) (R r)) : ContDiffAt ℝ ∞ g z := by
  have hz := hl.self_of_nhds
  set S : Z → End3 := fun r => star (R z) * R r
  set e : Z → ℍ[ℝ] := fun r => star (g z) * g r
  have hS : ContDiffAt ℝ ∞ S z := contDiffAt_const.mul hR
  have hpos : ∀ᶠ r in 𝓝 z, 0 < (e r).re := by
    have hc : ContinuousAt (fun r => (e r).re) z :=
      Quaternion.continuous_re.continuousAt.comp (continuousAt_const.mul hg)
    refine hc.eventually_const_lt ?_
    simp [e, (ParallelFrame.unit_mul_star hz.1).2]
  have heq : ∀ᶠ r in 𝓝 z, g r = g z * (‖quaternionPart (S r)‖⁻¹ • quaternionPart (S r)) := by
    filter_upwards [hl, hpos] with r hr hp
    have he : LiftsRotation (e r) (S r) :=
      ParallelFrame.lifts_mul (ParallelFrame.lifts_star hz).1 hr
    rw [quaternionPart_eq he, norm_smul, he.1, mul_one, Real.norm_of_nonneg hp.le, smul_smul,
      inv_mul_cancel₀ hp.ne', one_smul, ← mul_assoc, (ParallelFrame.unit_mul_star hz.1).1, one_mul]
  have hQ : ContDiff ℝ ∞ quaternionPart := by
    have hc : ∀ k l, ContDiff ℝ ∞ fun S : End3 => S (EuclideanSpace.single k 1) l := fun k l =>
      ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single k (1 : ℝ)))).contDiff
    unfold quaternionPart
    exact ((((((hc 0 0).add (hc 1 1)).add (hc 2 2)).add contDiff_const).div_const 4).smul
      contDiff_const |>.add ((((hc 1 2).sub (hc 2 1)).div_const 4).smul contDiff_const) |>.add
      ((((hc 2 0).sub (hc 0 2)).div_const 4).smul contDiff_const) |>.add
      ((((hc 0 1).sub (hc 1 0)).div_const 4).smul contDiff_const))
  have hne : quaternionPart (S z) ≠ 0 := by
    have he : LiftsRotation (e z) (S z) :=
      ParallelFrame.lifts_mul (ParallelFrame.lifts_star hz).1 hz
    rw [quaternionPart_eq he]
    simp [e, (ParallelFrame.unit_mul_star hz.1).2]
  have hQS : ContDiffAt ℝ ∞ (fun r => quaternionPart (S r)) z := hQ.contDiffAt.comp z hS
  exact ((contDiffAt_const.mul (((hQS.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul
    hQS))).congr_of_eventuallyEq heq

/-- The imaginary quaternions of vectors as a continuous linear map. -/
def imQuaternionCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := imQuaternion
      map_add' := fun v w => by ext <;> simp [im_re, im_imI, im_imJ, im_imK]
      map_smul' := fun c v => by ext <;> simp [im_re, im_imI, im_imJ, im_imK] }

/-- An imaginary quaternion that commutes with all imaginary quaternions vanishes. -/
theorem eq_zero_of_commute {Y : ℍ[ℝ]} (h0 : Y.re = 0)
    (h : ∀ v, Y * imQuaternion v = imQuaternion v * Y) : Y = 0 := by
  have e0 := h (EuclideanSpace.single 0 1)
  have e1 := h (EuclideanSpace.single 1 1)
  simp [Quaternion.ext_iff, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at e0 e1
  ext <;> simp <;> linarith

/-- **The derivative of quaternions over rotations.** -/
theorem fderiv_of_liftsRotation (hg : DifferentiableAt ℝ g z) (hR : DifferentiableAt ℝ R z)
    (hl : ∀ᶠ r in 𝓝 z, LiftsRotation (g r) (R r)) {v : Z} {a b : End3} (ha : star a = -a)
    (hb : star b = -b) (hd : fderiv ℝ R z v = R z * a - b * R z) :
    fderiv ℝ g z v = g z * spinValue a - spinValue b * g z := by
  have hz := hl.self_of_nhds
  obtain ⟨hq, hq'⟩ := ParallelFrame.unit_mul_star hz.1
  set q := g z with hq0
  set α := spinValue a with hα
  set β := spinValue b with hβ
  have hsα : star α = -α := Quaternion.star_eq_neg.2 (spin_re a)
  have hsβ : star β = -β := Quaternion.star_eq_neg.2 (spin_re b)
  set K := fderiv ℝ g z v - q * α + β * q with hK
  have hsK : star (fderiv ℝ g z v) = star K - α * star q + star q * β := by
    simp only [hK, star_add, star_sub, star_mul, hsα, hsβ, neg_mul, mul_neg]
    abel
  have h1 : star K * q + star q * K = 0 := by
    have e : fderiv ℝ (fun r => star (g r) * g r) z v = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℍ[ℝ]))
        (hl.mono fun r hr => (ParallelFrame.unit_mul_star hr.1).2)]
      simp
    rw [fderiv_fun_mul' hg.star hg, fderiv_star] at e
    simp only [_root_.add_apply, _root_.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.comp_apply, smul_eq_mul] at e
    change star q * fderiv ℝ g z v + star (fderiv ℝ g z v) * q = 0 at e
    rw [← e, hsK]
    simp only [hK, add_mul, sub_mul, mul_add, mul_sub, ← mul_assoc, hq', one_mul]
    simp only [mul_assoc, hq', mul_one]
    abel
  have h2 : ∀ x, K * imQuaternion x * star q + q * imQuaternion x * star K = 0 := fun x => by
    have hev : (fun r => imQuaternion (R r x)) =ᶠ[𝓝 z]
        fun r => g r * imQuaternion x * star (g r) := hl.mono fun r hr => hr.2 x
    have eL : HasFDerivAt (fun r => imQuaternion (R r x))
        (imQuaternionCLM.comp ((fderiv ℝ R z).flip x)) z :=
      imQuaternionCLM.hasFDerivAt.comp z
        ((hR.hasFDerivAt.clm_apply (hasFDerivAt_const x z)).congr_fderiv (by simp))
    have eR := (hg.hasFDerivAt.mul_const' (imQuaternion x)).mul' hg.hasFDerivAt.star
    have e := congrArg (fun T : Z →L[ℝ] ℍ[ℝ] => T v)
      (eL.congr_of_eventuallyEq hev.symm |>.unique eR)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hd,
      _root_.add_apply, _root_.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul] at e
    change imQuaternion ((R z * a - b * R z) x) = q * imQuaternion x * star (fderiv ℝ g z v) +
      fderiv ℝ g z v * imQuaternion x * star q at e
    rw [show imQuaternion ((R z * a - b * R z) x) =
        imQuaternion (R z (a x)) - imQuaternion (b (R z x)) from
          map_sub imQuaternionCLM _ _, hz.2, ParallelFrame.spin_commutator ha,
      ParallelFrame.spin_commutator hb, hz.2, ← hα, ← hβ, hsK,
      show fderiv ℝ g z v = K + q * α - β * q by simp only [hK]; abel] at e
    rw [← sub_eq_zero] at e ⊢
    rw [sub_zero, ← neg_eq_zero, ← e]
    noncomm_ring
  have hY : star q * K = 0 := by
    refine eq_zero_of_commute ?_ fun x => ?_
    · have h3 := congrArg QuaternionAlgebra.re h1
      simp [Quaternion.re_mul] at h3 ⊢
      linarith
    · have h3 := congrArg (fun y => star q * y * q) (h2 x)
      simp only [mul_add, add_mul, mul_zero, zero_mul, mul_assoc, hq', mul_one] at h3
      rw [← mul_assoc (star q) q, hq', one_mul,
        show star K * q = -(star q * K) from eq_neg_of_add_eq_zero_left h1, mul_neg,
        ← sub_eq_add_neg, sub_eq_zero] at h3
      simpa only [mul_assoc] using h3
  have hK0 : K = 0 := by rw [← one_mul K, ← hq, mul_assoc, hY, mul_zero]
  calc fderiv ℝ g z v = K + (q * α - β * q) := by rw [hK]; abel
    _ = q * α - β * q := by rw [hK0, zero_add]

end GaugeAnalysis

end
