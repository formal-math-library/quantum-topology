/-
Rotations which make a full turn round a circle, as sections of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Winding

/-!
# Sections over the product with the circle

Let a bundle over the product of `S` and the circle come from `S`, and let `ξ` be a smooth section
of imaginary unit quaternions over `S`.  The unit quaternions of the rotations about the axis `ξ`,
which make a full turn across the lower half of the circle, are a smooth section away from the point
`1` of the circle, where their sign changes.

## Main definition

* `FurtherProofs.Orbifold.Join.ringSign`: the other sign on the lower half of the circle.

## Main results

* `FurtherProofs.Orbifold.Join.norm_ringRotor`: unit quaternions.
* `FurtherProofs.Orbifold.Join.isSmoothAt_ringRotor`,
  `FurtherProofs.Orbifold.Join.isSmoothAt_ringSign_smul_ringRotor`: **smoothness**.
-/

open scoped Manifold ContDiff Quaternion Real Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {S : Type*} {ξ : S → ℍ[ℝ]} {p : S × Circle}

open scoped Classical in
/-- The sign is negative on the lower half of the circle. -/
def ringSign (p : S × Circle) : ℝ := if (p.2 : ℂ).im < 0 then -1 else 1

theorem ringRotor_eq_one (h : 0 ≤ (p.2 : ℂ).im) : ringRotor ξ p = 1 := if_neg h.not_gt

theorem ringSign_eq_one (h : 0 ≤ (p.2 : ℂ).im) : ringSign p = 1 := if_neg h.not_gt

theorem ringSign_eq_neg_one (h : (p.2 : ℂ).im < 0) : ringSign p = -1 := if_pos h

theorem norm_ringRotor (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (p : S × Circle) :
    ‖ringRotor ξ p‖ = 1 := by
  rw [ringRotor]
  split_ifs
  exacts [norm_rotor (h1 _) _, norm_one]

variable [TopologicalSpace S]

/-- Away from `1` the turn is not there on the upper half of the circle. -/
theorem eventually_ringRotor_eq_one (h : 0 ≤ (p.2 : ℂ).im) (hp : (p.2 : ℂ) ≠ 1) :
    ∀ᶠ q in 𝓝 p, ringRotor ξ q = 1 := by
  have hc : Continuous fun q : S × Circle => (q.2 : ℂ) := by fun_prop
  obtain h | h := h.lt_or_eq
  · filter_upwards [(Complex.continuous_im.comp hc).continuousAt.eventually_const_lt h] with q hq
      using ringRotor_eq_one hq.le
  · have h1 : (p.2 : ℂ).re < -(1 / 2) := by
      rw [(circle_eq_one_or_eq_neg_one h.symm).resolve_left hp]
      norm_num
    filter_upwards [(Complex.continuous_re.comp hc).continuousAt.eventually_lt_const h1] with q hq
    rw [ringRotor]
    split_ifs
    · rw [Real.smoothTransition.zero_of_nonpos (by
        have : (q.2 : ℂ).re < -(1 / 2) := hq
        linarith)]
      simp [rotor]
    · rfl

/-- Away from `-1` the turn is full or not there on the upper half of the circle. -/
theorem eventually_ringSign_smul_ringRotor_eq_one (h : 0 ≤ (p.2 : ℂ).im) (hp : (p.2 : ℂ) ≠ -1) :
    ∀ᶠ q in 𝓝 p, ringSign q • ringRotor ξ q = 1 := by
  have hc : Continuous fun q : S × Circle => (q.2 : ℂ) := by fun_prop
  obtain h | h := h.lt_or_eq
  · filter_upwards [(Complex.continuous_im.comp hc).continuousAt.eventually_const_lt h] with q hq
    have hq : 0 < (q.2 : ℂ).im := hq
    rw [ringRotor_eq_one hq.le, ringSign_eq_one hq.le, one_smul]
  · have h1 : 1 / 2 < (p.2 : ℂ).re := by
      rw [(circle_eq_one_or_eq_neg_one h.symm).resolve_right hp]
      norm_num
    filter_upwards [(Complex.continuous_re.comp hc).continuousAt.eventually_const_lt h1] with q hq
    obtain h2 | h2 := lt_or_ge (q.2 : ℂ).im 0
    · rw [ringRotor, if_pos h2, ringSign_eq_neg_one h2, Real.smoothTransition.one_of_one_le (by
        have : 1 / 2 < (q.2 : ℂ).re := hq
        linarith)]
      simp [rotor]
    · rw [ringRotor_eq_one h2, ringSign_eq_one h2, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [OrbifoldSpace I (S × Circle)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [OrbifoldSpace I' S]
  {n : ℕ} {T : MetricFrame I (S × Circle) (n + 1)} {TS : MetricFrame I' S n}
  {G : QuaternionBundle TS} {F : QuaternionBundle T}
  (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
    (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p) (hξ : G.IsSmooth ξ)
include hF hξ

/-- The rotations are smooth over the lower half of the circle. -/
private theorem isSmoothAt_of_im_neg (h : (p.2 : ℂ).im < 0) : F.IsSmoothAt (ringRotor ξ) p := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
  obtain ⟨w, hw, hwe, hwF⟩ := hF (-t / (2 * π), p.1)
  have hp : w (-t / (2 * π), p.1) = p := hwe.self_of_nhds.trans (Prod.ext rfl (by
    rw [← ht]
    beta_reduce
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg]))
  have h1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : IsSmoothFunction (𝓘(ℝ, ℝ).prod I')
      fun p : ℝ × S => φ (π * Real.smoothTransition (Real.cos (2 * π * p.1) + 1 / 2)) :=
    (hφ.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
        contDiff_const)))).contMDiff.comp contMDiff_fst
  have h2 : G.cylinder.IsSmooth fun p : ℝ × S =>
      rotor (Real.smoothTransition (Real.cos (2 * π * p.1) + 1 / 2)) (ξ p.2) := by
    have h2 (r : ℝ) : (r : ℍ[ℝ]) = r • 1 := by rw [← Quaternion.coe_mul_eq_smul, mul_one]
    simp only [rotor, h2]
    exact (MetricBundle.IsSmooth.smul (h1 Real.contDiff_cos) QuaternionBundle.isSmooth_one).add
      (MetricBundle.IsSmooth.smul (h1 Real.contDiff_sin) hξ.comp_snd)
  rw [← hp, ← hwF.isCovered.isSmoothAt_comp_iff hw]
  refine (h2.isSmoothAt _).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun q => ((w q).2 : ℂ).im) (-t / (2 * π), p.1) :=
    (show Continuous fun q : S × Circle => (q.2 : ℂ).im by fun_prop).continuousAt.comp
      (w.continuousAt hw)
  filter_upwards [hwe, hc.eventually_lt_const (hp.symm ▸ h)] with q hq hq'
  have h3 : (Circle.exp (-(2 * π * q.1)) : ℂ).re = Real.cos (2 * π * q.1) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [Function.comp_apply, ringRotor, if_pos hq', hq, h3]

/-- **The rotations are smooth** away from the point `1` of the circle. -/
theorem isSmoothAt_ringRotor (hp : (p.2 : ℂ) ≠ 1) : F.IsSmoothAt (ringRotor ξ) p := by
  obtain h | h := lt_or_ge (p.2 : ℂ).im 0
  · exact isSmoothAt_of_im_neg hF hξ h
  · exact (QuaternionBundle.isSmooth_one.isSmoothAt p).congr_of_eventuallyEq
      (eventually_ringRotor_eq_one h hp)

/-- **With the other sign** on the lower half of the circle the rotations are smooth away from the
point `-1`. -/
theorem isSmoothAt_ringSign_smul_ringRotor (hp : (p.2 : ℂ) ≠ -1) :
    F.IsSmoothAt (fun q => ringSign q • ringRotor ξ q) p := by
  obtain h | h := lt_or_ge (p.2 : ℂ).im 0
  · have h1 : IsSmoothFunctionAt I (fun _ : S × Circle => (-1 : ℝ)) p := contMDiffAt_const
    refine (MetricBundle.IsSmoothAt.smul h1
      (isSmoothAt_of_im_neg hF hξ h)).congr_of_eventuallyEq ?_
    have hc : Continuous fun q : S × Circle => (q.2 : ℂ).im := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt_const h] with q hq
    rw [ringSign_eq_neg_one hq]
  · exact (QuaternionBundle.isSmooth_one.isSmoothAt p).congr_of_eventuallyEq
      (eventually_ringSign_smul_ringRotor_eq_one h hp)

end FurtherProofs.Orbifold.Join
