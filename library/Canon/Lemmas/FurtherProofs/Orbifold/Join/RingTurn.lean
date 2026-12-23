/-
The automorphism of a bundle over the product of a surface and the circle which is dual to the
surface.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SignedConjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection

/-!
# The automorphism dual to a surface in a ring

Let `ξ` be a section of imaginary units over a closed two-orbifold `S`.  On the product of `S` and
the circle the rotations about the axis `ξ` make a full turn across the lower half of the circle.
They are an automorphism of the bundle over the product.

## Main result

* `FurtherProofs.Orbifold.Join.exists_isTurn_ring`
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {S : Type*} {ξ : S → ℍ[ℝ]}

private theorem norm_ringRotor (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (x : S × Circle) :
    ‖ringRotor ξ x‖ = 1 := by
  rw [ringRotor]
  split_ifs
  exacts [norm_rotor (h1 _) _, norm_one]

/-- Near the upper half of the circle the unit quaternions are real. -/
private theorem ringRotor_eq_or {x : S × Circle} (hx : -(1 / 2) < (x.2 : ℂ).im) :
    ringRotor ξ x = 1 ∨ ringRotor ξ x = -1 := by
  rw [ringRotor]
  split_ifs with h
  · have h1 := Circle.normSq_coe x.2
    rw [Complex.normSq_apply] at h1
    obtain h2 | h2 := le_total 0 (x.2 : ℂ).re
    · right
      rw [Real.smoothTransition.one_of_one_le (by nlinarith), rotor]
      simp
    · left
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), rotor]
      simp
  · exact .inl rfl

variable [TopologicalSpace S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [OrbifoldSpace I S] {TS : MetricFrame I S 2} {G : QuaternionBundle TS}
  [OrbifoldSpace (𝓡 3) (S × Circle)] {T : MetricFrame (𝓡 3) (S × Circle) 3} {F : QuaternionBundle T}

/-- **The automorphism dual to the surface** in the product of the surface and the circle, and its
square, which is a gauge transformation. -/
theorem exists_isTurn_ring [CompactSpace S] (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p) (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) :
    ∃ U b, F.IsTurn F U b ∧ (∀ x q, U x q = ringRotor ξ x * q * (ringRotor ξ x)⁻¹) ∧
      ∃ v ∈ F.gaugeGroup, ∀ x q, U x (U x q) = v x * q * (v x)⁻¹ := by
  have h (x : S × Circle) : (∀ᶠ y in 𝓝 x, F.IsSmoothAt (ringRotor ξ) y) ∨
      ∀ᶠ y in 𝓝 x, ringRotor ξ y = 1 ∨ ringRotor ξ y = -1 := by
    have hc : Continuous fun y : S × Circle => (y.2 : ℂ).im := by fun_prop
    obtain hx | hx := lt_or_ge (x.2 : ℂ).im 0
    · left
      have h2 : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × S =>
          Real.smoothTransition (Real.cos (2 * π * p.1) + 1 / 2) :=
        (Real.smoothTransition.contDiff.comp ((Real.contDiff_cos.comp (contDiff_const.mul
          contDiff_id)).add contDiff_const)).contMDiff.comp contMDiff_fst
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with y hy
      obtain ⟨t, ht⟩ := Circle.exp_surjective y.2
      obtain ⟨e, he, he', hGF⟩ := hF (-t / (2 * π), y.1)
      have h3 : e (-t / (2 * π), y.1) = y := he'.eq_of_nhds.trans (Prod.ext rfl (by
        rw [← ht, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg]))
      have h4 : F.IsSmoothAt (ringRotor ξ) (e (-t / (2 * π), y.1)) := by
        rw [← hGF.isCovered.isSmoothAt_comp_iff he]
        refine (isSmoothAt_rotor (F := G.cylinder) (h2.isSmoothFunctionAt _)
          (hξ.comp_snd.isSmoothAt _)).congr_of_eventuallyEq ?_
        filter_upwards [he', (e.continuousAt he).eventually
          ((isOpen_lt hc continuous_const).mem_nhds (h3.symm ▸ hy))] with p hp hp'
        rw [Function.comp_apply, ringRotor, if_pos hp', hp, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rwa [h3] at h4
    · right
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
        ((by norm_num : -(1 / 2 : ℝ) < 0).trans_le hx)] with y hy using ringRotor_eq_or hy
  obtain ⟨U, b, hU, hUR⟩ := QuaternionBundle.exists_isBundleMap_of_sign (norm_ringRotor h1) h
  refine ⟨U, b, hU.isTurn, hUR, _, QuaternionBundle.mul_self_mem_gaugeGroup (norm_ringRotor h1) h,
    fun x q => ?_⟩
  simp [hUR, mul_assoc]

end FurtherProofs.Orbifold.Join
