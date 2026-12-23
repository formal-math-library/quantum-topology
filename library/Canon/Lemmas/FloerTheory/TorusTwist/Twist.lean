/-
A one-parameter group of orientation preserving twists of the torus of two angles.
-/
import Canon.Lemmas.FloerTheory.TorusTwist.Coordinates
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Twists of the torus that fix the standard circles

The parabolic Möbius maps of the circle with fixed point `-1` form a group with one parameter.
Applied to the second angle, with the parameter `a χ(u)` at the first angle `u`, they give a
group of diffeomorphisms of the torus that preserve the orientation, fix the two circles through
the angle `π` pointwise and are the identity where the first angle has non-negative cosine.  For
`a ≠ 0` they are not holomorphic.

## Main results

* `FloerTheory.TorusTwist.twist`: the group, with `twist_neg_apply` and `twist_zero`.
* `FloerTheory.TorusTwist.twistDiffeo`: its members as diffeomorphisms.
* `FloerTheory.TorusTwist.continuous_twistTangent`: their derivatives depend continuously on `a`.
* `FloerTheory.TorusTwist.twist_det_pos`: they preserve the orientation.
* `FloerTheory.TorusTwist.not_mdifferentiable_twist`: they are not holomorphic.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace FloerTheory.TorusTwist

/-- The parabolic Möbius map with fixed point `-1` and parameter `s`. -/
def moebius (s : ℝ) (v : ℂ) : ℂ :=
  (2 * v + (s : ℂ) * Complex.I * (v + 1)) / (2 - (s : ℂ) * Complex.I * (v + 1))

/-- The denominator of such a map vanishes nowhere on the circle. -/
theorem den_ne_zero (s : ℝ) (v : Circle) :
    (2 - (s : ℂ) * Complex.I * ((v : ℂ) + 1)) ≠ 0 := by
  intro h
  have hv : starRingEnd ℂ (v : ℂ) * (v : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have h' : 2 + (s : ℂ) * Complex.I * (starRingEnd ℂ (v : ℂ) + 1) = 0 := by
    have h₂ := congrArg (starRingEnd ℂ) h
    simpa [map_ofNat] using h₂
  have hv1 : (v : ℂ) + 1 = 0 := by
    linear_combination (1 / 2 : ℂ) * (v : ℂ) * h' + (1 / 2 : ℂ) * h -
      (1 / 2 : ℂ) * (s : ℂ) * Complex.I * hv
  rw [hv1, mul_zero, sub_zero] at h
  exact two_ne_zero h

/-- Such a map takes the circle to itself. -/
theorem norm_moebius (s : ℝ) (v : Circle) : ‖moebius s v‖ = 1 := by
  have hv : starRingEnd ℂ (v : ℂ) * (v : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hN : 2 * (v : ℂ) + (s : ℂ) * Complex.I * ((v : ℂ) + 1) =
      (v : ℂ) * starRingEnd ℂ (2 - (s : ℂ) * Complex.I * ((v : ℂ) + 1)) := by
    simp [map_ofNat]
    linear_combination (-(s : ℂ) * Complex.I) * hv
  rw [moebius, norm_div, hN, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 (den_ne_zero s v))]

/-- The map of the circle. -/
def circleMoebius (s : ℝ) (v : Circle) : Circle :=
  ⟨moebius s v, mem_sphere_zero_iff_norm.2 (norm_moebius s v)⟩

/-- The map of the circle is the Möbius map. -/
@[simp] theorem coe_circleMoebius (s : ℝ) (v : Circle) :
    (circleMoebius s v : ℂ) = moebius s v := rfl

/-- The parameter zero gives the identity. -/
theorem circleMoebius_zero (v : Circle) : circleMoebius 0 v = v :=
  Circle.ext (by simp [moebius])

/-- The parameters add. -/
theorem circleMoebius_add (s t : ℝ) (v : Circle) :
    circleMoebius s (circleMoebius t v) = circleMoebius (s + t) v := by
  refine Circle.ext ?_
  have ht := den_ne_zero t v
  have hst := den_ne_zero (s + t) v
  have hs := den_ne_zero s (circleMoebius t v)
  simp only [coe_circleMoebius, moebius] at hs ⊢
  rw [div_eq_div_iff hs hst]
  field_simp
  push_cast
  ring

/-- The angle `π` is fixed. -/
theorem circleMoebius_exp_pi (s : ℝ) : circleMoebius s (Circle.exp π) = Circle.exp π := by
  refine Circle.ext ?_
  rw [coe_circleMoebius, Circle.coe_exp, Complex.exp_pi_mul_I, moebius]
  norm_num

/-- The profile of the twists in the first angle: zero at `-1` and where the cosine is not
negative. -/
def profile (x : ℝ) : ℝ := expNegInvGlue (-x) * expNegInvGlue (x + 1)

/-- The twist with parameter `a`. -/
def twist (a : ℝ) (p : AngleTorus) : AngleTorus :=
  AngleTorus.mk p.1 (circleMoebius (a * profile (p.1 : ℂ).re) p.2)

/-- The twist with parameter zero is the identity. -/
theorem twist_zero : twist 0 = id := funext fun p => by
  show AngleTorus.mk p.1 (circleMoebius (0 * profile (p.1 : ℂ).re) p.2) = p
  rw [zero_mul, circleMoebius_zero]
  rfl

/-- Opposite parameters give inverse twists. -/
theorem twist_neg_apply (a : ℝ) (p : AngleTorus) : twist (-a) (twist a p) = p := by
  show AngleTorus.mk p.1 (circleMoebius (-a * profile (p.1 : ℂ).re)
    (circleMoebius (a * profile (p.1 : ℂ).re) p.2)) = p
  rw [circleMoebius_add, neg_mul, neg_add_cancel, circleMoebius_zero]
  rfl

/-- The twists fix the points whose first angle has non-negative cosine. -/
theorem twist_eq_self_of_nonneg (a : ℝ) {p : AngleTorus} (hp : 0 ≤ (p.1 : ℂ).re) :
    twist a p = p := by
  show AngleTorus.mk p.1 (circleMoebius (a * profile (p.1 : ℂ).re) p.2) = p
  rw [profile, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hp), zero_mul, mul_zero,
      circleMoebius_zero]
  rfl

/-- The twists fix the circle of second angle `π`. -/
theorem twist_eq_self_of_snd (a : ℝ) {p : AngleTorus} (hp : p.2 = Circle.exp π) :
    twist a p = p := by
  show AngleTorus.mk p.1 (circleMoebius (a * profile (p.1 : ℂ).re) p.2) = p
  rw [hp, circleMoebius_exp_pi, ← hp]
  rfl

/-- The twists fix the circle of first angle `π`. -/
theorem twist_eq_self_of_fst (a : ℝ) {p : AngleTorus} (hp : p.1 = Circle.exp π) :
    twist a p = p := by
  show AngleTorus.mk p.1 (circleMoebius (a * profile (p.1 : ℂ).re) p.2) = p
  have h : (p.1 : ℂ).re = -1 := by rw [hp, Circle.coe_exp, Complex.exp_pi_mul_I]; simp
  rw [h, profile, expNegInvGlue.zero_of_nonpos (x := (-1 : ℝ) + 1) (by norm_num), mul_zero,
    mul_zero, circleMoebius_zero]
  rfl

/-- The twists depend smoothly on parameter and point together. -/
theorem contMDiff_twist :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × AngleTorus => twist q.1 q.2) := by
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × AngleTorus => (q.2.1 : ℂ)) := contMDiff_coord_fst.comp contMDiff_snd
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × AngleTorus => (q.2.2 : ℂ)) := contMDiff_coord_snd.comp contMDiff_snd
  refine contMDiff_of_coord hu fun q₀ => ?_
  set F : ℝ × ℂ × ℂ → ℂ := fun w => moebius (w.1 * profile w.2.1.re) w.2.2 with hF
  have hd : ContDiffAt ℝ ∞ F (q₀.1, (q₀.2.1 : ℂ), (q₀.2.2 : ℂ)) := by
    have hre : ContDiff ℝ ∞ fun w : ℝ × ℂ × ℂ => w.2.1.re :=
      Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hs : ContDiff ℝ ∞ fun w : ℝ × ℂ × ℂ =>
        ((w.1 * profile w.2.1.re : ℝ) : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
        ((expNegInvGlue.contDiff.comp hre.neg).mul
          (expNegInvGlue.contDiff.comp (hre.add contDiff_const))))).mul contDiff_const
    have hv' : ContDiff ℝ ∞ fun w : ℝ × ℂ × ℂ => w.2.2 := contDiff_snd.comp contDiff_snd
    simp only [hF, moebius, div_eq_mul_inv]
    exact ((contDiff_const.mul hv').add (hs.mul (hv'.add contDiff_const))).contDiffAt.mul
      ((contDiff_const.sub (hs.mul (hv'.add contDiff_const))).contDiffAt.inv
        (den_ne_zero _ q₀.2.2))
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ × ℂ) ∞
      (fun q : ℝ × AngleTorus => (q.1, (q.2.1 : ℂ), (q.2.2 : ℂ))) q₀ :=
    contMDiffAt_fst.prodMk_space ((hu q₀).prodMk_space (hv q₀))
  exact (hd.contMDiffAt.comp q₀ h3).congr_of_eventuallyEq
    (Eventually.of_forall fun q => rfl)

/-- Each twist is smooth. -/
theorem contMDiff_twist_apply (a : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (twist a) :=
  contMDiff_twist.comp (contMDiff_const.prodMk contMDiff_id)

/-- The twist with parameter `a`, as a diffeomorphism. -/
def twistDiffeo (a : ℝ) : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := twist a
  invFun := twist (-a)
  left_inv := twist_neg_apply a
  right_inv p := by simpa only [neg_neg] using twist_neg_apply (-a) p
  contMDiff_toFun := contMDiff_twist_apply a
  contMDiff_invFun := contMDiff_twist_apply (-a)

/-- The derivative of the twist at a point. -/
abbrev twistDeriv (a : ℝ) (p : AngleTorus) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (twist a) p

/-- The derivative of a twist is injective. -/
theorem injective_twistDeriv (a : ℝ) (p : AngleTorus) : Function.Injective (twistDeriv a p) :=
  ModuliTransport.mfderiv_injective (twistDiffeo a) p

/-- The derivatives of the twists are continuous in parameter and vector together. -/
theorem continuous_twistTangent :
    Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, ℂ) AngleTorus =>
      tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (twist q.1) q.2 := by
  have h0 : Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, ℂ) AngleTorus =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) AngleTorus).symm
        ((⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), q.2) :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
  refine ((contMDiff_twist.continuous_tangentMap (by simp)).comp h0).congr fun q => ?_
  obtain ⟨a, p, w⟩ := q
  have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (twist a) p w =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (fun q : ℝ × AngleTorus => twist q.1 q.2) (a, p)
        (0, w) := by
    have h1 := mfderiv_comp p ((contMDiff_twist.mdifferentiable (by simp)) (a, p))
      (mdifferentiableAt_const.prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℂ))) :
        MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun p : AngleTorus => (a, p)) p)
    have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Prod.mk a) p w = ((0 : ℝ), w) :=
      congrArg (fun L : ℂ →L[ℝ] ℝ × ℂ => L w) (mfderiv_prod_right (I := 𝓘(ℝ, ℝ)) (x₀ := a)
        (I' := 𝓘(ℝ, ℂ)) (y₀ := p))
    exact (DFunLike.congr_fun h1 w).trans (congrArg (fun z : ℝ × ℂ => mfderiv
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (fun q : ℝ × AngleTorus => twist q.1 q.2) (a, p) z) h2)
  exact Bundle.TotalSpace.ext rfl (heq_of_eq hc.symm)

/-- The area of the image of the standard frame under the derivative of a twist. -/
def twistDet (a : ℝ) (p : AngleTorus) : ℝ :=
  (starRingEnd ℂ (twistDeriv a p 1) * twistDeriv a p Complex.I).im

/-- The twists preserve the orientation. -/
theorem twist_det_pos (a : ℝ) (p : AngleTorus) : 0 < twistDet a p := by
  have hne : ∀ b, twistDet b p ≠ 0 := by
    intro b hb
    have h := im_conj_mul_map (twistDeriv b p)
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective
      (f := (twistDeriv b p : ℂ →ₗ[ℝ] ℂ))).1 (injective_twistDeriv b p) 1
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
      (f := (twistDeriv b p : ℂ →ₗ[ℝ] ℂ))).1 (injective_twistDeriv b p) Complex.I
    have h' := h w v
    rw [show twistDeriv b p w = 1 from hw, show twistDeriv b p v = Complex.I from hv,
      show (starRingEnd ℂ (twistDeriv b p 1) * twistDeriv b p Complex.I).im = 0 from hb] at h'
    simp at h'
  have hz : ∀ z : ℂ, Continuous fun b : ℝ => twistDeriv b p z := fun z =>
    continuous_vector.comp (continuous_twistTangent.comp
      (continuous_id.prodMk (continuous_const (y := (⟨p, z⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus)))))
  have hc : Continuous fun b : ℝ => twistDet b p :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp (hz 1)).mul (hz Complex.I))
  have h1 : twistDet 0 p = 1 := by
    have e : twistDeriv 0 p = ContinuousLinearMap.id ℝ ℂ := by
      rw [twistDeriv, twist_zero, mfderiv_id]
      rfl
    simp [twistDet, e]
  by_contra h
  obtain ⟨b, -, hb⟩ := intermediate_value_uIcc hc.continuousOn (a := a) (b := 0)
    (show (0 : ℝ) ∈ uIcc (twistDet a p) (twistDet 0 p) by
      rw [h1]
      exact mem_uIcc.2 (Or.inl ⟨not_lt.1 h, zero_le_one⟩))
  exact hne b hb

/-- Where the twists fix a neighbourhood, their derivative is the identity. -/
theorem twistDeriv_eq_id (a : ℝ) {p : AngleTorus} (hp : 0 < (p.1 : ℂ).re) :
    twistDeriv a p = ContinuousLinearMap.id ℝ ℂ := by
  have h : twist a =ᶠ[𝓝 p] id := by
    have ho : IsOpen {q : AngleTorus | 0 < (q.1 : ℂ).re} := isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp AngleTorus.continuous_fst))
    filter_upwards [ho.mem_nhds hp] with q hq
    exact twist_eq_self_of_nonneg a (le_of_lt hq)
  rw [twistDeriv, h.mfderiv_eq, mfderiv_id]
  rfl

/-- The derivative at `θ = 0` of the image of `exp (i θ)` under a Möbius map, divided by the image
of `1`. -/
theorem hasDerivAt_moebius_exp (s : ℝ) :
    HasDerivAt (fun θ : ℝ => moebius s (Complex.exp ((θ : ℂ) * Complex.I)) / moebius s 1)
      ((((1 + s ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) 0 := by
  have hv : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
  have h1 := ((hv.const_mul (2 : ℂ)).add ((hv.add_const 1).const_mul ((s : ℂ) * Complex.I))).div
    (((hv.add_const 1).const_mul ((s : ℂ) * Complex.I)).const_sub 2)
    (by simpa using den_ne_zero s 1)
  have hD : (2 - (s : ℂ) * Complex.I * (1 + 1)) ≠ 0 := by simpa using den_ne_zero s 1
  have hN : (2 * 1 + (s : ℂ) * Complex.I * (1 + 1)) ≠ 0 := fun h => by
    have := norm_moebius s 1
    rw [moebius, Circle.coe_one, h, zero_div, norm_zero] at this
    exact zero_ne_one this
  have hS : ((1 + s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine (h1.div_const (moebius s 1)).congr_deriv ?_
  simp only [Pi.add_apply, moebius]
  have h0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  rw [h0]
  have hD2 : (2 - (s : ℂ) * Complex.I * (1 + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  rw [Complex.ofReal_inv, div_div, div_eq_iff (mul_ne_zero hD2 (div_ne_zero hN hD))]
  field_simp
  push_cast
  linear_combination (4 : ℂ) * (s : ℂ) ^ 2 * Complex.I_sq

/-- At the point of angles `2 π / 3` and `0` the derivative of a twist takes `i` to a shorter
multiple of `i` and keeps the real part of `1`. -/
theorem twistDeriv_mk_exp (a : ℝ) :
    (twistDeriv a (AngleTorus.mk (Circle.exp (2 * π / 3)) 1) 1).re = 1 ∧
      twistDeriv a (AngleTorus.mk (Circle.exp (2 * π / 3)) 1) Complex.I =
        (((1 + (a * profile (-(1 / 2))) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I := by
  set u₀ := Circle.exp (2 * π / 3) with hu₀
  have hre : (u₀ : ℂ).re = -(1 / 2) := by
    rw [hu₀, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hvc : velocity (fun w => AngleTorus.mk u₀ w) 1 = Complex.I :=
    AngleTorus.deriv_chartAt_snd u₀ 1
  have hvd : velocity (fun w => AngleTorus.mk w 1) u₀ = 1 :=
    AngleTorus.deriv_chartAt_fst 1 u₀
  have h₂ := velocity_comp (contMDiff_twist_apply a) (fun w => AngleTorus.mk u₀ w) 1
    (by rw [hvc]; exact Complex.I_ne_zero)
  have h₁ := velocity_comp (contMDiff_twist_apply a) (fun w => AngleTorus.mk w 1) u₀
    (by rw [hvd]; exact one_ne_zero)
  rw [hvc] at h₂
  rw [hvd] at h₁
  constructor
  · change velocity (twist a ∘ fun w => AngleTorus.mk w 1) u₀ =
      twistDeriv a (AngleTorus.mk u₀ 1) 1 at h₁
    have hne : velocity (twist a ∘ fun w => AngleTorus.mk w 1) u₀ ≠ 0 := fun h =>
      one_ne_zero (injective_twistDeriv a _ ((h₁.symm.trans h).trans (map_zero _).symm))
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    have he : (fun θ : ℝ => (chartAt ℂ ((twist a ∘ fun w => AngleTorus.mk w 1) u₀)
        ((twist a ∘ fun w => AngleTorus.mk w 1) (u₀ * Circle.exp θ))).re) =ᶠ[𝓝 0]
        fun θ => θ := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos] with θ hθ
      change (AngleTorus.chart (twist a (AngleTorus.mk u₀ 1))
        (twist a (AngleTorus.mk (u₀ * Circle.exp θ) 1))).re = θ
      rw [AngleTorus.chart_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
      exact AngleTorus.angleChart_mul_exp _ hθ.1 hθ.2
    rw [← h₁]
    exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id 0)
  · refine h₂.symm.trans ?_
    set s := a * profile (-(1 / 2))
    have hlog := (hasDerivAt_moebius_exp s).clog_real (by
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [div_self
        (by rw [← norm_ne_zero_iff]; simpa using (norm_moebius s 1).trans_ne one_ne_zero)]
      exact Complex.one_mem_slitPlane)
    have hfun : (fun θ : ℝ => chartAt ℂ ((twist a ∘ fun w => AngleTorus.mk u₀ w) 1)
        ((twist a ∘ fun w => AngleTorus.mk u₀ w) (1 * Circle.exp θ))) = fun θ : ℝ =>
        (((Complex.log (moebius s (Complex.exp ((θ : ℂ) * Complex.I)) / moebius s 1)).im : ℝ) : ℂ) *
          Complex.I := funext fun θ => by
      show AngleTorus.chart (twist a (AngleTorus.mk u₀ 1))
        (twist a (AngleTorus.mk u₀ (1 * Circle.exp θ))) = _
      rw [AngleTorus.chart_apply, AngleTorus.angleChart_apply, AngleTorus.angleChart_apply,
        Complex.log_im]
      simp [twist, AngleTorus.mk, hre, s, Circle.coe_exp]
    rw [velocity, hfun]
    refine (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlog).ofReal_comp).mul_const
      Complex.I).congr_deriv ?_ |>.deriv
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [div_self (by rw [← norm_ne_zero_iff]; simpa using (norm_moebius s 1).trans_ne one_ne_zero)]
    rw [div_one]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]

/-- A twist with parameter other than zero is not holomorphic. -/
theorem not_mdifferentiable_twist {a : ℝ} (ha : a ≠ 0) :
    ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (twist a) := by
  intro h
  set p := AngleTorus.mk (Circle.exp (2 * π / 3)) 1 with hp
  obtain ⟨h1, hI⟩ := twistDeriv_mk_exp a
  set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (twist a) p with hD
  have hc := (h p).hasMFDerivAt
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p (twist a)) D
      (Set.range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) p p) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (twist a) p (D.restrictScalars ℝ) :=
    ⟨hc.1, h2.restrictScalars ℝ⟩
  have e : ∀ z, twistDeriv a p z = D z := fun z => DFunLike.congr_fun hr.mfderiv z
  have hlin : twistDeriv a p Complex.I = Complex.I * twistDeriv a p 1 := by
    rw [e, e, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hI] at hlin
  have him := congrArg Complex.im hlin
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_one, zero_add, one_mul, mul_zero, add_zero] at him
  replace him := him.trans h1
  have hprof : profile (-(1 / 2)) ≠ 0 :=
    mul_ne_zero (expNegInvGlue.pos_of_pos (by norm_num)).ne'
      (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  have hs : 0 < (a * profile (-(1 / 2))) ^ 2 := by positivity
  rw [inv_eq_one] at him
  linarith

end FloerTheory.TorusTwist
