/-
A quarter turn of the space around a band.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Profile
import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A quarter turn along a band

The planes through an axis are turned by an angle that grows from `0` to a right angle along it.

## Main definitions and results

* `FurtherTheory.ClasperFission.quarterTurn`: the turn, with a change of the parameter of the axis.
* `FurtherTheory.ClasperFission.smoothPosAt_quarterTurn`, `injective_quarterTurn`.
-/

open Set Clasper
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.ClasperFission

/-- A map that changes the second coordinate only, with positive partial derivative along its own
direction, is smooth with positive Jacobian. -/
theorem smoothPosAt_updRe_of_hasDerivAt {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} {d : ℝ} (hd : 0 < d)
    (hG : ContDiffAt ℝ ∞ G p)
    (h : HasDerivAt (fun t : ℝ => G (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I)) d p.2.re) :
    SmoothPosAt (updRe G) p := by
  have hdiff : DifferentiableAt ℝ G p := hG.differentiableAt (by simp)
  refine ⟨contDiffAt_updRe hG, ?_⟩
  rw [det_fderiv_updRe hdiff]
  have hγ : HasDerivAt (fun t : ℝ => ((p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I) : ℝ × ℂ))
      (0, 1) p.2.re := by
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.re p.1)
      (((hasDerivAt_id p.2.re).ofReal_comp).add_const ((p.2.im : ℂ) * Complex.I))).congr_deriv ?_
    simp
  have hF' : HasFDerivAt G (fderiv ℝ G p)
      ((fun t : ℝ => ((p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I) : ℝ × ℂ)) p.2.re) := by
    simpa using hdiff.hasFDerivAt
  rw [(hF'.comp_hasDerivAt p.2.re hγ).unique h]
  exact hd

/-- The same for the third coordinate. -/
theorem smoothPosAt_updIm_of_hasDerivAt {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} {d : ℝ} (hd : 0 < d)
    (hG : ContDiffAt ℝ ∞ G p)
    (h : HasDerivAt (fun t : ℝ => G (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I)) d p.2.im) :
    SmoothPosAt (updIm G) p := by
  have hdiff : DifferentiableAt ℝ G p := hG.differentiableAt (by simp)
  refine ⟨contDiffAt_updIm hG, ?_⟩
  rw [det_fderiv_updIm hdiff]
  have hγ : HasDerivAt (fun t : ℝ => ((p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I) : ℝ × ℂ))
      (0, Complex.I) p.2.im := by
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.im p.1)
      ((((hasDerivAt_id p.2.im).ofReal_comp).mul_const Complex.I).const_add
        (p.2.re : ℂ))).congr_deriv ?_
    simp
  have hF' : HasFDerivAt G (fderiv ℝ G p)
      ((fun t : ℝ => ((p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I) : ℝ × ℂ)) p.2.im) := by
    simpa using hdiff.hasFDerivAt
  rw [(hF'.comp_hasDerivAt p.2.im hγ).unique h]
  exact hd

/-- The angle of the turn at the abscissa `x`: zero up to `0`, a right angle from `1` on. -/
def quarterAngle (x : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition x

theorem contDiff_quarterAngle : ContDiff ℝ ∞ quarterAngle :=
  contDiff_const.mul Real.smoothTransition.contDiff

theorem quarterAngle_of_nonpos {x : ℝ} (h : x ≤ 0) : quarterAngle x = 0 := by
  rw [quarterAngle, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- The turn is symmetric about the middle. -/
theorem quarterAngle_one_sub (x : ℝ) : quarterAngle (1 - x) = Real.pi / 2 - quarterAngle x := by
  have h := Real.smoothTransition.pos_denom x
  have h' : expNegInvGlue (1 - x) + expNegInvGlue (1 - (1 - x)) =
      expNegInvGlue x + expNegInvGlue (1 - x) := by rw [sub_sub_cancel, add_comm]
  rw [quarterAngle, quarterAngle, Real.smoothTransition, Real.smoothTransition, h']
  field_simp
  ring

/-- The half plane through the axis at the abscissa `-x` is turned by `quarterAngle x`, while the
axis is moved by `P`. -/
def quarterTurn (P : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 * Real.cos (quarterAngle (-p.2.re)) - p.2.im * Real.sin (quarterAngle (-p.2.re)),
    (P p.2.re : ℂ) + ((-(p.2.im * Real.cos (quarterAngle (-p.2.re)) +
      p.1 * Real.sin (quarterAngle (-p.2.re))) : ℝ) : ℂ) * Complex.I)

@[simp] theorem quarterTurn_snd_re (P : ℝ → ℝ) (p : ℝ × ℂ) : (quarterTurn P p).2.re = P p.2.re :=
  re_ofReal_add_ofReal_mul_I _ _

@[simp] theorem quarterTurn_snd_im (P : ℝ → ℝ) (p : ℝ × ℂ) :
    (quarterTurn P p).2.im = -(p.2.im * Real.cos (quarterAngle (-p.2.re)) +
      p.1 * Real.sin (quarterAngle (-p.2.re))) :=
  im_ofReal_add_ofReal_mul_I _ _

theorem contDiff_quarterTurn {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (quarterTurn P) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := contDiff_complex_re.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := contDiff_complex_im.comp contDiff_snd
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℂ => quarterAngle (-p.2.re) :=
    contDiff_quarterAngle.comp hre.neg
  have hc := Real.contDiff_cos.comp hA
  have hs := Real.contDiff_sin.comp hA
  exact ((contDiff_fst.mul hc).sub (him.mul hs)).prodMk
    ((contDiff_complex_ofReal.comp (hP.comp hre)).add
      ((contDiff_complex_ofReal.comp ((him.mul hc).add (contDiff_fst.mul hs)).neg).mul
        contDiff_const))

/-- The turn is smooth with positive Jacobian when the axis is reversed. -/
theorem smoothPosAt_quarterTurn {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) {p : ℝ × ℂ}
    (hd : deriv P p.2.re < 0) : SmoothPosAt (quarterTurn P) p := by
  refine ⟨(contDiff_quarterTurn hP).contDiffAt, ?_⟩
  set A := quarterAngle (-p.2.re) with hA
  have h₀ : HasDerivAt (fun t : ℝ => quarterTurn P (t, p.2))
      (Real.cos A, ((-Real.sin A : ℝ) : ℂ) * Complex.I) p.1 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id p.1).mul_const (Real.cos A)).sub_const (p.2.im * Real.sin A)
    · have h := ((((hasDerivAt_id p.1).mul_const (Real.sin A)).const_add
        (p.2.im * Real.cos A)).neg.ofReal_comp.mul_const Complex.I).const_add (P p.2.re : ℂ)
      simpa using h
  have h₂ : HasDerivAt (fun t : ℝ => quarterTurn P (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I))
      (-Real.sin A, ((-Real.cos A : ℝ) : ℂ) * Complex.I) p.2.im := by
    have e : (fun t : ℝ => quarterTurn P (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I)) = fun t =>
        (p.1 * Real.cos A - t * Real.sin A,
          (P p.2.re : ℂ) + ((-(t * Real.cos A + p.1 * Real.sin A) : ℝ) : ℂ) * Complex.I) := by
      funext t
      simp only [quarterTurn, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, hA]
    rw [e]
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id p.2.im).mul_const (Real.sin A)).const_sub (p.1 * Real.cos A)
    · have h := ((((hasDerivAt_id p.2.im).mul_const (Real.cos A)).add_const
        (p.1 * Real.sin A)).neg.ofReal_comp.mul_const Complex.I).const_add (P p.2.re : ℂ)
      simpa using h
  have hdiff := (contDiff_quarterTurn hP).differentiable (by simp) p
  obtain ⟨c₁, h₁, hc₁⟩ : ∃ c₁ : ℝ × ℂ, HasDerivAt
      (fun t : ℝ => quarterTurn P (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I)) c₁ p.2.re ∧
        c₁.2.re = deriv P p.2.re := by
    have hγ : DifferentiableAt ℝ (fun t : ℝ => ((p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I) :
        ℝ × ℂ)) p.2.re :=
      (differentiableAt_const _).prodMk
        ((Complex.ofRealCLM.differentiableAt (x := p.2.re)).add_const _)
    have h := (DifferentiableAt.comp p.2.re (g := quarterTurn P)
      ((contDiff_quarterTurn hP).differentiable (by simp) _) hγ).hasDerivAt
    refine ⟨_, h, ?_⟩
    have h2 : HasDerivAt (fun t : ℝ =>
        (quarterTurn P (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I)).2.re) _ p.2.re :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt p.2.re h
    have e : (fun t : ℝ => (quarterTurn P (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I)).2.re) = P := by
      funext t
      simp
    rw [e] at h2
    exact h2.deriv.symm
  have e : (fderiv ℝ (quarterTurn P) p).det = -deriv P p.2.re := by
    rw [det_fderiv_of_hasDerivAt hdiff h₀ h₁ h₂, hc₁]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_neg]
    linear_combination -deriv P p.2.re * Real.sin_sq_add_cos_sq A
  rw [e]
  linarith

theorem injective_quarterTurn {P : ℝ → ℝ} (hP : Function.Injective P) :
    Function.Injective (quarterTurn P) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
  have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
  simp only [quarterTurn_snd_re, quarterTurn_snd_im] at h2 h3
  have hr := hP h2
  simp only [quarterTurn] at h1
  rw [hr] at h1 h3
  have := Real.sin_sq_add_cos_sq (quarterAngle (-q.2.re))
  set s := Real.sin (quarterAngle (-q.2.re))
  set c := Real.cos (quarterAngle (-q.2.re))
  refine prod_complex_ext ?_ hr ?_
  · linear_combination c * h1 - s * h3 - (p.1 - q.1) * this
  · linear_combination -s * h1 - c * h3 - (p.2.im - q.2.im) * this

end FurtherTheory.ClasperFission

end
