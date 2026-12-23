/-
The normal operator of the plane of the hyperboloid form in a frame.
-/
import Canon.Lemmas.FloerApplications.Taubes.HyperboloidNormal
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The normal operator of the hyperboloid plane

In the frame `g (u) n`, with `n` the first normal vector, `u = |w|²` and
`g = (1 + u) / (2 + u) exp (1 / (2 (1 + u)))`, the linearised equation along `h` is
`h_x + i h_y + μ conj h` with `μ = w |w|² / (1 + |w|²)²`: the complex linear part of zero order is
absorbed by `g`.  The deformation by `β` multiplies `μ` by `1 - β`.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.IsPlaneCoordinate.normalPart_linearisedEquation`: the equation.
* `FarFloer.Taubes.HyperboloidPlane.normalOperator_eq`: its deformations.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- The coefficient of the antilinear part. -/
def coupling (w : ℂ) : ℂ := w * ((Complex.normSq w / (1 + Complex.normSq w) ^ 2 : ℝ) : ℂ)

/-- The scale of the frame as a function of `|w|²`. -/
def scaleProfile (u : ℝ) : ℝ := (1 + u) / (2 + u) * Real.exp (1 / (2 * (1 + u)))

/-- The scale of the frame. -/
def normalScale (w : ℂ) : ℝ := scaleProfile (Complex.normSq w)

/-- The normal vector with the given coefficient in the frame. -/
def planeVector (w ζ : ℂ) : ℝ × Space3 :=
  normalScale w • (ζ.re • normal₁ w + ζ.im • normal₂ w)

/-- The left side of the equation. -/
def planeEquation (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I + coupling w * conj (h w)

theorem normalScale_pos (w : ℂ) : 0 < normalScale w := by
  have := Complex.normSq_nonneg w
  exact mul_pos (div_pos (by linarith) (by linarith)) (Real.exp_pos _)

theorem planeVector_add (w ζ ξ : ℂ) : planeVector w (ζ + ξ) = planeVector w ζ + planeVector w ξ :=
    by
  simp only [planeVector, Complex.add_re, Complex.add_im]
  module

theorem planeVector_smul (w : ℂ) (r : ℝ) (ζ : ℂ) :
    planeVector w (r • ζ) = r • planeVector w ζ := by
  simp only [planeVector, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  module

/-- The structure multiplies the coefficient by `i`. -/
theorem complexStructure_planeVector (w ζ : ℂ) :
    (complexStructure form adaptedStructure) (discMap w) (planeVector w ζ) = planeVector w
        (Complex.I * ζ) := by
  have h2 : (complexStructure form adaptedStructure) (discMap w) (normal₂ w) = -normal₁ w := by
    rw [← complexStructure_normal₁, complexStructure_complexStructure]
  simp only [planeVector, map_smul, map_add, complexStructure_normal₁, h2, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  module

theorem normalCoord_planeVector (w ζ : ℂ) :
    normalCoord₁ w (planeVector w ζ) = normalScale w * normalSq w * ζ.re ∧
      (planeVector w ζ).2 2 = normalScale w * normalSq w * ζ.im := by
  obtain ⟨a, b, c, d⟩ := normalCoord_normal w
  constructor
  · simp only [planeVector, normalCoord₁, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [normalCoord₁] at a c
    linear_combination normalScale w * ζ.re * a + normalScale w * ζ.im * c
  · simp [planeVector, b, d]
    ring

theorem contDiff_normalScale : ContDiff ℝ ∞ normalScale := by
  have hu : ContDiff ℝ ∞ Complex.normSq := by
    simp only [funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have h0 := Complex.normSq_nonneg
  exact ((contDiff_const.add hu).div (contDiff_const.add hu) fun w => by linarith [h0 w]).mul
    (contDiff_const.div (contDiff_const.mul (contDiff_const.add hu)) fun w => by
      linarith [h0 w]).exp

theorem contDiff_planeVector {h : ℂ → ℂ} {n : WithTop ℕ∞} (hn : n ≤ ∞) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun w => planeVector w (h w) := by
  have hs : ContDiff ℝ ∞ size := contDiff_size
  have hp : ContDiff ℝ ∞ normal₁ := (hs.inv fun w => (size_pos w).ne').prodMk
    (contDiff_planeFun.snd.const_smul _)
  have hd : ContDiff ℝ ∞ fun w : ℂ => 2 * size w * (1 + size w) :=
    (contDiff_const.mul hs).mul (contDiff_const.add hs)
  have hd0 : ∀ w : ℂ, 2 * size w * (1 + size w) ≠ 0 := fun w => by
    have := size_pos w
    positivity
  have hq : ContDiff ℝ ∞ normal₂ := by
    refine contDiff_const.prodMk ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Complex.imCLM.contDiff.neg.div hd hd0
    · exact Complex.reCLM.contDiff.div hd hd0
    · exact ((hs.pow 2).add contDiff_const).div (contDiff_const.mul (hs.pow 2)) fun w => by
        have := size_pos w
        positivity
  exact (contDiff_normalScale.of_le hn).smul (((Complex.reCLM.contDiff.comp hh).smul
    (hp.of_le hn)).add ((Complex.imCLM.contDiff.comp hh).smul (hq.of_le hn)))

theorem hasDerivAt_scaleProfile {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt scaleProfile (scaleProfile u * (u / (2 * (1 + u) ^ 2 * (2 + u)))) u := by
  have h1 := (hasDerivAt_id' u).const_add 1
  have h2 := (hasDerivAt_id' u).const_add 2
  refine ((h1.fun_div h2 (by positivity)).fun_mul
    (((hasDerivAt_const u (1 : ℝ)).fun_div (h1.const_mul 2) (by positivity)).exp)).congr_deriv ?_
  simp only [scaleProfile]
  field_simp
  ring

/-- The derivative of a section along a line, in the two pairings. -/
theorem normalCoord_deriv_planeVector {h : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hh : HasFDerivAt h L w)
    (v : ℂ) :
    let m := w.re * v.re + w.im * v.im
    let e := fderiv ℝ (fun y => planeVector y (h y)) w v
    normalCoord₁ w e = normalScale w * (normalSq w * ((L v).re +
          (h w).re * (m * Complex.normSq w /
            ((1 + Complex.normSq w) ^ 2 * (2 + Complex.normSq w)))) +
        (h w).re * (m * (size w - 2) / (2 * size w ^ 4)) +
        (h w).im * ((w.re * v.im - w.im * v.re) / (2 * size w ^ 3))) ∧
      e.2 2 = normalScale w * (normalSq w * ((L v).im +
          (h w).im * (m * Complex.normSq w /
            ((1 + Complex.normSq w) ^ 2 * (2 + Complex.normSq w)))) -
        (h w).im * (m / size w ^ 4)) := by
  intro m e
  have hS := size_pos w
  have h2 := sq_size w
  set u := Complex.normSq w with hu
  have huS : size w ^ 2 = 1 + u := by rw [h2, hu, Complex.normSq_apply]; ring
  have hl : HasDerivAt (fun r : ℝ => w + (r : ℂ) * v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add w
  have hre : HasDerivAt (fun r : ℝ => (w + (r : ℂ) * v).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have him : HasDerivAt (fun r : ℝ => (w + (r : ℂ) * v).im) v.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have hn : HasDerivAt (fun r : ℝ => Complex.normSq (w + (r : ℂ) * v)) (2 * m) 0 := by
    refine ((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => Complex.normSq_apply _) |>.congr_deriv ?_
    simp [m]
    ring
  have hsz : HasDerivAt (fun r : ℝ => size (w + (r : ℂ) * v)) (m / size w) 0 := by
    refine ((hn.const_add 1).sqrt
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne').congr_deriv ?_
    simp [size]
    field_simp
  have hg : HasDerivAt (fun r : ℝ => normalScale (w + (r : ℂ) * v))
      (normalScale w * (m * u / ((1 + u) ^ 2 * (2 + u)))) 0 := by
    refine ((hasDerivAt_scaleProfile (Complex.normSq_nonneg w)).comp_of_eq (0 : ℝ) hn
      (by simp)).congr_deriv ?_
    rw [normalScale]
    field_simp
    simp only [u]
    ring
  have hH : HasDerivAt (fun r : ℝ => h (w + (r : ℂ) * v)) (L v) 0 :=
    hh.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hH₀ : HasDerivAt (fun r : ℝ => (h (w + (r : ℂ) * v)).re) (L v).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hH
  have hH₁ : HasDerivAt (fun r : ℝ => (h (w + (r : ℂ) * v)).im) (L v).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hH
  have hd : HasDerivAt (fun r : ℝ => 2 * size (w + (r : ℂ) * v) * (1 + size (w + (r : ℂ) * v)))
      (2 * (m / size w) * (1 + 2 * size w)) 0 := by
    refine ((hsz.const_mul 2).fun_mul (hsz.const_add 1)).congr_deriv ?_
    simp
    ring
  have hi := hsz.fun_inv (by simpa using hS.ne')
  have hk := (hsz.const_add 1).fun_inv (by simp; linarith)
  have hN : HasDerivAt (fun r : ℝ => normalSq (w + (r : ℂ) * v)) (-(m / size w ^ 4)) 0 := by
    refine (((hsz.fun_pow 2).add_const 1).fun_div ((hsz.fun_pow 2).const_mul 2)
      (by simp; positivity)).congr_deriv ?_
    simp
    field_simp
    ring
  have hd0 : 2 * size (w + ((0 : ℝ) : ℂ) * v) * (1 + size (w + ((0 : ℝ) : ℂ) * v)) ≠ 0 := by
    simp
    constructor <;> linarith
  have hp0 := (hk.fun_mul hre).const_mul (-(1 / 2 : ℝ))
  have hp1 := (hk.fun_mul him).const_mul (-(1 / 2 : ℝ))
  -- the four components
  have ha := hg.fun_mul (hH₀.fun_mul hi)
  have hv0 := hg.fun_mul ((hH₀.fun_mul hp0).fun_add (hH₁.fun_mul (him.fun_neg.fun_div hd hd0)))
  have hv1 := hg.fun_mul ((hH₀.fun_mul hp1).fun_add (hH₁.fun_mul (hre.fun_div hd hd0)))
  have hv2 := hg.fun_mul (hH₁.fun_mul hN)
  have hσ : HasFDerivAt (fun y => planeVector y (h y)) (fderiv ℝ (fun y => planeVector y (h y)) w)
      w := by
    refine DifferentiableAt.hasFDerivAt ?_
    have hid : ContDiff ℝ ∞ fun y : ℂ => y := contDiff_id
    have h1 := (contDiff_planeVector le_rfl (contDiff_const (c := (1 : ℂ)))).differentiable
      (by simp) w
    have hI := (contDiff_planeVector le_rfl (contDiff_const (c := Complex.I))).differentiable
      (by simp) w
    have he : (fun y => planeVector y (h y)) = fun y =>
        (h y).re • planeVector y 1 + (h y).im • planeVector y Complex.I := by
      funext y
      rw [← planeVector_smul, ← planeVector_smul, ← planeVector_add]
      congr 1
      simp [Complex.real_smul]
    rw [he]
    exact (((Complex.reCLM.differentiableAt).comp w hh.differentiableAt).smul h1).add
      (((Complex.imCLM.differentiableAt).comp w hh.differentiableAt).smul hI)
  have hline := hσ.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hc : ∀ (i : Fin 3), HasDerivAt
      (fun r : ℝ => (planeVector (w + (r : ℂ) * v) (h (w + (r : ℂ) * v))).2 i) (e.2 i) 0 :=
    fun i => ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hca : HasDerivAt
      (fun r : ℝ => (planeVector (w + (r : ℂ) * v) (h (w + (r : ℂ) * v))).1) e.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have e0 := hca.unique (ha.congr_of_eventuallyEq (Eventually.of_forall fun r => by
    simp [planeVector, normal₁, normal₂]))
  have e1 := (hc 0).unique (hv0.congr_of_eventuallyEq (Eventually.of_forall fun r => by
    simp [planeVector, normal₁, normal₂, discMap]; ring))
  have e2 := (hc 1).unique (hv1.congr_of_eventuallyEq (Eventually.of_forall fun r => by
    simp [planeVector, normal₁, normal₂, discMap]; ring))
  have e3 := (hc 2).unique (hv2.congr_of_eventuallyEq (Eventually.of_forall fun r => by
    simp [planeVector, normal₁, normal₂, normalSq, discMap]))
  constructor
  · rw [normalCoord₁, e0, e1, e2]
    simp [m, normalSq]
    field_simp
    grobner
  · rw [e3]
    simp [m, normalSq]
    field_simp
    ring

/-! ### Curves that follow the plane -/

/-- Near `z` the curve `v` is the plane, moved in height by `a`, in the coordinate `K`, whose
differential at `z` is the multiplication by `c`. -/
structure IsPlaneCoordinate (v : Parametrisation Space3) (K : v.Domain → ℂ) (z : v.Domain)
    (c : ℂ) : Prop where
  ne_zero : c ≠ 0
  hasMFDerivAt : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) K z (c • ContinuousLinearMap.id ℝ ℂ)
  map_eq : ∃ a : ℝ, ∀ᶠ y in 𝓝 z, v.map y = ((planeFun (K y)).1 + a, discMap (K y))

namespace IsPlaneCoordinate

variable {v : Parametrisation Space3} {K : v.Domain → ℂ} {z : v.Domain} {c : ℂ}
  (H : IsPlaneCoordinate v K z c)

include H

theorem map_two : (v.map z).2 = discMap (K z) := by
  obtain ⟨a, ha⟩ := H.map_eq
  rw [ha.self_of_nhds]

theorem curveDeriv_eq (x : ℂ) : curveDeriv v z x = fderiv ℝ planeFun (K z) (c * x) := by
  obtain ⟨a, ha⟩ := H.map_eq
  have hP := (contDiff_planeFun.differentiable (by simp) (K z)).hasFDerivAt
  refine Prod.ext ?_ ?_
  · exact congrArg (fun L : ℂ →L[ℝ] ℝ => L x)
      (((hP.fst.add_const a).hasMFDerivAt.comp z H.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := fun y => (v.map y).1) (ha.mono fun y hy => by simp [hy])).mfderiv
  · exact congrArg (fun L : ℂ →L[ℝ] Space3 => L x)
      ((hP.snd.hasMFDerivAt.comp z H.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := fun y => (v.map y).2) (ha.mono fun y hy => by simp [hy, planeFun])).mfderiv

theorem normalPart_apply (e : ℝ × Space3) :
    normalPart form adaptedStructure v z e =
      (normalCoord₁ (K z) e / normalSq (K z)) • normal₁ (K z) +
        (e.2 2 / normalSq (K z)) • normal₂ (K z) :=
  normalPart_eq H.ne_zero H.map_two H.curveDeriv_eq e

theorem normalPart_planeVector (ζ : ℂ) :
    normalPart form adaptedStructure v z (planeVector (K z) ζ) = planeVector (K z) ζ := by
  obtain ⟨a, b⟩ := normalCoord_planeVector (K z) ζ
  have hN := (normalSq_pos (K z)).ne'
  rw [H.normalPart_apply, a, b, planeVector]
  field_simp
  module

theorem alongDeriv_eq {η : v.Domain → ℝ × Space3} {σ : ℂ → ℝ × Space3}
    (hσ : DifferentiableAt ℝ σ (K z)) (hη : ∀ᶠ y in 𝓝 z, η y = σ (K y)) (x : ℂ) :
    alongDeriv v η z x = fderiv ℝ σ (K z) (c * x) := by
  have hP := hσ.hasFDerivAt
  refine Prod.ext ?_ ?_
  · exact congrArg (fun L : ℂ →L[ℝ] ℝ => L x)
      ((hP.fst.hasMFDerivAt.comp z H.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := fun y => (η y).1) (hη.mono fun y hy => by simp [hy])).mfderiv
  · exact congrArg (fun L : ℂ →L[ℝ] Space3 => L x)
      ((hP.snd.hasMFDerivAt.comp z H.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := fun y => tangentCoordChange (𝓡 3) (v.map y).2 (v.map z).2 (v.map y).2 (η y).2)
        (hη.mono fun y hy => by simp [hy, tangentCoordChange])).mfderiv

/-- **The linearised equation in the frame**: its normal part is the equation of the plane. -/
theorem normalPart_linearisedEquation {η : v.Domain → ℝ × Space3} {h : ℂ → ℂ}
    (hh : DifferentiableAt ℝ h (K z)) (hη : ∀ᶠ y in 𝓝 z, η y = planeVector (K y) (h (K y)))
    (x : ℂ) :
    normalPart form adaptedStructure v z (linearisedEquation form adaptedStructure v η z x) =
      planeVector (K z) (conj (c * x) * planeEquation h (K z)) := by
  set w := K z
  set L := fderiv ℝ h w
  have hσ : DifferentiableAt ℝ (fun y => planeVector y (h y)) w := by
    have h1 := (contDiff_planeVector le_rfl (contDiff_const (c := (1 : ℂ)))).differentiable
      (by simp) w
    have hI := (contDiff_planeVector le_rfl (contDiff_const (c := Complex.I))).differentiable
      (by simp) w
    have he : (fun y => planeVector y (h y)) = fun y =>
        (h y).re • planeVector y 1 + (h y).im • planeVector y Complex.I := by
      funext y
      rw [← planeVector_smul, ← planeVector_smul, ← planeVector_add]
      congr 1
      simp [Complex.real_smul]
    rw [he]
    exact (((Complex.reCLM.differentiableAt).comp w hh).smul h1).add
      (((Complex.imCLM.differentiableAt).comp w hh).smul hI)
  set F : Space3 → (ℝ × Space3 →L[ℝ] ℝ × Space3) := fun p =>
      (complexStructure form adaptedStructure) p
  have hI : mulI x = Complex.I * x := by simp [mulI]
  have hx : c * (Complex.I * x) = Complex.I * (c * x) := by ring
  have key : linearisedEquation form adaptedStructure v η z x =
      fderiv ℝ (fun y => planeVector y (h y)) w (c * x) +
        (complexStructure form adaptedStructure) (discMap w)
            (fderiv ℝ (fun y => planeVector y (h y)) w (Complex.I * (c * x))) +
        fderiv ℝ F (discMap w) (planeVector w (h w)).2
          (fderiv ℝ planeFun w (Complex.I * (c * x))) := by
    simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, hI, H.map_two,
      H.alongDeriv_eq hσ hη, H.curveDeriv_eq, hx, hη.self_of_nhds, structureInChart_eq]
    simp [F, w, chartAt_self_eq]
  rw [key, H.normalPart_apply]
  set v' := c * x
  obtain ⟨p0, q0⟩ := normalCoord_deriv_planeVector hh.hasFDerivAt v'
  obtain ⟨p1, q1⟩ := normalCoord_deriv_planeVector hh.hasFDerivAt (Complex.I * v')
  obtain ⟨jp, jq⟩ := normalCoord_complexStructure w
    (fderiv ℝ (fun y => planeVector y (h y)) w (Complex.I * v'))
  set V := (planeVector w (h w)).2
  obtain ⟨-, dp⟩ := fderiv_structure w v' V
  obtain ⟨dq, -⟩ := fderiv_structure w (Complex.I * v') V
  rw [(hasDerivAt_verticalPart w v' V).deriv] at dp
  rw [(hasDerivAt_verticalPart w (Complex.I * v') V).deriv] at dq
  have hlin : ∀ a b d : ℝ × Space3,
      normalCoord₁ w (a + b + d) = normalCoord₁ w a + normalCoord₁ w b + normalCoord₁ w d :=
    fun a b d => by simp [normalCoord₁]; ring
  have hL : L (Complex.I * v') = L Complex.I * (v'.re : ℂ) - L 1 * (v'.im : ℂ) ∧
      L v' = L 1 * (v'.re : ℂ) + L Complex.I * (v'.im : ℂ) := by
    have e1 : Complex.I * v' = v'.re • Complex.I + (-v'.im) • (1 : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : v' = v'.re • (1 : ℂ) + v'.im • Complex.I := by
      apply Complex.ext <;> simp
    constructor
    · rw [e1, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    · conv_lhs => rw [e2, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      ring
  have hN := normalSq_pos w
  have hS := size_pos w
  have hu : Complex.normSq w = size w ^ 2 - 1 := by
    rw [sq_size, Complex.normSq_apply]; ring
  have hsq := sq_size w
  have hu0 := Complex.normSq_nonneg w
  obtain ⟨r1, r2⟩ := normalCoord_planeVector w (conj v' * planeEquation h w)
  have hg := normalScale_pos w
  have hkey : normalCoord₁ w (fderiv ℝ (fun y => planeVector y (h y)) w v' +
        (complexStructure form adaptedStructure) (discMap w)
            (fderiv ℝ (fun y => planeVector y (h y)) w (Complex.I * v')) +
        fderiv ℝ F (discMap w) V (fderiv ℝ planeFun w (Complex.I * v'))) =
      normalScale w * normalSq w * (conj v' * planeEquation h w).re ∧
    (fderiv ℝ (fun y => planeVector y (h y)) w v' +
        (complexStructure form adaptedStructure) (discMap w)
            (fderiv ℝ (fun y => planeVector y (h y)) w (Complex.I * v')) +
        fderiv ℝ F (discMap w) V (fderiv ℝ planeFun w (Complex.I * v'))).2 2 =
      normalScale w * normalSq w * (conj v' * planeEquation h w).im := by
    have hV : V 0 = normalScale w * (-(h w).re * w.re / (2 * (1 + size w)) -
          (h w).im * w.im / (2 * size w * (1 + size w))) ∧
        V 1 = normalScale w * (-(h w).re * w.im / (2 * (1 + size w)) +
          (h w).im * w.re / (2 * size w * (1 + size w))) ∧
        V 2 = normalScale w * (h w).im * normalSq w ∧
        levelDeriv (discMap w) V = normalScale w * (h w).re *
          (Complex.normSq w / (2 * size w ^ 2)) := by
      rw [levelDeriv_discMap]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [V, planeVector, normal₁, normal₂, normalSq, discMap,
          Complex.normSq_apply] <;> field_simp <;> ring
    obtain ⟨v0, v1, v2, vl⟩ := hV
    have e1 : (1 : ℝ) + (size w ^ 2 - 1) = size w ^ 2 := by ring
    have e2 : (2 : ℝ) + (size w ^ 2 - 1) = size w ^ 2 + 1 := by ring
    have hcp : coupling w = ⟨w.re * ((size w ^ 2 - 1) / (size w ^ 2) ^ 2),
        w.im * ((size w ^ 2 - 1) / (size w ^ 2) ^ 2)⟩ := by
      rw [coupling, hu, e1]
      apply Complex.ext <;> simp [-Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_sub]
    constructor
    · rw [hlin, jp, p0, q1, dp, hL.1, hL.2, vl, v0, v1, v2]
      simp only [planeEquation, hcp]
      simp [fderiv_planeFun, normalSq, L, hu, e1, e2]
      field_simp
      grobner
    · rw [Prod.snd_add, Prod.snd_add, PiLp.add_apply, PiLp.add_apply, jq, q0, p1, dq, hL.1, hL.2,
        vl, v0, v1, v2]
      simp only [planeEquation, hcp]
      simp [fderiv_planeFun, normalSq, L, hu, e1, e2]
      field_simp
      grobner
  rw [hkey.1, hkey.2, planeVector, mul_right_comm, mul_div_cancel_right₀ _ hN.ne',
    mul_right_comm, mul_div_cancel_right₀ _ hN.ne']
  module

end IsPlaneCoordinate

/-- **The normal operator in the frame.** -/
theorem normalOperator_eq {ι : Type*} {u : ι → Parametrisation Space3}
    (β : (k : ι) → (u k).Domain → ℝ) {η : SectionAlong u} {k : ι} {z : (u k).Domain}
    (hz : z ∉ (u k).punctures) {K : (u k).Domain → ℂ} {c : ℂ}
    (H : IsPlaneCoordinate (u k) K z c) {h : ℂ → ℂ} (hh : DifferentiableAt ℝ h (K z))
    (hη : ∀ᶠ y in 𝓝 z, η k y = planeVector (K y) (h (K y))) (x : ℂ) :
    normalOperator form adaptedStructure u β η k z x =
      planeVector (K z) (conj (c * x) * (planeEquation h (K z) -
        (β k z : ℂ) * (coupling (K z) * conj (h (K z))))) := by
  classical
  have hD : ∀ {θ : SectionAlong u} {f : ℂ → ℂ}, DifferentiableAt ℝ f (K z) →
      (∀ᶠ y in 𝓝 z, θ k y = planeVector (K y) (f (K y))) →
      normalEquation form adaptedStructure u θ k z x =
        planeVector (K z) (conj (c * x) * planeEquation f (K z)) := fun {θ f} hf hθ => by
    simp only [normalEquation, if_neg hz, ContinuousLinearMap.comp_apply]
    exact H.normalPart_linearisedEquation hf hθ x
  have hmap : ∀ᶠ y in 𝓝 z, ((u k).map y).2 = discMap (K y) := by
    obtain ⟨a, ha⟩ := H.map_eq
    exact ha.mono fun y hy => by rw [hy]
  have hrot : ∀ᶠ y in 𝓝 z, rotateSection form adaptedStructure u η k y =
      planeVector (K y) (Complex.I * h (K y)) := by
    filter_upwards [hη, hmap] with y hy hy'
    show (complexStructure form adaptedStructure) ((u k).map y).2 (η k y) = _
    rw [hy, hy', complexStructure_planeVector]
  show normalEquation form adaptedStructure u η k z x -
      (β k z / 2) • (normalEquation form adaptedStructure u η k z x +
        (complexStructure form adaptedStructure) ((u k).map z).2
          (normalEquation form adaptedStructure u (rotateSection form adaptedStructure u η)
            k z x)) = _
  rw [hD hh hη, hD (hh.const_mul Complex.I) hrot, H.map_two, complexStructure_planeVector,
    ← planeVector_add, ← planeVector_smul, sub_eq_iff_eq_add, ← planeVector_add]
  congr 1
  simp only [planeEquation, fderiv_const_mul hh, smul_apply, smul_eq_mul,
    map_mul, Complex.conj_I, Complex.real_smul]
  push_cast
  linear_combination (conj c * conj x * (β k z : ℂ) / 2) *
    (-(fderiv ℝ h (K z) 1 + Complex.I * fderiv ℝ h (K z) Complex.I) +
      coupling (K z) * conj (h (K z))) * Complex.I_mul_I

end FarFloer.Taubes.HyperboloidPlane

end
