/-
Explicit tori in the cotangent bundle of three-space.
-/
import Canon.Knot.Standard
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.TorusMaps
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Explicit tori in `T*ℝ³`

* `KnotContact.TorusExamples.roundTorus`: the unit conormals of the unit circle.
* `KnotContact.TorusExamples.planeTorus`: the unit covectors of the plane of the circle.
-/

open Manifold Set Real
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.TorusExamples

/-- The pull-back of the form `p dq` under a map of the torus, in real parameters. -/
theorem inner_mfderiv_fst_torusCover {φ : Circle × Circle → Phase} {G : ℝ × ℝ → Phase}
    (hφ : ∀ x, φ (torusCover x) = G x) (hG : ContDiff ℝ ∞ G) (x v : ℝ × ℝ) :
    ⟪(φ (torusCover x)).2, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Space) (fun y => (φ y).1) (torusCover x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusCover x v)⟫ =
      ⟪(G x).2, (fderiv ℝ G x v).1⟫ := by
  have hf : fderiv ℝ (fun y => (G y).1) x v = (fderiv ℝ G x v).1 := by
    have := hasFDerivAt_fst.comp x (hG.differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun this.fderiv v
  rw [← hf, ← hφ]
  exact congrArg (fun u : Space => ⟪(φ (torusCover x)).2, u⟫) (mfderiv_torusCover_apply
    (φ := fun y => (φ y).1) (fun y => congrArg Prod.fst (hφ y)) (contDiff_fst.comp hG) x v)

/-- The unit conormals of the unit circle: over the point `z` the covector that is `Re w` times the
outward one plus `Im w` times the vertical one. -/
def roundTorus (x : Circle × Circle) : Phase :=
  (!₂[(x.1 : ℂ).re, (x.1 : ℂ).im, 0],
    !₂[(x.2 : ℂ).re * (x.1 : ℂ).re, (x.2 : ℂ).re * (x.1 : ℂ).im, (x.2 : ℂ).im])

/-- The horizontal unit covectors over the unit circle. -/
def planeTorus (x : Circle × Circle) : Phase :=
  (!₂[(x.1 : ℂ).re, (x.1 : ℂ).im, 0], !₂[(x.2 : ℂ).re, (x.2 : ℂ).im, 0])

/-- The unit conormals of the unit circle in real parameters. -/
def roundPlane (x : ℝ × ℝ) : Phase :=
  (!₂[cos x.1, sin x.1, 0], !₂[cos x.2 * cos x.1, cos x.2 * sin x.1, sin x.2])

theorem roundTorus_torusCover (x : ℝ × ℝ) : roundTorus (torusCover x) = roundPlane x := by
  simp only [roundTorus, torusCover, roundPlane, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem contDiff_roundPlane : ContDiff ℝ ∞ roundPlane := by
  refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (contDiff_euclidean.2 fun i => ?_) <;>
    fin_cases i <;> simp <;> fun_prop

/-- The derivative of the unit conormals of the unit circle along a line. -/
theorem fderiv_roundPlane (x v : ℝ × ℝ) : fderiv ℝ roundPlane x v =
    (!₂[-(v.1 * sin x.1), v.1 * cos x.1, 0],
      !₂[-(v.2 * sin x.2) * cos x.1 - cos x.2 * (v.1 * sin x.1),
        -(v.2 * sin x.2) * sin x.1 + cos x.2 * (v.1 * cos x.1), v.2 * cos x.2]) := by
  have hs : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hc : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => cos (a + s * b)) (-(b * sin a)) 0 := fun a b => by
    convert (hs a b).cos using 1
    simp [mul_comm]
  have hS : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => sin (a + s * b)) (b * cos a) 0 := fun a b => by
    convert (hs a b).sin using 1
    simp [mul_comm]
  have h := (contDiff_roundPlane.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
  refine h.unique (HasDerivAt.prodMk (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_)
    (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_))
  · fin_cases i
    · simpa using hc x.1 v.1
    · simpa using hS x.1 v.1
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have h0 : HasDerivAt (fun s => cos (x.2 + s * v.2) * cos (x.1 + s * v.1))
        (-(v.2 * sin x.2) * cos x.1 - cos x.2 * (v.1 * sin x.1)) 0 :=
      ((hc x.2 v.2).mul (hc x.1 v.1)).congr_deriv (by simp; ring)
    have h1 : HasDerivAt (fun s => cos (x.2 + s * v.2) * sin (x.1 + s * v.1))
        (-(v.2 * sin x.2) * sin x.1 + cos x.2 * (v.1 * cos x.1)) 0 :=
      ((hc x.2 v.2).mul (hS x.1 v.1)).congr_deriv (by simp)
    fin_cases i
    · exact h0
    · exact h1
    · exact hS x.2 v.2

/-- The conormals are unit covectors. -/
theorem norm_roundPlane_snd (x : ℝ × ℝ) : ‖(roundPlane x).2‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp only [roundPlane, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
  linear_combination cos x.2 ^ 2 * Real.sin_sq_add_cos_sq x.1 + Real.sin_sq_add_cos_sq x.2

/-- The form `p dq` vanishes on the conormals. -/
theorem inner_fderiv_roundPlane (x v : ℝ × ℝ) :
    ⟪(roundPlane x).2, (fderiv ℝ roundPlane x v).1⟫ = 0 := by
  rw [fderiv_roundPlane]
  simp [roundPlane, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The conormals are an immersed torus. -/
theorem injective_fderiv_roundPlane (x : ℝ × ℝ) : Function.Injective (fderiv ℝ roundPlane x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_roundPlane] at hv
  have h0 : -(v.1 * sin x.1) = 0 := congrArg (fun w : Phase => w.1 0) hv
  have h1 : v.1 * cos x.1 = 0 := congrArg (fun w : Phase => w.1 1) hv
  have h2 : -(v.2 * sin x.2) * cos x.1 - cos x.2 * (v.1 * sin x.1) = 0 :=
    congrArg (fun w : Phase => w.2 0) hv
  have h3 : -(v.2 * sin x.2) * sin x.1 + cos x.2 * (v.1 * cos x.1) = 0 :=
    congrArg (fun w : Phase => w.2 1) hv
  have h4 : v.2 * cos x.2 = 0 := congrArg (fun w : Phase => w.2 2) hv
  have c1 := Real.sin_sq_add_cos_sq x.1
  have c2 := Real.sin_sq_add_cos_sq x.2
  refine Prod.ext (show v.1 = 0 from ?_) (show v.2 = 0 from ?_)
  · linear_combination -sin x.1 * h0 + cos x.1 * h1 - v.1 * c1
  · linear_combination -(sin x.2 * cos x.1) * h2 - sin x.2 * sin x.1 * h3 + cos x.2 * h4 -
      v.2 * c2 - v.2 * sin x.2 ^ 2 * c1

theorem roundTorus_injective : Function.Injective roundTorus := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have h0 : (z : ℂ).re = (z' : ℂ).re := congrArg (fun u : Phase => u.1 0) h
  have h1 : (z : ℂ).im = (z' : ℂ).im := congrArg (fun u : Phase => u.1 1) h
  have h2 : (w : ℂ).re * (z : ℂ).re = (w' : ℂ).re * (z' : ℂ).re :=
    congrArg (fun u : Phase => u.2 0) h
  have h3 : (w : ℂ).re * (z : ℂ).im = (w' : ℂ).re * (z' : ℂ).im :=
    congrArg (fun u : Phase => u.2 1) h
  have h4 : (w : ℂ).im = (w' : ℂ).im := congrArg (fun u : Phase => u.2 2) h
  have hz : (z' : ℂ).re ^ 2 + (z' : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z'
    rw [Complex.normSq_apply] at this
    linarith
  rw [h0] at h2
  rw [h1] at h3
  refine Prod.ext (Circle.ext (Complex.ext h0 h1)) (Circle.ext (Complex.ext ?_ h4))
  linear_combination (z' : ℂ).re * h2 + (z' : ℂ).im * h3 - ((w : ℂ).re - (w' : ℂ).re) * hz

/-- The conormals of the unit circle are an embedded torus. -/
theorem isSmoothEmbedding_roundTorus :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ roundTorus :=
  isSmoothEmbedding_of_torusCover roundTorus_torusCover contDiff_roundPlane
    (fun x y h => roundTorus_injective (by rwa [roundTorus_torusCover, roundTorus_torusCover]))
    injective_fderiv_roundPlane

theorem norm_roundTorus_snd (x : Circle × Circle) : ‖(roundTorus x).2‖ = 1 := by
  obtain ⟨x, rfl⟩ := torusCover_surjective x
  rw [roundTorus_torusCover, norm_roundPlane_snd]

/-- The form `p dq` pulls back to zero under the conormals. -/
theorem inner_mfderiv_roundTorus (x : Circle × Circle)
    (v : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    ⟪(roundTorus x).2,
      mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Space) (fun y => (roundTorus y).1) x v⟫ = 0 := by
  obtain ⟨x, rfl⟩ := torusCover_surjective x
  obtain ⟨v, rfl⟩ := mfderiv_torusCover_surjective x v
  exact (inner_mfderiv_fst_torusCover roundTorus_torusCover contDiff_roundPlane x v).trans
    (inner_fderiv_roundPlane x v)

/-- The image of `roundTorus` is the unit conormal torus of the unit circle. -/
theorem range_roundTorus : range roundTorus = unitConormal Knot.unknot := by
  have hd : ∀ s, deriv (Knot.unknot 0) s = !₂[-sin s, cos s, 0] := fun s =>
    (Knot.hasDerivAt_euclidean_iff.2 fun i => by
      fin_cases i
      · exact hasDerivAt_cos s
      · exact hasDerivAt_sin s
      · exact hasDerivAt_const s (0 : ℝ)).deriv
  ext ⟨q, p⟩
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := torusCover_surjective x
    rw [roundTorus_torusCover] at hx
    rw [← hx]
    refine ⟨x.1, rfl, norm_roundPlane_snd x, ?_⟩
    rw [hd]
    simp [roundPlane, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  · rintro ⟨s, hq, hp, ho⟩
    rw [hd] at ho
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one] at hp
    simp only [Real.norm_eq_abs, sq_abs] at hp
    simp [PiLp.inner_apply, Fin.sum_univ_three] at ho
    have hs := Real.sin_sq_add_cos_sq s
    have hw : (p 0 * cos s + p 1 * sin s) ^ 2 + p 2 ^ 2 = 1 := by
      linear_combination hp + (p 0 ^ 2 + p 1 ^ 2) * hs - (cos s * p 1 - sin s * p 0) * ho
    let w : Circle := ⟨⟨p 0 * cos s + p 1 * sin s, p 2⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      linarith)⟩
    refine ⟨(Circle.exp s, w), Prod.ext ?_ ?_⟩
    · rw [← hq]
      ext i
      fin_cases i
      · exact Complex.exp_ofReal_mul_I_re s
      · exact Complex.exp_ofReal_mul_I_im s
      · rfl
    · ext i
      fin_cases i
      · exact (congrArg _ (Complex.exp_ofReal_mul_I_re s)).trans
          (show (p 0 * cos s + p 1 * sin s) * cos s = p 0 by
            linear_combination p 0 * hs + sin s * ho)
      · exact (congrArg _ (Complex.exp_ofReal_mul_I_im s)).trans
          (show (p 0 * cos s + p 1 * sin s) * sin s = p 1 by
            linear_combination p 1 * hs - cos s * ho)
      · rfl

/-- Twice the conormals of the unit circle are an embedded torus. -/
theorem isSmoothEmbedding_long : IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞
    fun x => ((roundTorus x).1, (2 : ℝ) • (roundTorus x).2) := by
  let L : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Space Space).prod
    ((2 : ℝ) • ContinuousLinearMap.snd ℝ Space Space)
  have hL : Function.Injective L := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    exact Prod.ext h1 (smul_right_injective Space (two_ne_zero (α := ℝ)) h2)
  refine isSmoothEmbedding_of_torusCover (G := L ∘ roundPlane)
    (fun x => congrArg L (roundTorus_torusCover x)) (L.contDiff.comp contDiff_roundPlane)
    (fun x y h => roundTorus_injective (by
      rw [roundTorus_torusCover, roundTorus_torusCover]
      exact hL h)) fun x => ?_
  rw [fderiv_comp x L.differentiableAt (contDiff_roundPlane.differentiable (by simp) x), L.fderiv]
  exact hL.comp (injective_fderiv_roundPlane x)

/-- The conormals of the unit circle run through twice, in real parameters. -/
theorem double_torusCover (x : ℝ × ℝ) :
    roundTorus ((torusCover x).1 ^ 2, (torusCover x).2) = roundPlane (2 * x.1, x.2) := by
  rw [← roundTorus_torusCover]
  simp only [torusCover, two_mul, Circle.exp_add, sq]

theorem contDiff_double : ContDiff ℝ ∞ fun x : ℝ × ℝ => roundPlane (2 * x.1, x.2) :=
  contDiff_roundPlane.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

theorem fderiv_double (x v : ℝ × ℝ) : fderiv ℝ (fun x : ℝ × ℝ => roundPlane (2 * x.1, x.2)) x v =
    fderiv ℝ roundPlane (2 * x.1, x.2) (2 * v.1, v.2) := by
  have h : HasFDerivAt (fun x : ℝ × ℝ => (2 * x.1, x.2))
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    (hasFDerivAt_fst.const_mul 2).prodMk hasFDerivAt_snd
  exact DFunLike.congr_fun ((contDiff_roundPlane.differentiable (by simp)
    (2 * x.1, x.2)).hasFDerivAt.comp x h).fderiv v

/-- The conormals of the unit circle run through twice are an immersed torus. -/
theorem isImmersion_double : IsImmersion ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞
    fun x : Circle × Circle => roundTorus (x.1 ^ 2, x.2) := by
  refine isImmersion_of_torusCover (φ := fun x => roundTorus (x.1 ^ 2, x.2)) double_torusCover
    contDiff_double fun x v w h => ?_
  rw [fderiv_double, fderiv_double] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (injective_fderiv_roundPlane _ h)
  exact Prod.ext (mul_left_cancel₀ two_ne_zero h1) h2

/-- The form `p dq` pulls back to zero under the conormals run through twice. -/
theorem inner_mfderiv_double (x : Circle × Circle) (v : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    ⟪(roundTorus (x.1 ^ 2, x.2)).2, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Space)
      (fun y : Circle × Circle => (roundTorus (y.1 ^ 2, y.2)).1) x v⟫ = 0 := by
  obtain ⟨x, rfl⟩ := torusCover_surjective x
  obtain ⟨v, rfl⟩ := mfderiv_torusCover_surjective x v
  refine (inner_mfderiv_fst_torusCover (φ := fun x => roundTorus (x.1 ^ 2, x.2)) double_torusCover
    contDiff_double x v).trans ?_
  refine (congrArg (fun u : Phase => ⟪(roundPlane (2 * x.1, x.2)).2, u.1⟫)
    (fderiv_double x v)).trans (inner_fderiv_roundPlane _ _)

/-! ### The horizontal covectors -/

/-- The horizontal unit covectors over the unit circle in real parameters. -/
def planePlane (x : ℝ × ℝ) : Phase := (!₂[cos x.1, sin x.1, 0], !₂[cos x.2, sin x.2, 0])

theorem planeTorus_torusCover (x : ℝ × ℝ) : planeTorus (torusCover x) = planePlane x := by
  simp only [planeTorus, torusCover, planePlane, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem contDiff_planePlane : ContDiff ℝ ∞ planePlane := by
  refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (contDiff_euclidean.2 fun i => ?_) <;>
    fin_cases i <;> simp <;> fun_prop

theorem fderiv_planePlane (x v : ℝ × ℝ) : fderiv ℝ planePlane x v =
    (!₂[-(v.1 * sin x.1), v.1 * cos x.1, 0], !₂[-(v.2 * sin x.2), v.2 * cos x.2, 0]) := by
  have hs : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hc : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => cos (a + s * b)) (-(b * sin a)) 0 := fun a b => by
    convert (hs a b).cos using 1
    simp [mul_comm]
  have hS : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => sin (a + s * b)) (b * cos a) 0 := fun a b => by
    convert (hs a b).sin using 1
    simp [mul_comm]
  have h := (contDiff_planePlane.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
  refine h.unique (HasDerivAt.prodMk (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_)
    (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_))
  · fin_cases i
    · exact hc x.1 v.1
    · exact hS x.1 v.1
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · fin_cases i
    · exact hc x.2 v.2
    · exact hS x.2 v.2
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem planeTorus_injective : Function.Injective planeTorus := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  exact Prod.ext (Circle.ext (Complex.ext (congrArg (fun u : Phase => u.1 0) h)
      (congrArg (fun u : Phase => u.1 1) h)))
    (Circle.ext (Complex.ext (congrArg (fun u : Phase => u.2 0) h)
      (congrArg (fun u : Phase => u.2 1) h)))

/-- The horizontal unit covectors over the unit circle are an embedded torus. -/
theorem isSmoothEmbedding_planeTorus :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ planeTorus := by
  refine isSmoothEmbedding_of_torusCover planeTorus_torusCover contDiff_planePlane
    (fun x y h => planeTorus_injective (by rwa [planeTorus_torusCover, planeTorus_torusCover]))
    fun x => (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_planePlane] at hv
  have h0 : -(v.1 * sin x.1) = 0 := congrArg (fun w : Phase => w.1 0) hv
  have h1 : v.1 * cos x.1 = 0 := congrArg (fun w : Phase => w.1 1) hv
  have h2 : -(v.2 * sin x.2) = 0 := congrArg (fun w : Phase => w.2 0) hv
  have h3 : v.2 * cos x.2 = 0 := congrArg (fun w : Phase => w.2 1) hv
  refine Prod.ext (show v.1 = 0 from ?_) (show v.2 = 0 from ?_)
  · linear_combination -sin x.1 * h0 + cos x.1 * h1 - v.1 * Real.sin_sq_add_cos_sq x.1
  · linear_combination -sin x.2 * h2 + cos x.2 * h3 - v.2 * Real.sin_sq_add_cos_sq x.2

theorem norm_planeTorus_snd (x : Circle × Circle) : ‖(planeTorus x).2‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  have := Circle.normSq_coe x.2
  rw [Complex.normSq_apply] at this
  simp only [planeTorus, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
  linarith

/-- The form `p dq` does not vanish on the horizontal covectors. -/
theorem exists_inner_mfderiv_planeTorus_ne_zero : ∃ x v, ⟪(planeTorus x).2,
    mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Space) (fun y => (planeTorus y).1) x v⟫ ≠ 0 := by
  refine ⟨torusCover (0, π / 2), mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusCover (0, π / 2)
    ((1, 0) : ℝ × ℝ), fun h => ?_⟩
  have h1 := (inner_mfderiv_fst_torusCover planeTorus_torusCover contDiff_planePlane (0, π / 2)
    (1, 0)).symm.trans h
  rw [fderiv_planePlane] at h1
  simp [planePlane] at h1

end KnotContact.TorusExamples
