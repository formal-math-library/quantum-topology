/-
The flat line twisted along the first period.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.LevelZero
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The twisted flat line over the classes on the torus

The velocity of the class of a smooth path of flat connections is the derivative of its periods.
So in the trivial line with the connection form `c dp₀` the numbers `exp (-i c p₀)` along the
path are parallel: for `c = π` the holonomy around the first circle is `-1`.

## Main results

* `FurtherTheory.ChernSimons.TorusModuli.mfderiv_mk`: the velocity of a path of classes.
* `FurtherTheory.ChernSimons.TorusModuli.isParallel_twist`: the parallel sections.
* `FurtherTheory.ChernSimons.TorusModuli.parallel_axis`: parallel sections around the first circle.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.ChernSimons.TorusModuli

open _root_.ChernSimons _root_.ChernSimons.CircleTorus

attribute [local instance] torusAction

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Circle EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  {D : UniversalData (𝓡 1) Circle ξ lam}
  {γ : ℝ → flatStar D torusBundle}

/-- The velocity of a path of classes is the derivative of the periods. -/
theorem mfderiv_mk (hγ : torusBundle.IsSmoothFamily fun t => (γ t).1) (t : ℝ) :
    letI := classTopology D
    letI := classCharts D
    @id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => StarModuli.mk D torusBundle (γ t)) t (1 : ℝ)) =
      fderiv ℝ (fun t => periods (γ t).1) t 1 := by
  let _ := classTopology D
  let _ := classCharts D
  set e := classHomeomorph D
  have hp : HasMFDerivAt 𝓘(ℝ, Plane) (𝓡 2) FlatTorus.proj (periods (γ t).1)
      (ContinuousLinearMap.id ℝ Plane) := by
    have := ((FlatTorus.contMDiff_proj (d := 2) 1 (periods (γ t).1)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt
    rwa [FlatTorus.mfderiv_proj] at this
  have hd : HasFDerivAt (fun t => periods (γ t).1) (fderiv ℝ (fun t => periods (γ t).1) t) t :=
    ((contDiff_periods hγ).differentiable (by simp) t).hasFDerivAt
  have h := (hasMFDerivAt_charts_symm e (FlatTorus.proj (periods (γ t).1))).comp t
    (hp.comp t hd.hasMFDerivAt)
  rw [show (fun t => StarModuli.mk D torusBundle (γ t)) =
    e.symm ∘ FlatTorus.proj ∘ fun t => periods (γ t).1 from
      funext fun t => (e.symm_apply_apply _).symm, h.mfderiv]
  rfl

/-- The translate by a whole first period is in the class of the untranslated connection. -/
theorem mk_starModel_axis :
    StarModuli.mk D torusBundle (starModel D (axis 0)) =
      StarModuli.mk D torusBundle (starModel D 0) := by
  have hp : ∀ p : Plane, classPeriods (StarModuli.mk D torusBundle (starModel D p)) =
      FlatTorus.proj p := fun p =>
    (classPeriods_mk _).trans (congrArg FlatTorus.proj (periods_model p))
  have h1 : FlatTorus.proj (axis 0) = FlatTorus.proj (0 : Plane) := by
    simpa [axis] using FlatTorus.proj_add_single_one (0 : Plane) 0
  exact (bijective_classPeriods D).1 ((hp _).trans (h1.trans (hp 0).symm))

/-- The periods of the translate with given periods. -/
theorem periods_starModel (p : Plane) : periods (starModel D p).1 = p :=
  periods_model p

/-- The numbers `exp (-i c p₀)` are smooth along a smooth path. -/
theorem contDiff_twist (hγ : torusBundle.IsSmoothFamily fun t => (γ t).1) (c : ℝ) :
    ContDiff ℝ ∞ fun t => Complex.exp (-Complex.I * ((c * periods (γ t).1 0 : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ ∞ fun t => periods (γ t).1 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (contDiff_periods hγ)
  have h2 : ContDiff ℝ ∞ fun t => ((c * periods (γ t).1 0 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h1)
  exact Complex.contDiff_exp.comp (contDiff_const.mul h2)

/-- The numbers `exp (-i c p₀)` are parallel in the line with form `c dp₀`. -/
theorem isParallel_twist (hγ : torusBundle.IsSmoothFamily fun t => (γ t).1) (c : ℝ) (z : ℂ) :
    letI := classTopology D
    letI := classCharts D
    haveI := isManifold_classCharts D
    (constLine (classHomeomorph D) c).IsParallel (fun t => StarModuli.mk D torusBundle (γ t))
      fun t => Complex.exp (-Complex.I * ((c * periods (γ t).1 0 : ℝ) : ℂ)) * z := by
  let _ := classTopology D
  let _ := classCharts D
  have := isManifold_classCharts D
  refine (isParallel_constLine (classHomeomorph D) _).2 fun t => ?_
  have hd := ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp t
    ((contDiff_periods hγ).differentiable (by simp) t).hasFDerivAt).hasDerivAt
  have h1 := ((((hd.const_mul c).ofReal_comp).const_mul (-Complex.I)).cexp).mul_const z
  rw [mfderiv_mk hγ t]
  refine h1.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  change _ = _ * ((c * (fderiv ℝ (fun t => periods (γ t).1) t 1) 0 : ℝ) : ℂ) * _
  simp only [PiLp.proj_apply]
  ring

/-- Along a smooth path there is a parallel section with any value at any time. -/
theorem exists_parallel (hγ : torusBundle.IsSmoothFamily fun t => (γ t).1) (c a : ℝ) (z : ℂ) :
    letI := classTopology D
    letI := classCharts D
    haveI := isManifold_classCharts D
    ∃ u, (constLine (classHomeomorph D) c).IsParallel
      (fun t => StarModuli.mk D torusBundle (γ t)) u ∧ u a = z := by
  let _ := classTopology D
  let _ := classCharts D
  have := isManifold_classCharts D
  refine ⟨_, isParallel_twist hγ c
    (Complex.exp (Complex.I * ((c * periods (γ a).1 0 : ℝ) : ℂ)) * z), ?_⟩
  show Complex.exp _ * (Complex.exp _ * z) = z
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, neg_add_cancel, zero_mul, Complex.exp_zero,
    one_mul]

/-- Around the first circle, parallel sections of the untwisted line come back and those of the
line twisted by `π` change sign. -/
theorem parallel_axis {c : ℝ} (u : ℝ → ℂ)
    (hu :
      letI := classTopology D
      letI := classCharts D
      haveI := isManifold_classCharts D
      (constLine (classHomeomorph D) c).IsParallel
        (fun t => StarModuli.mk D torusBundle (starModel D (t • axis 0))) u) :
    u 1 = Complex.exp (-Complex.I * (c : ℂ)) * u 0 := by
  let _ := classTopology D
  let _ := classCharts D
  have := isManifold_classCharts D
  have hγ : torusBundle.IsSmoothFamily fun t : ℝ =>
      (starModel D (t • axis 0)).1 :=
    isSmoothFamily_model.comp (contDiff_id.smul contDiff_const)
  have h := (isParallel_constLine (classHomeomorph D) _).1 hu
  have hv : ∀ t : ℝ, (@id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
      (fun t => StarModuli.mk D torusBundle (starModel D (t • axis 0))) t (1 : ℝ))) 0 = 1 := by
    intro t
    rw [mfderiv_mk hγ t]
    have hp : (fun t : ℝ => periods (starModel D (t • axis 0)).1) =
        fun t : ℝ => t • axis 0 := funext fun t => periods_model _
    have hd : HasFDerivAt (fun t : ℝ => t • axis 0)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis 0)) t :=
      (hasFDerivAt_id t).smul_const _
    rw [hp, hd.fderiv]
    simp [axis]
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (c : ℂ) * (t : ℂ)) * u t)
      0 t := fun t => by
    refine (((((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (c : ℂ))).cexp).mul
      (h t)).congr_deriv ?_
    rw [hv t]
    push_cast
    simp only [id, mul_one]
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul] at e
  rw [← e, ← mul_assoc, ← Complex.exp_add]
  simp

end FurtherTheory.ChernSimons.TorusModuli
