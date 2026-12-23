import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Tangent vectors of a regular level set

A function that is constant on a level set of a submersion, near a point, has a differential at
that point that vanishes on the kernel of the differential of the submersion: the kernel is the
tangent space of the level set, each of its vectors being the velocity of a curve in the level
set, which the implicit function theorem gives.

## Main statements

* `fderiv_eq_zero_of_eventually_eq_of_mem_ker`: the statement for maps of normed spaces.
* `Manifold.mfderiv_eq_zero_of_eventually_eq_of_mfderiv_eq_zero`: the statement on a manifold
  without boundary.
* `Manifold.surjective_mfderiv_comp_of_eventually_eq`: if `g` meets a regular level set of `φ`
  transversally at a point, the level set being near that point a level set of `ψ`, then the
  differentials of `ψ ∘ g` and of `ψ` at that point have the same range.
-/

open Set Filter
open scoped Manifold ContDiff Topology

/-- If `φ` is strictly differentiable at `a` with a derivative `φ'` onto a space of finite
dimension, and `ψ` is constant near `a` on the level set of `φ` through `a`, then the derivative
of `ψ` at `a` vanishes on the kernel of `φ'`. -/
theorem fderiv_eq_zero_of_eventually_eq_of_mem_ker {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E → F} {φ' : E →L[ℝ] F}
    {ψ : E → G} {ψ' : E →L[ℝ] G} {a : E} (hφ : HasStrictFDerivAt φ φ' a)
    (hφ' : Function.Surjective φ') (hψ : HasFDerivAt ψ ψ' a)
    (h : ∀ᶠ y in 𝓝 a, φ y = φ a → ψ y = ψ a) {w : E} (hw : φ' w = 0) : ψ' w = 0 := by
  have hr : φ'.range = ⊤ := LinearMap.range_eq_top.2 hφ'
  set w' : φ'.ker := ⟨w, hw⟩ with hw'
  set γ : ℝ → E := fun t => hφ.implicitFunction φ φ' hr (φ a) (t • w') with hγ
  have hγ0 : γ 0 = a := by
    simp only [hγ, zero_smul]
    exact hφ.implicitFunction_apply_image hr
  have hline : HasDerivAt (fun t : ℝ => t • w') w' 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w'
  have himp : HasFDerivAt (hφ.implicitFunction φ φ' hr (φ a)) φ'.ker.subtypeL ((0 : ℝ) • w') := by
    rw [zero_smul]
    exact (hφ.to_implicitFunction hr).hasFDerivAt
  have hγd : HasDerivAt γ w 0 := by
    have h1 : HasDerivAt (hφ.implicitFunction φ φ' hr (φ a) ∘ fun t : ℝ => t • w')
        (φ'.ker.subtypeL w') 0 := himp.comp_hasDerivAt (0 : ℝ) hline
    exact h1
  have hψγ : HasDerivAt (ψ ∘ γ) (ψ' w) 0 := by
    have hψ0 : HasFDerivAt ψ ψ' (γ 0) := by rw [hγ0]; exact hψ
    exact hψ0.comp_hasDerivAt (0 : ℝ) hγd
  have htend : Tendsto (fun t : ℝ => (φ a, t • w')) (𝓝 0) (𝓝 (φ a, (0 : φ'.ker))) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    simpa using hline.continuousAt.tendsto
  have hlevel : ∀ᶠ t in 𝓝 (0 : ℝ), φ (γ t) = φ a :=
    htend.eventually (hφ.map_implicitFunction_eq hr)
  have hγc : Tendsto γ (𝓝 0) (𝓝 a) := by
    have := hγd.continuousAt.tendsto
    rwa [hγ0] at this
  have hconst : (ψ ∘ γ) =ᶠ[𝓝 0] fun _ => ψ a := by
    filter_upwards [hlevel, hγc.eventually h] with t h1 h2
    exact h2 h1
  have hzero : HasDerivAt (ψ ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (ψ a)).congr_of_eventuallyEq hconst
  exact hψγ.unique hzero

namespace Manifold

variable {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- On a manifold without boundary, if `φ` is continuously differentiable at `q` with a
differential onto a space of finite dimension there, and `ψ` is constant near `q` on the level
set of `φ` through `q`, then the differential of `ψ` at `q` vanishes on the kernel of the
differential of `φ`. -/
theorem mfderiv_eq_zero_of_eventually_eq_of_mfderiv_eq_zero [CompleteSpace EQ] [IQ.Boundaryless]
    [FiniteDimensional ℝ F] {φ : Q → F} {ψ : Q → G} {q : Q}
    (hφ : ContMDiffAt IQ 𝓘(ℝ, F) 1 φ q) (hφ' : Function.Surjective (mfderiv IQ 𝓘(ℝ, F) φ q))
    (hψ : MDifferentiableAt IQ 𝓘(ℝ, G) ψ q) (h : ∀ᶠ y in 𝓝 q, φ y = φ q → ψ y = ψ q)
    {w : TangentSpace IQ q} (hw : mfderiv IQ 𝓘(ℝ, F) φ q w = 0) :
    mfderiv IQ 𝓘(ℝ, G) ψ q w = 0 := by
  set a : EQ := extChartAt IQ q q with ha
  have hsymm : (extChartAt IQ q).symm a = q := extChartAt_to_inv q
  have hφc : ContDiffAt ℝ 1 (φ ∘ (extChartAt IQ q).symm) a := by
    have h1 := (contMDiffAt_iff.1 hφ).2
    rw [IQ.range_eq_univ, contDiffWithinAt_univ] at h1
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using h1
  have hφd : HasFDerivAt (φ ∘ (extChartAt IQ q).symm) (mfderiv IQ 𝓘(ℝ, F) φ q) a := by
    have h1 := (hφ.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [IQ.range_eq_univ] at h1
    have h2 : HasFDerivAt (writtenInExtChartAt IQ 𝓘(ℝ, F) q φ) (mfderiv IQ 𝓘(ℝ, F) φ q)
        (extChartAt IQ q q) := hasFDerivWithinAt_univ.1 h1
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] using h2
  have hφs : HasStrictFDerivAt (φ ∘ (extChartAt IQ q).symm) (mfderiv IQ 𝓘(ℝ, F) φ q) a :=
    hφc.hasStrictFDerivAt' hφd one_ne_zero
  have hψd : HasFDerivAt (ψ ∘ (extChartAt IQ q).symm) (mfderiv IQ 𝓘(ℝ, G) ψ q) a := by
    have h1 := hψ.hasMFDerivAt.2
    rw [IQ.range_eq_univ] at h1
    have h2 : HasFDerivAt (writtenInExtChartAt IQ 𝓘(ℝ, G) q ψ) (mfderiv IQ 𝓘(ℝ, G) ψ q)
        (extChartAt IQ q q) := hasFDerivWithinAt_univ.1 h1
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] using h2
  have hev : ∀ᶠ y in 𝓝 a, (φ ∘ (extChartAt IQ q).symm) y = (φ ∘ (extChartAt IQ q).symm) a →
      (ψ ∘ (extChartAt IQ q).symm) y = (ψ ∘ (extChartAt IQ q).symm) a := by
    have hc : ContinuousAt (extChartAt IQ q).symm a := continuousAt_extChartAt_symm q
    have h' : ∀ᶠ y in 𝓝 ((extChartAt IQ q).symm a), φ y = φ q → ψ y = ψ q := by rwa [hsymm]
    filter_upwards [hc.eventually h'] with y hy
    simpa only [Function.comp_apply, hsymm] using hy
  exact fderiv_eq_zero_of_eventually_eq_of_mem_ker hφs hφ' hψd hev hw

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- Let `g` meet the level set of `φ` through `g x` transversally at `x`: the differential of
`φ ∘ g` at `x`, as the composite of the two differentials, is onto a space of finite dimension.
If `ψ` is constant near `g x` on that level set, then every value of the differential of `ψ` at
`g x` is a value of the composite of the differentials of `g` and of `ψ`. -/
theorem exists_mfderiv_comp_eq_of_eventually_eq [CompleteSpace EQ] [IQ.Boundaryless]
    [FiniteDimensional ℝ F] {g : P → Q} {φ : Q → F} {ψ : Q → G} {x : P}
    (hφ : ContMDiffAt IQ 𝓘(ℝ, F) 1 φ (g x))
    (hφ' : Function.Surjective ((mfderiv IQ 𝓘(ℝ, F) φ (g x)).comp (mfderiv IP IQ g x)))
    (hψ : MDifferentiableAt IQ 𝓘(ℝ, G) ψ (g x))
    (h : ∀ᶠ y in 𝓝 (g x), φ y = φ (g x) → ψ y = ψ (g x)) (w : TangentSpace IQ (g x)) :
    ∃ u : TangentSpace IP x,
      mfderiv IQ 𝓘(ℝ, G) ψ (g x) (mfderiv IP IQ g x u) = mfderiv IQ 𝓘(ℝ, G) ψ (g x) w := by
  obtain ⟨u, hu⟩ := hφ' (mfderiv IQ 𝓘(ℝ, F) φ (g x) w)
  refine ⟨u, ?_⟩
  have hsurj : Function.Surjective (mfderiv IQ 𝓘(ℝ, F) φ (g x)) := fun z => by
    obtain ⟨v, hv⟩ := hφ' z
    exact ⟨mfderiv IP IQ g x v, hv⟩
  have hker : mfderiv IQ 𝓘(ℝ, F) φ (g x) (mfderiv IP IQ g x u - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hu
  have h0 := mfderiv_eq_zero_of_eventually_eq_of_mfderiv_eq_zero hφ hsurj hψ h hker
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- Let `g` meet the level set of `φ` through `g x` transversally at `x`. If `ψ` is constant
near `g x` on that level set and is a submersion at `g x`, then the composite of the
differentials of `g` at `x` and of `ψ` at `g x` is onto. -/
theorem surjective_mfderiv_comp_of_eventually_eq [CompleteSpace EQ] [IQ.Boundaryless]
    [FiniteDimensional ℝ F] {g : P → Q} {φ : Q → F} {ψ : Q → G} {x : P}
    (hφ : ContMDiffAt IQ 𝓘(ℝ, F) 1 φ (g x))
    (hφ' : Function.Surjective ((mfderiv IQ 𝓘(ℝ, F) φ (g x)).comp (mfderiv IP IQ g x)))
    (hψ : MDifferentiableAt IQ 𝓘(ℝ, G) ψ (g x))
    (h : ∀ᶠ y in 𝓝 (g x), φ y = φ (g x) → ψ y = ψ (g x))
    (hψ' : Function.Surjective (mfderiv IQ 𝓘(ℝ, G) ψ (g x))) :
    Function.Surjective ((mfderiv IQ 𝓘(ℝ, G) ψ (g x)).comp (mfderiv IP IQ g x)) := fun z => by
  obtain ⟨w, rfl⟩ := hψ' z
  exact exists_mfderiv_comp_eq_of_eventually_eq hφ hφ' hψ h w

end Manifold
