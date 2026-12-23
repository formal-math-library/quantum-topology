/-
Derivatives along complexified vectors.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Derivatives along complexified vectors

For a function on a real normed space with values in a complex one the derivative along
`v + √-1 w` is that along `v` plus `√-1` times that along `w`.  The Wirtinger derivatives on the
plane and the holomorphic and antiholomorphic derivatives in parameters are of this form; all of
them commute and obey the product rule.

## Main definitions

* `FurtherTheory.Faithful.cderiv`: the derivative along a complexified vector.
* `FurtherTheory.Faithful.traceCLM`: the trace as a continuous functional.
-/

open Complex Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The derivative of `f` along the complexified vector `ξ.1 + √-1 ξ.2`. -/
def cderiv (ξ : X × X) (f : X → V) (x : X) : V :=
  fderiv ℝ f x ξ.1 + I • fderiv ℝ f x ξ.2

variable {ξ η : X × X} {x : X}

/-- Functions equal near a point have the same derivatives there. -/
theorem cderiv_congr {f g : X → V} (h : f =ᶠ[𝓝 x] g) : cderiv ξ f x = cderiv ξ g x := by
  rw [cderiv, h.fderiv_eq, cderiv]

/-- The derivative of a constant vanishes. -/
theorem cderiv_const (v : V) : cderiv ξ (fun _ => v) x = 0 := by
  simp [cderiv]

/-- The derivative of a sum. -/
theorem cderiv_add {f g : X → V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cderiv ξ (fun y => f y + g y) x = cderiv ξ f x + cderiv ξ g x := by
  simp only [cderiv, fderiv_fun_add hf hg, _root_.add_apply, smul_add]
  abel

/-- The derivative of an opposite. -/
theorem cderiv_neg {f : X → V} : cderiv ξ (fun y => -f y) x = -cderiv ξ f x := by
  simp only [cderiv, fderiv_fun_neg, _root_.neg_apply, smul_neg]
  abel

/-- The derivative of a difference. -/
theorem cderiv_sub {f g : X → V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cderiv ξ (fun y => f y - g y) x = cderiv ξ f x - cderiv ξ g x := by
  simp only [cderiv, fderiv_fun_sub hf hg, _root_.sub_apply, smul_sub]
  abel

/-- The derivatives commute with complex linear maps. -/
theorem cderiv_clm (L : V →L[ℂ] W) {f : X → V} (hf : DifferentiableAt ℝ f x) :
    cderiv ξ (fun y => L (f y)) x = L (cderiv ξ f x) := by
  have h : fderiv ℝ (fun y => L (f y)) x = (L.restrictScalars ℝ).comp (fderiv ℝ f x) :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp [cderiv, h]

/-- The chain rule. -/
theorem cderiv_comp_of_hasFDerivAt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → V}
    {g : Y → X} {L : Y →L[ℝ] X} {y : Y} (hf : DifferentiableAt ℝ f (g y)) (hg : HasFDerivAt g L y)
    (ζ : Y × Y) : cderiv ζ (fun t => f (g t)) y = cderiv (L ζ.1, L ζ.2) f (g y) := by
  have h : fderiv ℝ (fun t => f (g t)) y = (fderiv ℝ f (g y)).comp L :=
    (hf.hasFDerivAt.comp y hg).fderiv
  simp [cderiv, h]

/-- The derivative along a sum of vectors. -/
theorem cderiv_add_vector {f : X → V} : cderiv (ξ + η) f x = cderiv ξ f x + cderiv η f x := by
  simp only [cderiv, Prod.fst_add, Prod.snd_add, map_add, smul_add]
  abel

/-- The derivative of a multiple. -/
theorem cderiv_const_smul (c : ℂ) {f : X → V} (hf : DifferentiableAt ℝ f x) :
    cderiv ξ (fun y => c • f y) x = c • cderiv ξ f x :=
  cderiv_clm (c • ContinuousLinearMap.id ℂ V) hf

/-- The product rule for a bilinear map. -/
private theorem cderiv_bilinear (T : V →L[ℂ] W →L[ℂ] Z) {f : X → V} {g : X → W}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cderiv ξ (fun y => T (f y) (g y)) x = T (cderiv ξ f x) (g x) + T (f x) (cderiv ξ g x) := by
  have h := ((T.bilinearRestrictScalars ℝ).hasFDerivAt_of_bilinear hf.hasFDerivAt
    hg.hasFDerivAt).fderiv
  have h' : ∀ v, fderiv ℝ (fun y => T (f y) (g y)) x v =
    T (f x) (fderiv ℝ g x v) + T (fderiv ℝ f x v) (g x) := DFunLike.congr_fun h
  rw [cderiv, h', h', smul_add, cderiv, cderiv, map_add, map_add, _root_.add_apply, map_smul,
    map_smul, _root_.smul_apply, add_add_add_comm, add_comm]

/-- The derivative of a composite of two families of linear maps. -/
theorem cderiv_comp {f : X → W →L[ℂ] Z} {g : X → V →L[ℂ] W} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    cderiv ξ (fun y => f y ∘L g y) x = cderiv ξ f x ∘L g x + f x ∘L cderiv ξ g x :=
  cderiv_bilinear (ContinuousLinearMap.compL ℂ V W Z) hf hg

/-- A bilinear map of two smooth functions is smooth. -/
private theorem contDiffAt_bilinear (T : V →L[ℂ] W →L[ℂ] Z) {f : X → V} {g : X → W}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => T (f y) (g y)) x :=
  (T.bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- Composites of smooth families of complex linear maps are smooth. -/
theorem contDiffAt_clm_comp {f : X → W →L[ℂ] Z} {g : X → V →L[ℂ] W} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => f y ∘L g y) x :=
  contDiffAt_bilinear (ContinuousLinearMap.compL ℂ V W Z) hf hg

/-- Derivatives of smooth functions are smooth. -/
theorem contDiffAt_cderiv {f : X → V} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (cderiv ξ f) x := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact (h.clm_apply contDiffAt_const).add ((h.clm_apply contDiffAt_const).const_smul I)

/-- **The derivatives commute.** -/
theorem cderiv_comm {f : X → V} (hf : ContDiffAt ℝ ∞ f x) :
    cderiv ξ (cderiv η f) x = cderiv η (cderiv ξ f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hv : ∀ v w, fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v :=
    fun v w => by
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp
  have hdv : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x := fun v =>
    hd.clm_apply (differentiableAt_const v)
  have hs := (hf.of_le (by norm_cast) : ContDiffAt ℝ 2 f x).isSymmSndFDerivAt (by simp)
  have key : ∀ ξ η : X × X, fderiv ℝ (cderiv η f) x = fderiv ℝ (fun y => fderiv ℝ f y η.1) x +
      I • fderiv ℝ (fun y => fderiv ℝ f y η.2) x := fun ξ η => by
    refine HasFDerivAt.fderiv ?_
    exact (hdv η.1).hasFDerivAt.add ((hdv η.2).hasFDerivAt.const_smul I)
  rw [cderiv, cderiv, key ξ η, key η ξ]
  simp only [_root_.add_apply, _root_.smul_apply, hv, smul_add, hs.eq η.1, hs.eq η.2]
  abel

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable (V) in
/-- The trace as a continuous functional. -/
def traceCLM : (V →L[ℂ] V) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℂ V ∘ₗ ContinuousLinearMap.coeLM ℂ)

/-- The functional is the trace. -/
theorem traceCLM_apply (f : V →L[ℂ] V) : traceCLM V f = LinearMap.trace ℂ V f :=
  rfl

/-- The trace of a composite does not depend on the order. -/
theorem traceCLM_comp_comm (f : V →L[ℂ] W) (g : W →L[ℂ] V) :
    traceCLM W (f ∘L g) = traceCLM V (g ∘L f) :=
  LinearMap.trace_comp_comm' (g : W →ₗ[ℂ] V) (f : V →ₗ[ℂ] W)

end FurtherTheory.Faithful
