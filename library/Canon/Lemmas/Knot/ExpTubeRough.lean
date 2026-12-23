/-
A once continuously differentiable variant of the exponential tube of the round circle.
-/
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Skein.RoughCylinder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The exponential tube with a rough disc coordinate

The map `x + iy ↦ (x + x |x|) + iy` of the plane is an injective continuously differentiable
immersion fixing the origin, and is not twice differentiable along `x = 0`.  Composed with the
exponential tube in the disc coordinate, it gives a map of `ℝ × ℂ` that has every clause of a
tubular neighbourhood of the round circle except smoothness.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace ExpTube

/-- The map `x + iy ↦ (x + x |x|) + iy` of the plane. -/
def rough (w : ℂ) : ℂ := ⟨w.re + w.re * |w.re|, w.im⟩

theorem rough_injective : Function.Injective rough := fun _ _ h =>
  Complex.ext (Skein.strictMono_add_mul_abs.injective (congrArg Complex.re h :))
    (congrArg Complex.im h :)

/-- The exponential tube composed with `rough` in the disc coordinate. -/
def roughFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := tubeFun (p.1, rough p.2)

/-- The rough tube is continuously differentiable. -/
theorem contDiff_one_roughFun : ContDiff ℝ 1 roughFun := by
  have hre : ContDiff ℝ 1 fun w : ℂ => w.re + w.re * |w.re| :=
    Complex.reCLM.contDiff.add (Real.contDiff_one_mul_abs.comp Complex.reCLM.contDiff)
  have h : ContDiff ℝ 1 rough :=
    (Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk Complex.imCLM.contDiff) :)
  exact (contDiff_tubeFun.of_le (by exact_mod_cast le_top)).comp
    (contDiff_fst.prodMk (h.comp contDiff_snd))

/-- The rough tube is a continuously differentiable map of manifolds. -/
theorem contMDiff_one_roughFun :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) 1 roughFun := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_one_roughFun.contMDiff

/-- The rough tube has period `2π` in the circle variable. -/
theorem roughFun_add_two_pi (t : ℝ) (w : ℂ) :
    roughFun (t + 2 * Real.pi, w) = roughFun (t, w) :=
  tubeFun_add_two_pi t (rough w)

/-- On `ℝ × {0}` the rough tube is the round circle. -/
theorem roughFun_zero (t : ℝ) : roughFun (t, 0) = unknotCurve t := by
  have h : rough 0 = 0 := by apply Complex.ext <;> simp [rough]
  rw [roughFun, h]
  exact tubeFun_zero t

/-- The rough tube is injective modulo the period. -/
theorem roughFun_injective {p q : ℝ × ℂ} (h : roughFun p = roughFun q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) :=
  ⟨rough_injective (tubeFun_injective h).1, (tubeFun_injective h).2⟩

/-- The differential of the rough tube is injective everywhere. -/
theorem mfderiv_roughFun_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) roughFun p) := by
  rw [Tube.mfderiv_eq_fderiv_of_euclidean]
  let c : ℝ := 1 + 2 * |p.2.re|
  let L : ℂ →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((c • Complex.reCLM).prod Complex.imCLM)
  have hL : HasFDerivAt rough L p.2 :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp p.2
      (((Skein.hasDerivAt_add_mul_abs p.2.re).comp_hasFDerivAt (h₂ := fun x : ℝ => x + x * |x|) p.2
        Complex.reCLM.hasFDerivAt).prodMk Complex.imCLM.hasFDerivAt) :)
  have hin : HasFDerivAt (fun q : ℝ × ℂ => (q.1, rough q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk (hL.comp p hasFDerivAt_snd)
  have hd : HasFDerivAt roughFun ((fderiv ℝ tubeFun (p.1, rough p.2)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) p :=
    ((contDiff_tubeFun.differentiable (by simp) (p.1, rough p.2)).hasFDerivAt).comp
      (f := fun q : ℝ × ℂ => (q.1, rough q.2)) p hin
  rw [hd.fderiv]
  intro v w hvw
  have hu := fderiv_tubeFun_injective _ hvw
  have h1 : v.1 = w.1 := (congrArg Prod.fst hu :)
  have h2 : L v.2 = L w.2 := (congrArg Prod.snd hu :)
  have hre : c * v.2.re = c * w.2.re := (congrArg Complex.re h2 :)
  have him : v.2.im = w.2.im := (congrArg Complex.im h2 :)
  exact Prod.ext h1 (Complex.ext (mul_left_cancel₀ (by positivity) hre) him)

/-- The rough tube is not smooth. -/
theorem not_contMDiff_roughFun :
    ¬ ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ roughFun := fun h => by
  have hline : ContDiff ℝ ∞ fun x : ℝ => ((0 : ℝ), (x : ℂ)) :=
    contDiff_const.prodMk Complex.ofRealCLM.contDiff
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have h1 : ContDiff ℝ ∞ fun x : ℝ => roughFun (0, (x : ℂ)) :=
    (contMDiff_iff_contDiff.1 h).comp hline
  have h2 : ContDiff ℝ ∞ fun x : ℝ => roughFun (0, (x : ℂ)) 0 := contDiff_euclidean.1 h1 0
  have heq : (fun x : ℝ => roughFun (0, (x : ℂ)) 0) = fun x => Real.exp (x + x * |x|) := by
    funext x
    simp [roughFun, rough, tubeFun_apply_zero]
  rw [heq] at h2
  have h3 : ContDiff ℝ ∞ fun x : ℝ => x + x * |x| := by
    simpa only [Real.log_exp] using ContDiff.log h2 fun x => (Real.exp_pos (x + x * |x|)).ne'
  refine Real.not_contDiff_two_mul_abs ?_
  convert (h3.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).sub contDiff_id using 2
  · rfl
  simp

end ExpTube

end Knot
