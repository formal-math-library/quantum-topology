/-
Maps of the cylinder and periodic maps.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The line times the plane

Tubes about circles are maps of `ℝ × ℂ` of period `2π` in the first variable.  Smooth maps of
`ℝ × ℂ` are smooth for the product models, and their differentials are their derivatives.

## Main results

* `HandleCalculus.Cerf.apply_add_int`: periodic maps repeat at integer multiples of the period.
* `HandleCalculus.Cerf.contMDiff_prod_of_contDiff`,
  `HandleCalculus.Cerf.contMDiff_triple_of_contDiff`: smoothness for the product models.
* `HandleCalculus.Cerf.mfderiv_prod_eq_fderiv`: the differential for the product models.
* `HandleCalculus.Cerf.contDiff_circleExp`: the exponential onto the circle is smooth.
-/

noncomputable section

open Function Real
open scoped Manifold ContDiff

namespace HandleCalculus.Cerf

/-- A map of period `2π` in the first variable repeats at integer multiples. -/
theorem apply_add_int {X : Type*} {T : ℝ × ℂ → X} (h : ∀ t w, T (t + 2 * π, w) = T (t, w))
    (n : ℤ) (t : ℝ) (w : ℂ) : T (t + n * (2 * π), w) = T (t, w) := by
  have hp : Periodic (fun s => T (s, w)) (2 * π) := fun s => h s w
  simpa using (hp.int_mul n) t

/-- A smooth map between products of lines and planes is smooth for the product models. -/
theorem contMDiff_prod_of_contDiff {Ψ : ℝ × ℂ → ℝ × ℂ} (h : ContDiff ℝ ∞ Ψ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ Ψ := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h.contMDiff

/-- A smooth map from triples to pairs is smooth for the product models. -/
theorem contMDiff_triple_of_contDiff {Ψ : ℝ × ℝ × ℂ → ℝ × ℂ} (h : ContDiff ℝ ∞ Ψ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ Ψ := by
  have e : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
      fun q : ℝ × ℝ × ℂ => q :=
    contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
      (contMDiff_snd.comp contMDiff_snd))
  exact (h.fst.contMDiff.comp e).prodMk (h.snd.contMDiff.comp e)

/-- For the product models the differential is the derivative. -/
theorem mfderiv_prod_eq_fderiv (Ψ : ℝ × ℂ → ℝ × ℂ) (p : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Ψ p : ℝ × ℂ →L[ℝ] ℝ × ℂ) =
      fderiv ℝ Ψ p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

/-- The exponential onto the circle is smooth into the plane. -/
theorem contDiff_circleExp : ContDiff ℝ ∞ fun t : ℝ => (Circle.exp t : ℂ) := by
  simp only [Circle.coe_exp]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

end HandleCalculus.Cerf
