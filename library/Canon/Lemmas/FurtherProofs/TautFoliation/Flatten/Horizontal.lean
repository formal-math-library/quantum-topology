/-
Two-forms on space that vanish in the vertical direction.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-forms that vanish in the vertical direction

A closed two-form on space that vanishes in the vertical direction has a density which does not
depend on the height.

## Main results

* `FurtherProofs.TautFoliation.fderiv_density_eq_zero`
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A two-form that vanishes in the vertical direction is given by its density. -/
theorem apply_eq_mul_of_vertical {σ : Space [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ v, σ ![EuclideanSpace.single 2 1, v] = 0) (v w : Space) :
    σ ![v, w] = (v 0 * w 1 - v 1 * w 0) *
      σ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
  have hv : ∀ v : Space, v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := fun v => by
    ext l
    fin_cases l <;> simp
  have h1 : ∀ u u' w : Space, σ ![u + u', w] = σ ![u, w] + σ ![u', w] := fun u u' w =>
    σ.toAlternatingMap.map_vecCons_add _ _ _
  have h2 : ∀ (a : ℝ) (u w : Space), σ ![a • u, w] = a * σ ![u, w] := fun a u w =>
    σ.toAlternatingMap.map_vecCons_smul _ _ _
  have h3 : ∀ u w : Space, σ ![u, w] = -σ ![w, u] := fun u w => by
    have h4 : (![u, w] : Fin 2 → Space) = ![w, u] ∘ Equiv.swap 0 1 := by
      funext j
      fin_cases j <;> rfl
    rw [h4]
    exact σ.toAlternatingMap.map_swap _ (by decide)
  have h4 : ∀ u : Space, σ ![u, u] = 0 := fun u => by linarith [h3 u u]
  conv_lhs => rw [hv v]
  rw [h1, h1, h2, h2, h2, h, h3 _ w, h3 _ w, hv w]
  simp only [h1, h2, h4, h]
  rw [h3 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)]
  simp
  ring

/-- The density of a closed two-form that vanishes in the vertical direction does not depend on the
height. -/
theorem fderiv_density_eq_zero {σ : Space → Space [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ContDiff ℝ ∞ σ)
    {y : Space} (hd : extDeriv σ y = 0)
    (h : ∀ᶠ z in 𝓝 y, ∀ v, σ z ![EuclideanSpace.single 2 1, v] = 0) :
    fderiv ℝ (fun z => σ z ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) y
      (EuclideanSpace.single 2 1) = 0 := by
  have h1 := hσ.differentiable (by simp) y
  have h2 := extDeriv_apply h1
    ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have h3 (v : Space) : fderiv ℝ (fun z => σ z ![EuclideanSpace.single 2 1, v]) y = 0 := by
    have h4 : (fun z => σ z ![EuclideanSpace.single 2 1, v]) =ᶠ[𝓝 y] fun _ => 0 :=
      h.mono fun z hz => hz v
    rw [h4.fderiv_eq, fderiv_fun_const]
    rfl
  have h4 : Fin.removeNth (0 : Fin 3) ![(EuclideanSpace.single 2 1 : Space),
      EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] =
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
    funext j
    fin_cases j <;> rfl
  have h5 : Fin.removeNth (1 : Fin 3) ![(EuclideanSpace.single 2 1 : Space),
      EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] =
        ![EuclideanSpace.single 2 1, EuclideanSpace.single 1 1] := by
    funext j
    fin_cases j <;> rfl
  have h6 : Fin.removeNth (2 : Fin 3) ![(EuclideanSpace.single 2 1 : Space),
      EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] =
        ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hd, Fin.sum_univ_three, h4, h5, h6, h3, h3] at h2
  simpa using h2.symm

end FurtherProofs.TautFoliation

end
