/-
The sign of a one-form on a vector in the kernel of a two-form.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.CommonField

/-!
# One-forms on the kernel of a two-form

On an oriented three-manifold let a vector lie in the kernel of a two-form.  The product of a
one-form with the two-form has the sign of the one-form on this vector, if this is so for one
one-form.

## Main results

* `FurtherProofs.TautFoliation.isNonnegAt_wedgeOne`
* `FurtherProofs.TautFoliation.isPositiveAt_wedgeOne`
-/

noncomputable section

open Set Module
open GaugeAnalysis.ContactExistence (Space3 IsNonnegAt IsPositiveAt frame)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {α a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {η σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {x : M} {v : Space3} {u : ℝ}

/-- Let a vector lie in the kernel of a two-form `σ`.  On a positive frame the product of a one-form
with a multiple of `σ` is a positive multiple of the value of the one-form on the vector. -/
theorem exists_pos_wedgeOne
    (h : IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) x)
    (hα : 0 < α x ![v]) (hv : ∀ w : Space3, σ x ![v, w] = 0) (hη : η x = u • σ x)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)} (hb : b.orientation = o.toFun x) :
    ∃ c > 0, Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) a η x (frame b) =
      c * (u * a x ![v]) := by
  let f : Fin 3 → Space3 := frame b
  let σ₁ : Space3 [⋀^Fin 2]→L[ℝ] ℝ := σ x
  let α₁ : Space3 [⋀^Fin 1]→L[ℝ] ℝ := α x
  let a₁ : Space3 [⋀^Fin 1]→L[ℝ] ℝ := a x
  have hvol : 0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) α₁ σ₁ f := h b hb
  have hspan : Submodule.span ℝ (range f) = ⊤ := by
    rw [show range f = range b from (finCongr _).surjective.range_comp b]
    exact b.span_eq
  have hk := eq_smul_of_wedgeOneAt_ne_zero (η := σ₁) (a := α₁) (fun h0 => by simp [h0] at hvol)
    (apply_kernelVector σ₁ hspan) hv (ne_of_gt hα)
  rw [wedgeOneAt_eq] at hvol
  refine ⟨_, div_pos hvol hα, ?_⟩
  have h1 : Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a₁ (u • σ₁) f =
      α₁ ![kernelVector f σ₁] / α₁ ![v] * (u * a₁ ![v]) := by
    rw [wedgeOneAt_eq, map_smul, ← oneSlot_apply, map_smul, hk, map_smul, oneSlot_apply,
      smul_eq_mul, smul_eq_mul, ← hk]
    ring
  refine Eq.trans ?_ h1
  exact congrArg (fun η₁ : Space3 [⋀^Fin 2]→L[ℝ] ℝ =>
    Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a₁ η₁ f) hη

/-- If the one-form is not negative on the vector, the product is not negative. -/
theorem isNonnegAt_wedgeOne
    (h : IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) x)
    (hα : 0 < α x ![v]) (hv : ∀ w : Space3, σ x ![v, w] = 0) (hη : η x = u • σ x)
    (ha : 0 ≤ u * a x ![v]) :
    IsNonnegAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) a η) x := fun b hb => by
  obtain ⟨c, hc, h1⟩ := exists_pos_wedgeOne (a := a) h hα hv hη hb
  exact h1 ▸ mul_nonneg hc.le ha

/-- If the one-form is positive on the vector, the product is positive. -/
theorem isPositiveAt_wedgeOne
    (h : IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) x)
    (hα : 0 < α x ![v]) (hv : ∀ w : Space3, σ x ![v, w] = 0) (hη : η x = u • σ x)
    (ha : 0 < u * a x ![v]) :
    IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) a η) x := fun b hb => by
  obtain ⟨c, hc, h1⟩ := exists_pos_wedgeOne (a := a) h hα hv hη hb
  exact h1 ▸ mul_pos hc ha

end FurtherProofs.TautFoliation

end
