/-
The multiplications of the line and the one-form `dx`.
-/
import Canon.Published2.DifferentialForm.Basic

/-!
# The one-form `dx` under the multiplications of the line
-/

noncomputable section

namespace Published2.FlatForm

open scoped Manifold

/-- The multiplications of the line as a representation of the group of non-zero numbers. -/
def scaling : ℝˣ →* ℝ →L[ℝ] ℝ where
  toFun a := ContinuousLinearMap.mul ℝ ℝ a
  map_one' := by
    ext
    simp
  map_mul' a b := by
    ext
    simp

/-- The derivative of a multiplication of the line. -/
theorem mfderiv_scaling (a : ℝˣ) (x : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => a • y) x = scaling a := by
  rw [mfderiv_eq_fderiv]
  exact (scaling a).fderiv

/-- The value of the one-form `dx`. -/
theorem dx_apply (x : ℝ) (v : Fin 1 → ℝ) :
    DifferentialForm.differential 𝓘(ℝ) (id : ℝ → ℝ) x v = v 0 := by
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) x (v 0) = v 0
  rw [mfderiv_id]
  rfl

/-- The pullback of the one-form `dx` under a multiplication of the line. -/
theorem pullback_dx (a : ℝˣ) (x : ℝ) (v : Fin 1 → ℝ) :
    DifferentialForm.pullback 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => a • y)
      (DifferentialForm.differential 𝓘(ℝ) (id : ℝ → ℝ)) x v = scaling a (v 0) := by
  rw [← mfderiv_scaling a x]
  exact dx_apply (a • x) fun i => mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => a • y) x (v i)

end Published2.FlatForm

end
