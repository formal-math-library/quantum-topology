import Canon.Lemmas.Hyperbolic.VisualSphere.Basic
import Canon.LinearAlgebra.BilinearForm.Minkowski
import Canon.Published2.LorentzModel.Hyperboloid

/-!
# Isometries of hyperbolic 3-space are Lorentz transformations

The hyperboloid model and the form of Minkowski space are compared with those of the lemmas on
hyperbolic space, and every isometry is shown to extend to exactly one linear isometry of Minkowski
space.
-/

open Hyperbolic UpperHalfSpace

namespace Published2.LorentzModel

/-- The point of the hyperboloid in terms of the map of the lemmas on hyperbolic space. -/
theorem hyperboloidPoint_eq (p : Hyperbolic.UpperHalfSpace) :
    hyperboloidPoint p = toHyperboloid p := by
  rw [hyperboloidPoint, toHyperboloid, add_comm 1]

/-- The form of Minkowski space in terms of the Lorentz product of the lemmas on hyperbolic
space. -/
theorem form_eq (x y : Fin 4 → ℝ) : MinkowskiSpace.form 4 x y = -lorentz x y := by
  simp only [MinkowskiSpace.form, Matrix.toBilin'_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
    lorentz_apply]
  simp
  ring

/-- Every isometry of hyperbolic 3-space is the restriction of exactly one linear isometry of
Minkowski space. -/
theorem existsUnique_lorentz (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    ∃! A : MinkowskiSpace.orthogonalGroup 4,
      ∀ p, A.1 (hyperboloidPoint p) = hyperboloidPoint (g p) := by
  simp only [hyperboloidPoint_eq]
  refine ⟨⟨lorentzMap g, fun v w => ?_⟩, lorentzMap_toHyperboloid g, fun A hA => ?_⟩
  · rw [form_eq, form_eq, lorentz_lorentzMap]
  · exact Subtype.ext (LinearEquiv.ext fun v =>
      (lorentzMap_eq_of_forall (T := A.1.toLinearMap) hA v).symm)

end Published2.LorentzModel
