/-
Membership in the horizontal root system of a Coxeter element.
-/
import Canon.Lemmas.Coxeter.Deligne.RootSign
import Canon.Published3.Coxeter.HorizontalRoot

/-!
# The roots of the horizontal reflections

A reflection of a Coxeter group acts on the Euclidean space of an affine group in the direction of a
horizontal root exactly when its root in the canonical representation is orthogonal to the direction
of the Coxeter axis.

## Main result

* `Published3.Coxeter.mem_rootsAlong_horizontalRootSystem`
-/

namespace Published3.Coxeter

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- The form of a Coxeter matrix is symmetric. -/
theorem bilinearForm_swap (u v : B → ℝ) : bilinearForm M u v = bilinearForm M v u := by
  rw [bilinearForm, Matrix.toBilin'_apply, Matrix.toBilin'_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, M.geometricCartanMatrix_comm, smul_eq_mul]
  ring

/-- A root of the canonical representation is the root of a horizontal reflection exactly when it is
orthogonal to the direction of the axis. -/
theorem mem_rootsAlong_horizontalRootSystem {w : M.Group} {α : B → ℝ} :
    α ∈ rootsAlong M (horizontalRootSystem M w) ↔
      α ∈ rootSystem M ∧ ∀ v ∈ axisDirection M w, bilinearForm M v α = 0 := by
  simp only [bilinearForm_swap M _ α]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨α, h.1, rfl⟩, h.2⟩⟩

end Published3.Coxeter
