import Canon.Frobenius.OpenClosed.BoundaryTheory
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The Cardy condition as a trace

In a theory with boundary conditions `a` and `b`, take an endomorphism `ψ` of `a` and an
endomorphism `χ` of `b`.  The Cardy condition says that `ψ`, transported to `b` through the closed
states and composed with `χ`, has as its boundary trace the trace of the operator
`φ ↦ ψ ≫ φ ≫ χ` on the open states from `a` to `b`.

## Main definition

* `Published3.BoundaryTheory.sandwich ψ χ`: the operator `φ ↦ ψ ≫ φ ≫ χ`.

## Main statements

* `Published3.BoundaryTheory.sum_boundaryTrace`: the trace of this operator in dual bases.
* `Published3.BoundaryTheory.boundaryTrace_toEnd_adjoint`: the Cardy condition.
-/

open CategoryTheory Module OpenClosed

universe u v u₁ w

namespace Published3.BoundaryTheory

variable {k : Type u₁} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]

/-- The map `φ ↦ ψ ≫ φ ≫ χ` on the open states from `a` to `b`. -/
def sandwich {a b : B} (ψ : a ⟶ a) (χ : b ⟶ b) : (a ⟶ b) →ₗ[k] (a ⟶ b) :=
  Linear.leftComp k b ψ ∘ₗ Linear.rightComp k a χ

/-- In dual bases of the open states from `a` to `b` and from `b` to `a` the operator
`φ ↦ ψ ≫ φ ≫ χ` has the trace `∑ μ, θ (e' μ ≫ ψ ≫ e μ ≫ χ)`. -/
theorem sum_boundaryTrace {a b : B} (θ : (b ⟶ b) →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k (a ⟶ b))
    (e' : Fin n → (b ⟶ a)) (h : ∀ μ ν, θ (e' ν ≫ e μ) = if μ = ν then 1 else 0) (ψ : a ⟶ a)
    (χ : b ⟶ b) :
    θ ((∑ μ, e' μ ≫ ψ ≫ e μ) ≫ χ) = LinearMap.trace k (a ⟶ b) (sandwich ψ χ) := by
  have hr (x : a ⟶ b) (j : Fin n) : e.repr x j = θ (e' j ≫ x) := by
    have : e.coord j = θ ∘ₗ Linear.leftComp k b (e' j) := e.ext fun i => by
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      exact (h i j).symm
    exact LinearMap.congr_fun this x
  rw [LinearMap.trace_eq_matrix_trace k e, Matrix.trace, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hr]
  simp [sandwich, Linear.leftComp, Linear.rightComp]

variable {C : CommFrobeniusAlgebra.{u₁, w} k} (T : BoundaryTheory C B)

/-- The **Cardy condition** as a trace: for `ψ : a ⟶ a` and `χ : b ⟶ b`, the image of `ψ` among the
endomorphisms of `b`, composed with `χ`, has the trace of `φ ↦ ψ ≫ φ ≫ χ` as its boundary trace. -/
theorem boundaryTrace_toEnd_adjoint {a b : B} (ψ : a ⟶ a) (χ : b ⟶ b) :
    T.boundaryTrace b (T.toEnd b (T.adjoint a ψ) ≫ χ) =
      LinearMap.trace k (a ⟶ b) (sandwich ψ χ) := by
  have := T.finite a b
  have := T.finite b a
  let p : (b ⟶ a) →ₗ[k] (a ⟶ b) →ₗ[k] k := (Linear.comp b a b).compr₂ (T.boundaryTrace b)
  have : p.IsPerfPair := .of_injective
    ((injective_iff_map_eq_zero p).2 fun φ h =>
      T.nondegenerate b a φ fun x => LinearMap.congr_fun h x)
    ((injective_iff_map_eq_zero p.flip).2 fun x h => T.nondegenerate a b x fun φ =>
      (T.boundaryTrace_comm a b x φ).trans (LinearMap.congr_fun h φ))
  let e := finBasis k (a ⟶ b)
  let e' := e.dualBasis.map p.toPerfPair.symm
  have h (μ ν) : T.boundaryTrace b (e' ν ≫ e μ) = if μ = ν then 1 else 0 := by
    have := LinearMap.congr_fun (p.apply_symm_toPerfPair_self (e.dualBasis ν)) (e μ)
    rw [e.dualBasis_apply_self] at this
    exact this
  rw [← T.cardy a b _ e e' h, sum_boundaryTrace _ e _ h]

end Published3.BoundaryTheory
