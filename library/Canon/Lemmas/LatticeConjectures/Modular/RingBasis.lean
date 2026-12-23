/-
Bases of the operators on an edge given by orthogonal families.
-/
import Canon.Lemmas.LatticeConjectures.Modular.Rigid
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Change of basis on an edge

A collection of as many families `R σ` of vectors as there are basis vectors, orthogonal for a
weighted pairing, is as good a basis for sums of products. For morphisms out of a simple object
the pairing is that of adjoints.

## Main results

* `LatticeConjectures.Modular.sum_mul_eq_sum_mul_of_orthogonal`: the change of basis.
* `LatticeConjectures.Modular.comp_adjointHom_apply_gen`: the pairing of morphisms.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures.Modular

/-- A pairing of two vectors, computed in an orthogonal system with as many vectors as
coordinates. -/
theorem sum_mul_eq_sum_mul_of_orthogonal {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (hcard : Fintype.card σ = Fintype.card α) (U : σ → α → ℂ) (N : σ → ℂ) (hN : ∀ s, N s ≠ 0)
    (horth : ∀ s t, ∑ x, U s x * star (U t x) = if s = t then N s else 0) (f g : α → ℂ) :
    ∑ x, f x * g x = ∑ s, (N s)⁻¹ * (∑ x, star (U s x) * f x) * ∑ x, U s x * g x := by
  classical
  let A : Matrix σ α ℂ := Matrix.of fun s x => (N s)⁻¹ * U s x
  let C : Matrix α σ ℂ := Matrix.of fun x s => star (U s x)
  have h1 : A * C = 1 := by
    ext s t
    simp only [A, C, Matrix.mul_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, horth,
      Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hN s)
    · exact mul_zero _
  have h2 : C * A = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp h1
  have h3 : ∑ x, f x * g x = ∑ x, ∑ y, (C * A) x y * (f x * g y) := by
    simp [h2, Matrix.one_apply]
  rw [h3]
  simp only [A, C, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => by ring

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The scalar of a morphism out of a simple object followed by an adjoint is the pairing of
their entries. -/
theorem comp_adjointHom_apply_gen {X : T.Obj} {a : M} (R R' : simpleObj T a ⟶ X) :
    (R ≫ adjointHom R') a (gen T a) (gen T a) =
      ∑ x : X.carrier a, R a (gen T a) x * star (R' a (gen T a) x) :=
  Matrix.mul_apply

end LatticeConjectures.Modular
