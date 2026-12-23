/-
The canonical symplectic form of the cotangent bundle of a complex vector space.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.SymplecticSubmanifold

/-!
# The canonical symplectic form of the cotangent bundle

## Main definitions

* `FurtherTheory.LagrangianFloer.Cotangent.form n`: the canonical symplectic form of `T*ℂⁿ`.

## Main results

* `FurtherTheory.LagrangianFloer.isHolomorphicSymplecticForm_const`: constant symplectic forms.
* `FurtherTheory.LagrangianFloer.Cotangent.isHolomorphicSymplecticForm_form`
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The constant field of forms on a vector space. -/
def constForm (s : E [⋀^Fin 2]→L[ℂ] ℂ) (x : E) : TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ := s

/-- A nondegenerate alternating form of degree two on a complex vector space is a holomorphic
symplectic form. -/
theorem isHolomorphicSymplecticForm_const {s : E [⋀^Fin 2]→L[ℂ] ℂ}
    (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) : IsHolomorphicSymplecticForm (constForm s) := by
  have e : ∀ x₀ : E, twoFormInChart x₀ (constForm s) = fun _ => s := fun x₀ => by
    funext z
    ext v
    simp [twoFormInChart, chartAt_self_eq, constForm]
  refine ⟨⟨fun x₀ => ?_, fun _ => hs⟩, fun x => ?_⟩
  · rw [e]
    exact contDiffOn_const
  · rw [e]
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

namespace Cotangent

variable {n : ℕ}

/-- The canonical symplectic form of `T*ℂⁿ` as a bilinear form. -/
def bilin (n : ℕ) : LinearMap.BilinForm ℂ ((Fin n → ℂ) × (Fin n → ℂ)) :=
  LinearMap.mk₂ ℂ (fun a b => ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i))
    (fun a a' b => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun c a b => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun a b b' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun c a b => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)

/-- The value of the canonical symplectic form. -/
theorem bilin_apply (a b : (Fin n → ℂ) × (Fin n → ℂ)) :
    bilin n a b = ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i) := rfl

/-- The canonical symplectic form is alternating. -/
theorem bilin_isAlt : (bilin n).IsAlt := fun a => by
  simp [bilin_apply]

/-- The canonical symplectic form of `T*ℂⁿ`. -/
def form (n : ℕ) : (x : (Fin n → ℂ) × (Fin n → ℂ)) →
    TangentSpace 𝓘(ℂ, (Fin n → ℂ) × (Fin n → ℂ)) x [⋀^Fin 2]→L[ℂ] ℂ :=
  constForm (SkeinFloer.alternatingForm (bilin n) bilin_isAlt)

/-- The canonical symplectic form is nondegenerate. -/
theorem eq_zero_of_bilin {v : (Fin n → ℂ) × (Fin n → ℂ)} (h : ∀ w, bilin n v w = 0) : v = 0 := by
  simp only [bilin_apply] at h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [Pi.single_apply] using h (0, Pi.single i 1)
  · simpa [Pi.single_apply] using h (Pi.single i 1, 0)

/-- The canonical symplectic form is holomorphic, closed and nondegenerate. -/
theorem isHolomorphicSymplecticForm_form : IsHolomorphicSymplecticForm (form n) :=
  isHolomorphicSymplecticForm_const fun _ h => eq_zero_of_bilin h

end Cotangent

end FurtherTheory.LagrangianFloer

end
