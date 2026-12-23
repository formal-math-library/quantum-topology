/-
Flat pieces of surfaces in three-space times a line, for tests of half-plane parametrizations.
-/
import Canon.Knot.Cobordism
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Flat pieces

The horizontal plane `{(x, h) | x 2 = 0}` parametrized by `(u, v) ↦ ((u, v + k, 0), h)`, with the
constant pair of forms `(x₀, x₁)`.
-/

open scoped ContDiff

noncomputable section

namespace Knot

namespace PlanePiece

/-- The horizontal plane of height `h`. -/
def plane (h : ℝ) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | p.1 2 = 0 ∧ p.2 = h}

/-- Its parametrization, shifted by `k` in the second coordinate. -/
def param (h k : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ := (!₂[q.1, q.2 + k, 0], h)

/-- The constant pair of forms `(x₀, x₁)`. -/
def forms : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  ((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ),
    (EuclideanSpace.proj (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ))

theorem contDiff_param (h k : ℝ) : ContDiff ℝ ∞ (param h k) := by
  refine ContDiff.prodMk ?_ contDiff_const
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem injective_param (h k : ℝ) : Function.Injective (param h k) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ he
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0) he
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1) he
  simp [param] at h0 h1
  simp [h0, h1]

/-- Open sets of parameters go to relatively open subsets of the plane. -/
theorem exists_isOpen_image (h k : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen W ∧ param h k '' U = plane h ∩ W := by
  refine ⟨(fun p => (p.1 0, p.1 1 - k)) ⁻¹' U, hU.preimage (by fun_prop), ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨by simp [param], rfl⟩, by simpa [param] using hq⟩
  · rintro ⟨⟨h2, ht⟩, hp⟩
    refine ⟨_, hp, Prod.ext ?_ ht.symm⟩
    ext i
    fin_cases i <;> simp [param, h2]

theorem wedge_param (h k : ℝ) (q : ℝ × ℝ) :
    wedge forms (fderiv ℝ (param h k) q (1, 0)) (fderiv ℝ (param h k) q (0, 1)) = 1 := by
  have hd := ((contDiff_param h k).differentiable (by simp) q).hasFDerivAt
  have h0 : ∀ u, forms.1 (fderiv ℝ (param h k) q u) = u.1 := fun u => by
    have h := (forms.1.hasFDerivAt.comp q hd).unique
      (show HasFDerivAt (forms.1 ∘ param h k) (ContinuousLinearMap.fst ℝ ℝ ℝ) q from
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r => by simp [forms, param]))
    exact congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f u) h
  have h1 : ∀ u, forms.2 (fderiv ℝ (param h k) q u) = u.2 := fun u => by
    have h := (forms.2.hasFDerivAt.comp q hd).unique
      (show HasFDerivAt (forms.2 ∘ param h k) (ContinuousLinearMap.snd ℝ ℝ ℝ) q from
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add_const k).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r => by simp [forms, param]))
    exact congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f u) h
  simp [wedge, h0, h1]

end PlanePiece

end Knot
