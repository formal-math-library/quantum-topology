/-
Homomorphisms from the classes of maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws

/-!
# Homomorphisms from the classes of maps to the circle

A homomorphism takes the same value on two maps to the circle with one fibre over `1` that agree
next to it.

## Main results

* `FurtherProofs.InstantonKnot.IsAdditive.congr`
* `FurtherProofs.InstantonKnot.IsAdditive.pow`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E E' : N → ℂ}
  {A : Type*} [AddCommGroup A] {K : (N → ℂ) → A}

namespace IsAdditive

/-- A homomorphism takes the same value on maps with one fibre over `1` that agree next to it. -/
theorem congr (hK : IsAdditive K) (h : IsCircleMap E) (h' : IsCircleMap E')
    (h1 : ∀ x, E' x = 1 → E x = 1) (h2 : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) : K E' = K E := by
  obtain ⟨f, hf, he⟩ := h.exists_eq_mul_exp h' h1 h2
  rw [show E' = fun x => E x * Complex.exp (f x * I) from funext he, hK.mul h (.exp hf), hK.exp hf,
    add_zero]

theorem one (hK : IsAdditive K) : K (fun _ => 1) = 0 := by
  have := hK.exp (f := fun _ => 0) contMDiff_const
  simpa using this

theorem pow (hK : IsAdditive K) (h : IsCircleMap E) (n : ℕ) : K (fun x => E x ^ n) = n • K E := by
  induction n with
  | zero => simpa using hK.one
  | succ n ih =>
    simp only [pow_succ]
    rw [hK.mul (h.pow n) h, ih, succ_nsmul]

end IsAdditive

/-- The fibre of an odd map is connected. -/
theorem _root_.FurtherProofs.PropertyP.IsOddFibre.isConnectedFibre {a b : N → ℂ}
    (h : IsOddFibre a b E) : IsConnectedFibre E :=
  ⟨⟨h.contMDiff, h.norm_eq_one⟩, h.mfderiv_ne_zero, h.isConnected, h.hasDualCurves⟩

end FurtherProofs.InstantonKnot
