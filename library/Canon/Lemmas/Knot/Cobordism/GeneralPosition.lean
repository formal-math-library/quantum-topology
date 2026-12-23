/-
Links of `ℝ³` in general position with respect to the vertical projection.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.WitnessTools
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Links in general position

A link of `ℝ³` is in general position, with respect to the vertical projection, when its
projection is a plane diagram: `Diagram.exists_isProjectionOf_iff` says that this holds exactly
when the projected curves have nowhere vanishing velocity, cross one another transversally at
their double points, and have no triple point.  The overcrossings are then read off the third
coordinate of the link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

open Witness

variable {n : ℕ}

/-- Two points of `ℝ³` with the same vertical projection and the same height are equal. -/
theorem eq_of_vertProj_eq {p q : EuclideanSpace ℝ (Fin 3)} (h : vertProj p = vertProj q)
    (h2 : p 2 = q 2) : p = q := by
  have h0 : p 0 = q 0 := by
    simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : p 1 = q 1 := by
    simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The vertical projection of a smooth curve of `ℝ³` is a smooth curve of the plane. -/
theorem contDiff_vertProj_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => vertProj (γ t) := by
  rw [contDiff_euclidean] at h ⊢
  intro k
  fin_cases k
  · simpa [vertProj] using h 0
  · simpa [vertProj] using h 1

/-- A link `L` of `ℝ³` whose components project vertically to the plane curves `c` is in general
position, that is some plane diagram is its vertical projection, exactly when the curves `c` have
nowhere vanishing velocity, are transversal to one another at their double points, and have no
triple point. -/
theorem exists_isProjectionOf_iff
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ∀ i t, vertProj (L i t) = c i t) :
    (∃ D : PlaneDiagram n, D.IsProjectionOf L) ↔
      (∀ i t, deriv (c i) t ≠ 0) ∧
        (∀ i j s t, c i s = c j t → ¬ SameParam i j s t →
          planeDet (deriv (c i) s) (deriv (c j) t) ≠ 0) ∧
        ∀ i j k s t u, c i s = c j t → c j t = c k u →
          SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  constructor
  · rintro ⟨D, hD⟩
    have e : c = fun i => D i := funext fun i => funext fun t => ((hD.1 i t).trans (hc i t)).symm
    subst e
    exact ⟨fun i t => D.deriv_ne_zero i t, fun i j s t h ne => D.planeDet_deriv_ne_zero h ne,
      fun i j k s t u h h' => D.no_triple h h'⟩
  · rintro ⟨hd, ht, h3⟩
    have e : c = fun i t => vertProj (L i t) := funext fun i => funext fun t => (hc i t).symm
    have hcd : ∀ i, ContDiff ℝ ∞ (c i) := fun i => by
      rw [e]
      exact contDiff_vertProj_comp (L.contDiff i)
    have hper : ∀ i, Function.Periodic (c i) (2 * Real.pi) := fun i t => by
      rw [← hc, ← hc, L.periodic i t]
    have hhp : ∀ i, Function.Periodic (fun t => L i t 2) (2 * Real.pi) := fun i t => by
      show L i (t + 2 * Real.pi) 2 = L i t 2
      rw [L.periodic i t]
    have hh : ∀ i j s t, c i s = c j t → ¬ SameParam i j s t → L i s 2 ≠ L j t 2 :=
      fun i j s t h ne h2 => ne (L.injective (eq_of_vertProj_eq (by rw [hc, hc, h]) h2))
    refine ⟨ofHeight c (fun i t => L i t 2) hcd hper hd ht h3 hhp hh, fun i t => (hc i t).symm,
      fun i j s t h ne => ?_⟩
    exact ofHeight_isOver_iff_lt c (fun i t => L i t 2) hcd hper hd ht h3 hhp hh h ne

end Diagram
