/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PlaneSymmetryCode
import Canon.Lemmas.Khovanov.SpectrumRelabel
import Canon.Lemmas.LinkPoly.JonesPeriodic

/-!
# The Jones polynomial of a periodic plane diagram

A plane diagram with a symmetry of prime order `p` that moves every point of the diagram has a
code with a relabelling of order `p` without fixed crossings, so its Jones polynomial is congruent
to its inversion modulo `(p, t ^ p - 1)`.

## Main results

* `Diagram.PD.IsMarking.exists_periodic_relabelling`: the relabelling of order `p`.
* `LinkPoly.jones_sub_invert_mem_of_symmetry`: the congruence for a periodic plane diagram.
-/

open LaurentPolynomial

namespace Diagram.PD.IsMarking

variable {k p : ℕ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {π : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} {D : PlaneDiagram k} {P : PD}
  {o : P.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- A symmetry of order `p` that moves every point of the diagram gives a relabelling of the code
of order `p` that moves every crossing and keeps the directions. -/
theorem exists_periodic_relabelling (h : P.IsMarking o D comp par)
    (hD : ∀ i t, R (D i t) = D (π i) (φ i t))
    (hR : ∀ u v, 0 < planeDet (R u) (R v) ↔ 0 < planeDet u v)
    (hover : ∀ i t, D.IsOver (π i) (φ i t) ↔ D.IsOver i t)
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (hRp : (⇑R)^[p] = id) (hfix : ∀ i t, R (D i t) ≠ D i t) :
    ∃ (e : Equiv.Perm P.Crossing) (r : P.Crossing → ZMod 4), P.IsIsoVia P e r ∧
      (∀ c i, o.out (e c, i + r c) = o.out (c, i)) ∧ e ^ p = 1 ∧ (∀ c, e c ≠ c) ∧
      ∀ c, R (D (comp (e c, 0)) (par (e c, 0))) = D (comp (c, 0)) (par (c, 0)) := by
  obtain ⟨e, r, he, ho, hpt⟩ := h.exists_relabelling_map hD hR hover hφ hpos hper
  have hiter : ∀ (m : ℕ) c, R^[m] (D (comp ((e ^ m : Equiv.Perm P.Crossing) c, 0))
      (par ((e ^ m : Equiv.Perm P.Crossing) c, 0))) = D (comp (c, 0)) (par (c, 0)) := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ', Function.comp_apply, pow_succ, Equiv.Perm.mul_apply, ih, hpt]
  refine ⟨e, r, he, ho, Equiv.ext fun c => ?_, fun c hc => ?_, hpt⟩
  · have h1 := hiter p c
    rw [hRp, id_eq] at h1
    exact h.2.2.2.2.1.injOn (Set.mem_univ _) (Set.mem_univ c) h1
  · have h1 := hpt c
    rw [hc] at h1
    exact hfix _ _ h1

end Diagram.PD.IsMarking

namespace LinkPoly

open Diagram

/-- **The congruence for a periodic plane diagram.**  If a plane diagram has a symmetry of prime
order `p` that moves all its points, the Jones polynomial `V` of its code satisfies
`V (t) - V (t⁻¹) ∈ (p, t ^ p - 1)`. -/
theorem jones_sub_invert_mem_of_symmetry {k p : ℕ} [Fact p.Prime]
    {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {π : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} {D : PlaneDiagram k} {P : PD}
    {o : P.Orientation} (hP : P.Presents o D) (hD : ∀ i t, R (D i t) = D (π i) (φ i t))
    (hR : ∀ u v, 0 < planeDet (R u) (R v) ↔ 0 < planeDet u v)
    (hover : ∀ i t, D.IsOver (π i) (φ i t) ↔ D.IsOver i t)
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (hRp : (⇑R)^[p] = id) (hfix : ∀ i t, R (D i t) ≠ D i t) :
    jones P o - invert (jones P o) ∈ Ideal.span {(p : ℤ[T;T⁻¹]), T (2 * p : ℤ) - 1} := by
  obtain ⟨comp, par, h⟩ := hP
  obtain ⟨e, r, he, ho, hep, hfree, -⟩ :=
    h.exists_periodic_relabelling hD hR hover hφ hpos hper hRp hfix
  exact jones_sub_invert_mem_of_perm P o e hep hfree (he.sign_eq ho) he.numCircles_eq

end LinkPoly
