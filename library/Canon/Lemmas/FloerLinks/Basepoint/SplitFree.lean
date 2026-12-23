/-
The Khovanov module of a split link is free over the algebra of two points.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.FloerLinks.Basepoint.PartRelabel
import Canon.Lemmas.Khovanov.Basepoint.Invariance
import Canon.Lemmas.Knot.Menasco.SplitColourings

/-!
# A split link has a free module of two points

A split link has a diagram whose components fall into two groups that do not cross each other.
Colouring the arcs by the groups makes the Khovanov module of a point in each group free over the
algebra of two points, and the module does not depend on the diagram.  This is the easy direction
of the theorem of Lipshitz and Sarkar on split links.

## Main results

* `FloerLinks.Basepoint.exists_sideColouring_of_separated`: the colouring by the groups.
* `FloerLinks.Basepoint.exists_free_basepointModule_of_isSplitLink`: the freeness.
-/

open scoped Manifold
open Metric

namespace FloerLinks.Basepoint

open KhovanovB Diagram Diagram.PD

/-- In a diagram whose curves fall into two groups that do not meet, colouring every arc by the
group of its component gives one colour at every crossing. -/
theorem exists_sideColouring_of_separated {n : ℕ} {P : PD} {o : P.Orientation}
    {E : PlaneDiagram n} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hm : P.IsMarking o E comp par) (e : P.Component ≃ Fin n)
    (he : ∀ d, e (P.componentOf d) = comp d) (S : Set (Fin n))
    (hsep : ∀ i ∈ S, ∀ j ∉ S, ∀ s t, E i s ≠ E j t) :
    ∃ side : P.Edge → Bool, IsSideColouring P side ∧
      ∀ a, (side a = true ↔ e (P.edgeComponent a) ∈ S) := by
  classical
  refine ⟨fun a => decide (e (P.edgeComponent a) ∈ S), fun c u => ?_, fun a => decide_eq_true_iff⟩
  refine decide_eq_decide.2 ?_
  show e (P.componentOf (c, u)) ∈ S ↔ e (P.componentOf (c, 0)) ∈ S
  rw [he, he]
  have hmeet : E (comp (c, u)) (par (c, u)) = E (comp (c, 0)) (par (c, 0)) := by
    rw [hm.apply_dart_eq (c, u), hm.apply_dart_eq (c, 0)]
  by_cases h : comp (c, u) ∈ S <;> by_cases h' : comp (c, 0) ∈ S
  · exact iff_of_true h h'
  · exact absurd hmeet (hsep _ h _ h' _ _)
  · exact absurd hmeet.symm (hsep _ h' _ h _ _)
  · exact iff_of_false h h'

/-- **The Khovanov module of a split link is free over two points.**  If a link of the sphere is
isotopic to a split link of `ℝ³`, then for every numbered diagram with a point on each component
there are two components whose points act freely on Khovanov homology, in characteristic two. -/
theorem exists_free_basepointModule_of_isSplitLink (K : Type) [Field K] [CharP K 2] {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hiso : L.IsotopicB L₀.toSphere) (hsplit : L₀.IsSplitLink)
    {D : PD} {o : D.Orientation} {e : D.Component ≃ Fin n} {p : Fin n → D.Edge}
    (hD : D.IsNumberedDiagramOfSphere o L e) (hp : IsBasepointFamily D e p) :
    ∃ i j : Fin n, i ≠ j ∧
      letI := basepointModule K D ![p i, p j]
      Module.Free (BasepointAlgebra K (Fin 2)) (TotalHomology K D) := by
  obtain ⟨E, S, hE, hS, hS', hsep⟩ := hsplit.exists_separated_diagram
  obtain ⟨P, oP, comp, par, hm⟩ := exists_presents E
  obtain ⟨e', he'⟩ := hm.exists_componentEquiv
  obtain ⟨side, hside, hmem⟩ := exists_sideColouring_of_separated hm e' he' S hsep
  have hP : P.IsNumberedDiagramOfSphere oP L e' := ⟨L₀, E, comp, par, hiso, hE, hm, he'⟩
  obtain ⟨p', hp'⟩ := exists_isBasepointFamily e'
  obtain ⟨j, hj⟩ := hS
  obtain ⟨i, hi⟩ := hS'
  refine ⟨i, j, fun h => hi (h ▸ hj), ?_⟩
  have h0 : side (![p' i, p' j] 0) = false := by
    rw [← Bool.not_eq_true, hmem]
    exact fun h => hi (hp' i ▸ h)
  have h1 : side (![p' i, p' j] 1) = true := (hmem _).2 ((hp' j).symm ▸ hj)
  let := basepointModule K P ![p' i, p' j]
  let := basepointModule K D ![p i, p j]
  have : Module.Free (BasepointAlgebra K (Fin 2)) (TotalHomology K P) :=
    free_basepointModule_of_sides K hside _ h0 h1
  obtain ⟨Φ⟩ := nonempty_basepointModule_linearEquiv (R := K) hP hD ![p' i, p' j] ![p i, p j]
    fun k => by fin_cases k <;> simp [hp i, hp j, hp' i, hp' j]
  exact Module.Free.of_equiv Φ

end FloerLinks.Basepoint
