/-
The parts of a diagram at the clusters of a pattern.
-/
import Canon.Lemmas.Jacobi.Ring.Pattern.LapChart
import Canon.Lemmas.Jacobi.Ring.SumParts
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The parts at the clusters

A cluster with laps is a piece once its trivalent vertices are numbered, and the lone vertices are
a diagram of one line once they are, its legs in the order of given parameters.

## Main definitions

* `Jacobi.ThinRing.IsClusterPiece`: a placed piece is a cluster.
* `Jacobi.ThinRing.PlacedRest`, `Jacobi.ThinRing.IsLoneRest`: the same for the lone vertices.

## Main results

* `Jacobi.ThinRing.ncard_lists`: lists with prescribed keys.

This file contains lemmas and auxiliary definitions only.
-/

open Set

noncomputable section

namespace Jacobi.ThinRing

open Strands

/-- The lists with a given list of keys and entries admissible for their keys: as many as
products of choices. -/
theorem ncard_lists {α β : Type*} (key : β → α) (good : α → Set β)
    (hkey : ∀ a, ∀ x ∈ good a, key x = a) (hfin : ∀ a, (good a).Finite) : ∀ L : List α,
    {l : List β | l.map key = L ∧ ∀ x ∈ l, x ∈ good (key x)}.Finite ∧
      {l : List β | l.map key = L ∧ ∀ x ∈ l, x ∈ good (key x)}.ncard =
        (L.map fun a => (good a).ncard).prod
  | [] => by
    have e : {l : List β | l.map key = [] ∧ ∀ x ∈ l, x ∈ good (key x)} = {[]} := by
      ext l
      simp only [List.map_eq_nil_iff, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun x hx => absurd (h ▸ hx) List.not_mem_nil⟩⟩
    rw [e]
    simp
  | a :: L => by
    obtain ⟨hf, hc⟩ := ncard_lists key good hkey hfin L
    set S := {l : List β | l.map key = L ∧ ∀ x ∈ l, x ∈ good (key x)}
    have e : {l : List β | l.map key = a :: L ∧ ∀ x ∈ l, x ∈ good (key x)} =
        (fun p : β × List β => p.1 :: p.2) '' (good a ×ˢ S) := by
      ext l
      simp only [mem_ofPred_eq, mem_image, mem_prod, S, Prod.exists]
      constructor
      · rintro ⟨h, hall⟩
        obtain ⟨x, l', rfl, hx, hl'⟩ := List.map_eq_cons_iff.1 h
        rw [List.forall_mem_cons] at hall
        exact ⟨x, l', ⟨hx ▸ hall.1, hl', hall.2⟩, rfl⟩
      · rintro ⟨x, l', ⟨hx, hl', hall⟩, rfl⟩
        rw [List.map_cons, hkey a x hx, hl', List.forall_mem_cons]
        exact ⟨rfl, (hkey a x hx).symm ▸ hx, hall⟩
    have hinj : Function.Injective fun p : β × List β => p.1 :: p.2 := fun p q h =>
      Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    rw [e]
    refine ⟨((hfin a).prod hf).image _, ?_⟩
    rw [ncard_image_of_injective _ hinj, ncard_prod, hc, List.map_cons, List.prod_cons]

variable {R : RingData} {t s : ℕ} (P : Pattern t s R.laps) (col : Fin s → Fin R.laps)
  (D : Diagram (Fin t) (Fin s))

/-- A placed piece is the cluster of the leg `a` with the laps, its legs in their order. -/
structure IsClusterPiece (a : Fin s) (p : PlacedPiece R.laps t s) : Prop where
  root : p.leg 0 = a
  strictMono_leg : StrictMono p.leg
  injective_vertex : Function.Injective p.vertex
  mem_leg : ∀ l, P.anchor (Sum.inr l) = Sum.inr a ↔ l ∈ range p.leg
  mem_vertex : ∀ i, P.anchor (Sum.inl i) = Sum.inr a ↔ i ∈ range p.vertex
  colour : ∀ l, p.piece.col l = col (p.leg l)
  isPart : IsPart D p.piece.graph p.vertex p.leg

/-- A diagram of one line with names in a diagram for its vertices and legs. -/
structure PlacedRest (t s : ℕ) where
  /-- The number of its trivalent vertices. -/
  verts : ℕ
  /-- The number of its legs. -/
  legs : ℕ
  /-- The diagram. -/
  rest : Diagram (Fin verts) (Fin legs)
  linked : rest.IsLegLinked
  /-- The names of its trivalent vertices. -/
  vertex : Fin verts → Fin t
  /-- The names of its legs. -/
  leg : Fin legs → Fin s

/-- A placed diagram of one line is the lone vertices, its legs in the order of the parameters. -/
structure IsLoneRest (u : Fin s → ℝ) (q : PlacedRest t s) : Prop where
  strictMono_key : StrictMono (u ∘ q.leg)
  injective_vertex : Function.Injective q.vertex
  mem_leg : ∀ l, P.IsLone (Sum.inr l) ↔ l ∈ range q.leg
  mem_vertex : ∀ i, P.IsLone (Sum.inl i) ↔ i ∈ range q.vertex
  isPart : IsPart D q.rest q.vertex q.leg

end Jacobi.ThinRing

end
