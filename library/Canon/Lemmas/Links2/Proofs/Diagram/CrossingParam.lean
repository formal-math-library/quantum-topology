import Canon.Lemmas.Diagram.ParallelFamily

/-!
# The parameters of the crossings of a plane diagram

The proofs on parallels of plane diagrams work with the pairs of parameters at which the curves of a
diagram pass through a crossing.  The official crossings are the points of the plane through which
the curves pass twice.  The points over such pairs are the crossings, and over each crossing there
is one such pair, up to the period and the order.

## Main results

* `Published2.Links.Diagram.mem_crossings_iff`: the points over the pairs are the crossings.
* `Published2.Links.Diagram.sameParam_or_sameParam`: a crossing has only one pair.
-/

open Diagram

namespace Published2.Links.Diagram

variable {n : ℕ} (D : PlaneDiagram n)

/-- **Crossings and their parameters**: for every plane diagram, a point of the plane is a crossing
exactly when it lies over a pair of parameters of a crossing. -/
theorem mem_crossings_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ D.crossings ↔ ∃ i j a b, D.IsCrossingParam i j a b ∧ D i a = p :=
  ⟨fun ⟨i, j, a, b, ha, hb, h⟩ => ⟨i, j, a, b, ⟨ha.trans hb.symm, h⟩, ha⟩,
    fun ⟨i, j, a, b, ⟨hab, h⟩, ha⟩ => ⟨i, j, a, b, ha, hab.symm.trans ha, h⟩⟩

/-- A branch passes through a crossing exactly when its parameter has a second one with which it
forms the pair of parameters of a crossing. -/
theorem apply_mem_crossings_iff (i : Fin n) (a : ℝ) :
    D i a ∈ D.crossings ↔ ∃ j b, D.IsCrossingParam i j a b := by
  refine ⟨?_, fun ⟨j, b, h⟩ => (mem_crossings_iff D _).2 ⟨i, j, a, b, h, rfl⟩⟩
  rintro ⟨j, k, b, c, hb, hc, h⟩
  by_cases hj : SameParam i j a b
  · exact ⟨k, c, hc.symm, fun hk => h (hj.symm.trans hk)⟩
  · exact ⟨j, b, hb.symm, hj⟩

variable {D}

/-- Over a crossing there are no parameters but those of its pair, up to the period. -/
theorem sameParam_or_sameParam {i j k : Fin n} {a b c : ℝ} (h : D.IsCrossingParam i j a b)
    (hc : D k c = D i a) : SameParam k i c a ∨ SameParam k j c b := by
  rcases D.no_triple hc h.1 with h1 | h1 | h1
  exacts [.inl h1, absurd h1 h.2, .inr h1]

end Published2.Links.Diagram
