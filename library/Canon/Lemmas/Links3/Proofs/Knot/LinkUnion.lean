import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.LinkUnion
import Canon.Published3.Knot.LinkUnion

/-!
# The union of two links: two versions that agree

Some proofs in the library form the union of two links of a normed space, all of whose components
are disjoint. The official union is defined for disjoint links of any manifold.

## Main results

* `Published3.Links.LinkUnion.append_eq_linkUnion`: in a normed space the two unions are equal.
-/

open scoped Manifold ContDiff

namespace Published3.Links.LinkUnion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}

/-- Two links are disjoint when no component of the first meets a component of the second. -/
theorem disjoint_carrier_iff (L : Knot.Link 𝓘(ℝ, F) F m) (L' : Knot.Link 𝓘(ℝ, F) F n) :
    Disjoint L.carrier L'.carrier ↔ ∀ i j s t, L i s ≠ L' j t := by
  rw [Set.disjoint_left]
  constructor
  · exact fun h i j s t e => h (Set.mem_iUnion.2 ⟨i, s, rfl⟩) (e ▸ Set.mem_iUnion.2 ⟨j, t, rfl⟩)
  · rintro h _ hx hx'
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, t, e⟩ := Set.mem_iUnion.1 hx'
    exact h i j s t e.symm

/-- **The union of two links** of a normed space is the same in both versions. -/
theorem append_eq_linkUnion (L : Knot.Link 𝓘(ℝ, F) F m) (L' : Knot.Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L i s ≠ L' j t) :
    FurtherProofs.RationalSurgery.Knot.Link.append L L' h =
      linkUnion L L' ((disjoint_carrier_iff L L').2 h) := by
  refine Knot.Link.ext fun k t => ?_
  change FurtherProofs.RationalSurgery.Knot.Link.append L L' h k t = Fin.append L L' k t
  induction k using Fin.addCases with
  | left i => rw [FurtherProofs.RationalSurgery.Knot.Link.append_castAdd, Fin.append_left]
  | right j => rw [FurtherProofs.RationalSurgery.Knot.Link.append_natAdd, Fin.append_right]

end Published3.Links.LinkUnion
