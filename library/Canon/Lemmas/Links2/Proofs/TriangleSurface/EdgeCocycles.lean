import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Lemmas.Links2.SimplicialCohomology.DegreeOne
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.BoundaryCycles
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryCycles

/-!
# Complexes on which every cocycle of edges is a coboundary

The proofs ask of a finite set `Q` of tetrahedra that every function modulo 2 on pairs of vertices
which is additive on each tetrahedron be a difference of a function of the vertices. This is the
vanishing of the first simplicial cohomology, with coefficients modulo 2, of the complex that `Q`
generates.

## Main results

* `Published2.Links.TriangleSurface.edgeCocyclesAreCoboundaries_iff`
* `Published2.Links.TriangleSurface.port_edgeCocyclesAreCoboundaries_iff`
-/

open Finset Published2.SimplicialCohomology

namespace Published2.Links.TriangleSurface

variable {α : Type*} [LinearOrder α]

/-- **Cocycles of edges.** For every finite set `Q` of finite sets, whose elements are totally
ordered, the condition `Canon.TriangleSurface.EdgeCocyclesAreCoboundaries` says that the complex
that `Q` generates has no first cohomology with coefficients modulo 2. -/
theorem edgeCocyclesAreCoboundaries_iff (Q : Finset (Finset α)) :
    Canon.TriangleSurface.EdgeCocyclesAreCoboundaries Q ↔
      Subsingleton (cohomology (complex Q).addSingletons (ZMod 2) (ZMod 2) 1) := by
  have two : ∀ a b : ZMod 2, b - a = a + b := by decide
  have hmem : ∀ {q s : Finset α}, q ∈ Q → s ⊆ q → s.Nonempty → s ∈ (complex Q).addSingletons :=
    fun hq hs h => .inl ⟨h, _, hq, hs⟩
  rw [SimplicialCohomology.subsingleton_cohomology_one_iff]
  constructor
  · intro h c hc
    obtain ⟨φ, hφ⟩ := h c fun q hq x hx y hy z hz => hc x y z (hmem hq (by grind) (by simp))
    refine ⟨φ, fun x y hxy => ?_⟩
    rcases hxy with ⟨-, q, hq, hs⟩ | ⟨v, hv⟩
    · rw [two]
      exact hφ q hq x (hs (by simp)) y (hs (by simp))
    · obtain rfl : x = v := mem_singleton.1 (hv ▸ mem_insert_self x {y})
      obtain rfl : y = x := mem_singleton.1 (hv ▸ mem_insert_of_mem (mem_singleton_self y))
      have := hc y y y (by simp only [pair_eq_singleton]; exact .inr ⟨y, rfl⟩)
      rw [sub_self]
      simpa using this
  · intro h c hc
    have hxx : ∀ q ∈ Q, ∀ x ∈ q, c x x = 0 := fun q hq x hx => by simpa using hc q hq x hx x hx x hx
    obtain ⟨φ, hφ⟩ := h (fun x y => if x = y then 0 else c x y) fun x y z hK => by
      rcases hK with ⟨-, q, hq, hs⟩ | ⟨v, hv⟩
      · have hc' : ∀ a ∈ q, ∀ b, (if a = b then 0 else c a b) = c a b := fun a ha b => by
          split_ifs with hab
          exacts [hab ▸ (hxx q hq a ha).symm, rfl]
        have hx : x ∈ q := hs (by simp)
        have hy : y ∈ q := hs (by simp)
        rw [hc' x hx, hc' y hy, hc' x hx, hc q hq x hx y hy z (hs (by simp))]
      · have hv' : ∀ a ∈ ({x, y, z} : Finset α), a = v := fun a ha => mem_singleton.1 (hv ▸ ha)
        rw [hv' x (by simp), hv' y (by simp), hv' z (by simp), if_pos rfl, add_zero]
    refine ⟨φ, fun q hq x hx y hy => ?_⟩
    rw [← two, ← hφ x y (hmem hq (by grind) (by simp))]
    split_ifs with hxy
    exacts [hxy ▸ hxx q hq x hx, rfl]

/-- The condition `Port.TriangleSurface.EdgeCocyclesAreCoboundaries` is the same. -/
theorem port_edgeCocyclesAreCoboundaries_iff (Q : Finset (Finset α)) :
    Port.TriangleSurface.EdgeCocyclesAreCoboundaries Q ↔
      Subsingleton (cohomology (complex Q).addSingletons (ZMod 2) (ZMod 2) 1) :=
  edgeCocyclesAreCoboundaries_iff Q

end Published2.Links.TriangleSurface
