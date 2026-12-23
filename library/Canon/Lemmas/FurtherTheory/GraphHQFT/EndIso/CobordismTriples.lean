/-
Coloured cobordisms as coloured graphs with isomorphisms onto their boundary.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.BoundarySurface

/-!
# Coloured cobordisms and the boundary of coloured graphs

The incoming end of a coloured `G`-graph, with the opposite orientation and signs, and the outgoing
one are coloured `G`-surfaces.  A coloured cobordism is a coloured graph with isomorphisms of
coloured surfaces onto these two.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.bijective_mk_boundaryIso`
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Coloured cobordisms are triples** of a coloured `G`-graph and isomorphisms of coloured
surfaces from `M` and `N` onto the two parts of its boundary: each cobordism from `M` to `N` comes
from exactly one such triple. -/
theorem ColouredCobordism.bijective_mk_boundaryIso (M N : ColouredSurface S φ) :
    Function.Bijective fun t : (P : ColouredXGraph S φ) ×
        M.IsoOnto (P.boundary false) univ × N.IsoOnto (P.boundary true) univ =>
      (ColouredCobordism.mk t.1 ((t.1.boundaryIso false).comp t.2.1)
        ((t.1.boundaryIso true).comp t.2.2) : ColouredCobordism M N) := by
  refine ⟨?_, fun ⟨P, s, t⟩ => ?_⟩
  · rintro ⟨P, e, f⟩ ⟨P', e', f'⟩ h
    obtain ⟨rfl, h₁, h₂⟩ := ColouredCobordism.mk.inj h
    have h₁' : e = e' := (P.bijective_comp_boundaryIso false).1 (eq_of_heq h₁)
    have h₂' : f = f' := (P.bijective_comp_boundaryIso true).1 (eq_of_heq h₂)
    rw [h₁', h₂']
  · obtain ⟨e, rfl⟩ := (P.bijective_comp_boundaryIso false).2 s
    obtain ⟨f, rfl⟩ := (P.bijective_comp_boundaryIso true).2 t
    exact ⟨⟨P, e, f⟩, rfl⟩

end FurtherTheory.GraphHQFT
