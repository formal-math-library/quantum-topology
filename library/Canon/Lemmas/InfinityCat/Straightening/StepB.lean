import Canon.Lemmas.InfinityCat.Straightening.BoundaryFill
import Canon.Lemmas.InfinityCat.Straightening.BoundaryProblem

/-!
# CoCartesian systems are a trivial fibration over the coherent nerve

Transports on the proper chains over the boundary that follow a simplex of the nerve of
coCartesian fibrations force transports on the boundary of the chains out of `0`.  The family
extends along these with transports along all chains, and this gives a coCartesian system over
the simplex: the second trivial fibration of straightening.

## Main results

* `InfinityCat.Straightening.trivialFibrations_coCartesianSystemsToNerve`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Straightening

open LeftStraighten

variable (S : SSet.{u})

/-- **CoCartesian systems map to the nerve of coCartesian fibrations by a trivial fibration.** -/
theorem trivialFibrations_coCartesianSystemsToNerve :
    SSet.trivialFibrations (coCartesianSystemsToNerve S) := by
  refine trivialFibrations_coCartesianSystemsToNerve_of fun n z e he p hpa hpp => ?_
  let b := p.boundaryMapAlong hpa
  have hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e.total.obj d),
      t.1.2.1 = stdSimplex.const (n + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨out.single 0 d, h⟩) = t := fun {d} t ht => by
    have hI : out.single.{u} (0 : Fin (n + 2)) d ∈ (out.boundaryChains n).obj d :=
      Or.inl (out.single_mem_proper 0 d)
    have hb : ∀ x h, b.app d (x, ⟨out.single 0 d, h⟩) =
        p.app 0 x (out.single 0 d) (out.single_mem_proper 0 d) := fun x h =>
      (p.isValueAlong_boundaryMapAlong hpa x ⟨_, h⟩).1 _
    obtain ⟨x, hx, huniq⟩ := p.existsUnique 0 t ht
    exact ⟨x, fun h => (hb x h).trans hx, fun y hy => huniq y ((hb y hI).symm.trans (hy hI))⟩
  obtain ⟨E, h, hE, ζ, hζ, hζc, hζb⟩ :=
    exists_family_of_boundary he (isCoCartesianFibration_overDiagram z ⟨0⟩) b
      (p.boundaryMapAlong_proj hpa) (preservesCoCartesian_boundaryMapAlong p hpa hpp) hbij
  subst h
  obtain ⟨σ, hq, hz, hσ⟩ := exists_system_of_boundary p hE hpa hpp ζ hζ hζc
    (hζb.trans (congrArg (b ≫ ·) (Category.id_comp _)))
  exact ⟨E, rfl, σ, hq, hσ, hz⟩

end InfinityCat.Straightening
