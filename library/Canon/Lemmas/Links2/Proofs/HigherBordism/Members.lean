/-
The members of a family of bordisms, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.HigherBordism.Framed

/-!
# Members of a family of bordisms

A family of bordisms over a topological simplex has a member at every parameter.  The members are
the official tuples of disjoint bordisms without parameters.

## Main definitions

* `Published2.Links.HigherBordism.IsMember`: the member of a family at a parameter.

## Main results

* `Published2.Links.HigherBordism.existsUnique_isMember`: there is exactly one member at every
  parameter.
-/

open Canon Canon.Bordism HigherBord

namespace Published2.Links.HigherBordism

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- The tuple `q` of disjoint bordisms is the **member** of the family `σ` at the parameter `s`. -/
def IsMember (σ : BordismFamily n m k a.len) (s : TopologicalSimplex a.len)
    (q : StablePBordTuple n n m k 0) : Prop :=
  (∀ i j, (q.1.1 i).a j (ExtSimplex.vertex 0) = (σ.intervals i).lo j s ∧
    (q.1.1 i).b j (ExtSimplex.vertex 0) = (σ.intervals i).hi j s) ∧
    ∀ e β, (e.1, e.2, ExtSimplex.vertex 0) ∈ q.1.2 β ↔ (e, s) ∈ σ.part β

/-- A family has exactly one **member** at every parameter. -/
theorem existsUnique_isMember (σ : BordismFamily n m k a.len) (s : TopologicalSimplex a.len) :
    ∃! q, IsMember σ s q := by
  obtain ⟨q, hq⟩ := isSmooth_of_point
    ((ParamFamily.topologicalEquiv.symm σ.toOfDim).pull (ContinuousMap.const (ExtSimplex 0) s))
  have h {q : StablePBordTuple n n m k 0} : IsMember σ s q ↔ q.toFamily.SameMember
      (ExtSimplex.vertex 0) (ParamFamily.topologicalEquiv.symm σ.toOfDim) s := Iff.rfl
  refine ⟨q, h.2 ?_, fun q' hq' => StablePBordTuple.toFamily_injective ?_⟩
  · rw [hq]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => Iff.rfl⟩
  · rw [hq]
    refine ParamFamily.eq_of_sameMember fun t => ?_
    obtain rfl := ExtSimplex.eq_vertex_zero t
    exact h.1 hq'

end Published2.Links.HigherBordism
