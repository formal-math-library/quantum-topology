import Canon.Geometry.Orbifold.Topological

/-!
# Isotropy groups in charts with trivial groups

In charts of an orbifold with trivial groups all isotropy groups are trivial, so any two of them are
isomorphic.
-/

open TopologicalOrbifold

namespace AdditionalLemmas.Orbifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- In charts with trivial groups all isotropy groups are isomorphic. -/
theorem nonempty_stabilizer_mulEquiv_of_subsingleton (c d : Chart n X) [Subsingleton c.Γ]
    [Subsingleton d.Γ] (v : c.cover) (w : d.cover) :
    Nonempty (MulAction.stabilizer c.Γ v ≃* MulAction.stabilizer d.Γ w) :=
  ⟨{ toFun := 1
     invFun := 1
     left_inv := fun _ => Subsingleton.elim _ _
     right_inv := fun _ => Subsingleton.elim _ _
     map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩

end AdditionalLemmas.Orbifold
