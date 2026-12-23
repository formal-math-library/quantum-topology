import Canon.Topology.Constructions.SmashProduct
import Mathlib.Topology.Homeomorph.Defs

/-!
# The smash product of two sets with disjoint base points

For discrete spaces `A` and `B` the smash product of `A₊` and `B₊` is `(A × B)₊`: neither the
product, which has more points, nor the wedge, which has the points of `A ⊕ B`.
-/

universe u

namespace FoundationalLemmas.SmashProduct

/-- Collapsing the axes of `A₊ × B₊` gives `(A × B)₊` for discrete spaces `A` and `B`. -/
def collapseSets (A B : Type u) [TopologicalSpace (Option A)] [DiscreteTopology (Option A)]
    [TopologicalSpace (Option B)] [DiscreteTopology (Option B)]
    [TopologicalSpace (Option (A × B))] [DiscreteTopology (Option (A × B))] :
    _root_.SmashProduct (none : Option A) (none : Option B) ≃ₜ Option (A × B) where
  toFun := Quot.lift (fun p => p.1.bind fun a => p.2.map fun b => (a, b)) (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h₁, h₂⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all)
  invFun o := o.elim (_root_.SmashProduct.mk _ _ none none)
    fun p => _root_.SmashProduct.mk _ _ (some p.1) (some p.2)
  left_inv := Quot.ind fun ⟨a, b⟩ => by
    cases a <;> cases b
    · rfl
    · exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
    · rfl
  right_inv o := by cases o <;> rfl
  continuous_toFun := continuous_quot_lift _ continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

end FoundationalLemmas.SmashProduct
