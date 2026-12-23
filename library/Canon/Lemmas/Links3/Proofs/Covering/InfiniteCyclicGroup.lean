import Canon.Lemmas.Links3.Proofs.Covering.InfiniteCyclic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.InfiniteCyclicCover
import Canon.Published3.Topology.InfiniteCyclicCoverGroup

/-!
# The fundamental group of an infinite cyclic covering

A proof identifies the fundamental group of an infinite cyclic covering with the commutator subgroup
of that of the base by `Canon.IsInfiniteCyclicCover.equivCommutator`. This is the official
isomorphism `Published3.infiniteCyclicCoverGroupEquiv`.

## Main results

* `equivCommutator_eq`
-/

namespace Published3.Links.InfiniteCyclicGroup

/-- The condition of the proof on the base is the official one: its abelianised fundamental group is
cyclic. -/
theorem isCyclic_abelianization_iff (G : Type*) [Group G] :
    IsCyclic (Abelianization G) ↔ ∃ g : G, Subgroup.zpowers (Abelianization.of g) = ⊤ := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨g, hg⟩ => ⟨_, hg⟩⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨g, ha⟩

/-- **The identification of the fundamental group** of an infinite cyclic covering with the
commutator subgroup of that of the base is the official one. -/
theorem equivCommutator_eq {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    {τ : E ≃ₜ E} (hp : Canon.IsInfiniteCyclicCover p τ) (e : E)
    [h : IsCyclic (Abelianization (FundamentalGroup X (p e)))] :
    hp.equivCommutator ((isCyclic_abelianization_iff _).1 h) =
      infiniteCyclicCoverGroupEquiv ((InfiniteCyclic.isInfiniteCyclicCover_iff p τ).1 hp) e :=
  rfl

end Published3.Links.InfiniteCyclicGroup
