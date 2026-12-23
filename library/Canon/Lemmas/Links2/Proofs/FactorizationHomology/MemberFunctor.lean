/-
The members of families of objects as functors associated to inert maps.
-/
import Canon.HomologyTheories.Proofs.Monoidal.FamilyDiscs
import Canon.HomologyTheories.Proofs.Small.MemberSlices
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Taking a member of a family

The proofs take the member of index `i` of the families with `n` members by a map of simplicial
sets, `HomologyTheories.OperadPart.memberMap i` in the operadic nerve of a topological category and
`HomologyTheories.memberMap` in that of the manifolds.  These maps are the functors which
`InfinityCat.IsAssociatedFunctor` associates to the inert map `ρ^i : ⟨n⟩ → ⟨1⟩`.  The official
notion determines such a functor up to natural equivalence.

## Main results

* `Published2.Links.MemberFunctor.isAssociatedFunctor_memberMap` and
  `Published2.Links.MemberFunctor.areNaturallyEquivalent_memberMap`: the operadic nerve of a
  topological category.
* `Published2.Links.MemberFunctor.isAssociatedFunctor_mfldMemberMap` and
  `Published2.Links.MemberFunctor.areNaturallyEquivalent_mfldMemberMap`: the finitary manifolds.
-/

universe u

open CategoryTheory InfinityCat FactorizationHomology

namespace Published2.Links.MemberFunctor

section Nerve

open InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {n : ℕ} (i : Fin n)

/-- In the operadic nerve of every topological category the map of the proofs that takes the member
of index `i` is a functor associated to the inert map `ρ^i`. -/
theorem isAssociatedFunctor_memberMap :
    IsAssociatedFunctor (proj U hC) (NFin.rho n i)
      (HomologyTheories.OperadPart.memberMap (U := U) (hC := hC) i) :=
  ⟨memberTransformation U hC n i, ⟨memberTransformation_comp_proj U hC n i,
    isCoCartesianEdge_memberTransformation_component U hC n i⟩,
    ι₀_comp_memberTransformation U hC n i, rfl⟩

/-- If the operadic nerve is a coCartesian fibration, as for a category with disjoint unions, every
functor associated to the inert map `ρ^i` is naturally equivalent to the map of the proofs that
takes the member of index `i`. -/
theorem areNaturallyEquivalent_memberMap (hp : IsCoCartesianFibration (proj U hC))
    {F : (fibre (proj U hC) (NFin.pt n) : SSet.{u + 1}) ⟶ fibre (proj U hC) (NFin.pt 1)}
    (hF : IsAssociatedFunctor (proj U hC) (NFin.rho n i) F) :
    AreNaturallyEquivalent F (HomologyTheories.OperadPart.memberMap (U := U) (hC := hC) i) :=
  hF.areNaturallyEquivalent hp rfl (isAssociatedFunctor_memberMap i)

end Nerve

variable {n k : ℕ} (i : Fin k)

/-- For the families of finitary `n`-manifolds the map of the proofs that takes the member of index
`i` is a functor associated to the inert map `ρ^i`. -/
theorem isAssociatedFunctor_mfldMemberMap :
    IsAssociatedFunctor (MfldOp.proj.{u} n) (NFin.rho k i) (HomologyTheories.memberMap n i) :=
  ⟨MfldOp.memberTransformation k i, ⟨MfldOp.memberTransformation_comp_proj k i,
    MfldOp.isCoCartesianEdge_memberTransformation_component k i⟩,
    MfldOp.ι₀_comp_memberTransformation k i, rfl⟩

/-- For the families of finitary `n`-manifolds every functor associated to the inert map `ρ^i` is
naturally equivalent to the map of the proofs that takes the member of index `i`. -/
theorem areNaturallyEquivalent_mfldMemberMap
    {F : (fibre (MfldOp.proj.{u} n) (NFin.pt k) : SSet.{u + 1}) ⟶
      fibre (MfldOp.proj.{u} n) (NFin.pt 1)}
    (hF : IsAssociatedFunctor (MfldOp.proj.{u} n) (NFin.rho k i) F) :
    AreNaturallyEquivalent F (HomologyTheories.memberMap n i) :=
  hF.areNaturallyEquivalent (MfldOp.isCoCartesianFibration_proj n) rfl
    (isAssociatedFunctor_mfldMemberMap i)

end Published2.Links.MemberFunctor
