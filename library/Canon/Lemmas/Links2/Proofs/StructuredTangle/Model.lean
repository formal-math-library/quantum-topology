import Canon.Lemmas.Links2.Proofs.StructuredTangle.Members
import Canon.TangleGeneral.Continuous.Proofs.Model

/-!
# The model of families of labelled tangles

The proofs collect the labelled tangles with given numbers of intervals, and their continuous and
smooth families, in a model of families, `TangleGeneral.Continuous.tangModel`.  The simplicial set
of the smooth families of this model is a level of the official multisimplicial space of tangles
with a structure, and selecting intervals is the official structure map between the levels.

## Main definitions

* `Published2.Links.StructuredTangle.smoothIso`: the isomorphism of simplicial sets.

## Main results

* `Published2.Links.StructuredTangle.smoothIso_map`: selecting intervals.
-/

open CategoryTheory HigherBord HigherTangle TangleGeneral.Continuous
open TangleGeneral.Labels (pathStart)
open Published2.StructuredTangle (Simplex space)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace Published2.Links.StructuredTangle

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- **The model of labelled tangles.**  At each level of the official multisimplicial space of
tangles with a structure, the simplicial set is that of the smooth families of labelled tangles. -/
def smoothIso (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    (space (r := 0) (pathStart π)).obj K ≅ (tangModel π fun i => (K.unop i).len).smooth :=
  NatIso.ofComponents (fun L => Equiv.toIso <| Equiv.ofBijective
    (fun σ : Simplex (r := 0) (pathStart π) (fun i => (K.unop i).len) L.unop.len =>
      ⟨members σ, isTangFamily_simplexMembers _, stableTuple σ.toPBordSimplex, rfl⟩)
    ⟨fun σ τ h => simplexEquiv.symm.injective (simplexMembers_injective (congrArg Subtype.val h)),
      fun v => (existsUnique_members_eq_iff.2 v.2).exists.imp fun _ h => Subtype.ext h⟩)
    fun f => by
      ext σ : 3
      exact Subtype.ext (simplexMembers_spatial f.unop.toOrderHom (simplexEquiv.symm σ))

/-- Under this isomorphism the official structure map of a map `g` of indices selects intervals in
each member of a family. -/
theorem smoothIso_map {K K' : (Fin (k + n) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    {L : SimplexCategoryᵒᵖ} (σ : ((space (r := 0) (pathStart π)).obj K).obj L)
    (s : ExtSimplex L.unop.len) :
    ((smoothIso π K').hom.app L (((space (pathStart π)).map g).app L σ)).1 s =
      TangMember.restrict (fun i => (g.unop i).toOrderHom) (((smoothIso π K).hom.app L σ).1 s) :=
  congrFun (simplexMembers_reindex (fun i => (g.unop i).toOrderHom) (simplexEquiv.symm σ)) s

end Published2.Links.StructuredTangle
