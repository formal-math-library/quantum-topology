/-
1-replete functors from discrete simplicial sets to comma objects of discrete simplicial sets.
-/
import Canon.Lemmas.InfinityTwo.CommaLift
import Canon.Lemmas.InfinityTwo.DiscreteNerve

/-!
# Discrete simplicial sets and 1-replete functors

## Main results

* `AdditionalLemmas.isOneReplete_comma_discrete`: a functor from a discrete simplicial set to a comma object
  of discrete simplicial sets is 1-replete when its map to the product is injective on vertices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet AdditionalLemmas.DiscreteNerve

namespace AdditionalLemmas

variable {D A B C : Type u}

/-- Maps to a product of discrete simplicial sets are determined by their values on vertices. -/
theorem discrete_prod_hom_ext {K : SSet.{u}} (f g : K ⟶ discreteSSet A ⊗ discreteSSet B)
    (h : ∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) : f = g := by
  apply CartesianMonoidalCategory.hom_ext
  · exact discrete_hom_ext _ _ fun x => by rw [← Category.assoc, h x, Category.assoc]
  · exact discrete_hom_ext _ _ fun x => by rw [← Category.assoc, h x, Category.assoc]

/-- A functor from a discrete simplicial set to a comma object of discrete simplicial sets is
1-replete when its map to the product is injective on vertices. -/
theorem isOneReplete_comma_discrete {p : discreteSSet A ⟶ discreteSSet C ⊗ discreteSSet C}
    {q : discreteSSet B ⊗ discreteSSet B ⟶ discreteSSet C ⊗ discreteSSet C}
    (s : discreteSSet D ⟶ comma p q)
    (hs : Function.Injective ((s ≫ comma.toProd p q).app (op ⦋0⦌))) : IsOneReplete s := by
  have hC := fun {Z : SSet.{u}} => comma_hom_ext_of_vertices (T := Z) (p := p) (q := q)
    discrete_prod_hom_ext discrete_hom_ext discrete_prod_hom_ext
  refine ⟨isOneFullyFaithful_of discrete_hom_ext hC s, fun d₁ d₂ v _ => ?_⟩
  obtain ⟨h₁, h₀⟩ := homSpace_edge_δ v
  let π := comma.toProd p q
  have hδ (i : Fin 2) := NatTrans.naturality_apply π (SimplexCategory.δ i).op (homSpace.edgeOf v)
  obtain rfl : d₁ = d₂ := hs ((congrArg (π.app (op ⦋0⦌)) h₁.symm).trans ((hδ 1).trans
    ((hδ 0).symm.trans (congrArg (π.app (op ⦋0⦌)) h₀))))
  have := subsingleton_homSpace hC (s.app _ d₁) (s.app _ d₁) (op ⦋0⦌)
  exact ⟨homSpaceSelf d₁, congrArg π₀.mk (Subsingleton.elim _ _)⟩

end AdditionalLemmas
