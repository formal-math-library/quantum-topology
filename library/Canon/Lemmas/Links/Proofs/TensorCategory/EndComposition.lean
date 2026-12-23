import Canon.Lemmas.Links.TensorCategory.EndComposition

/-!
# The balanced functor of induced endofunctors

Let `c` present `P` as the relative product of the bimodule categories `M` and `N` over `D`. A pair
of bimodule endofunctors `F` of `M` and `G` of `N` induces an endofunctor of `P`. Where this functor
of two variables is right exact, `TensorCat.FinBimodCat.Composite.endBalancedFunctor` is the functor
with its balancing over the centre of `D`, made of chosen endofunctors. It is the balanced functor
of every composition functor `Published.TensorCategory.EndComposition` for the endofunctors of `M`
and `N`, up to a unique isomorphism. The two differ in the order of composition that the monoidal
categories of endofunctors have, which `Published.TensorCategory.EndComposition.ofEndCat`
changes.

## Main results

* `Published.Links.EndComposition.existsUnique_iso`: the balanced functor is isomorphic to that of
  every composition functor, in exactly one way that respects the values at the objects `m ⊠ n`.
* `Published.Links.EndComposition.isRightExactBilinear_iff`: the condition that the functor of two
  variables is right exact says that a composition functor exists.
-/

noncomputable section

namespace Published.Links.EndComposition

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat TensorCategory

universe w v

attribute [local instance] centreRightAction centreLeftAction

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, v} k} {M : FinBimodCat k C D}
  {N : FinBimodCat k D E} {P : FinBimodCat k C E} {c : FinBimodCat.Composite M N P}

/-- The functor of induced endofunctors is right exact and linear in each variable exactly when
there is a composition functor. -/
theorem isRightExactBilinear_iff :
    IsRightExactBilinear k c.endProdFunctor ↔ Nonempty (EndComposition c c) := by
  refine ⟨fun h => ⟨.ofEndBalancedFunctor c h⟩, fun ⟨T⟩ => ?_⟩
  obtain ⟨j, -⟩ := EndComposition.exists_iso_functor T.isInducedIso c.isInducedIso_endProdIso
    T.naturality (EndComposition.endProdHom_map_app c)
  have h := T.balanced.isRightExactBilinear.of_iso j
  exact ⟨fun F => (isRightExactLinear_endCatEquiv_inverse N).comp ((h.1 (unmop F)).comp
      (isRightExactLinear_endCatEquiv P)),
    fun G => (isRightExactLinear_endCatEquiv_inverse M).comp ((h.2 (unmop G)).comp
      (isRightExactLinear_endCatEquiv P))⟩

/-- **The composition functor.** The balanced functor
`TensorCat.FinBimodCat.Composite.endBalancedFunctor` is isomorphic to that of every composition
functor `Published.TensorCategory.EndComposition`, by exactly one isomorphism of balanced functors
that respects the isomorphisms with `F m ⊠ G n` at the objects `m ⊠ n`. -/
theorem existsUnique_iso (h : IsRightExactBilinear k c.endProdFunctor) (T : EndComposition c c) :
    ∃! e : EndComposition.ofEndCat (c.endBalancedFunctor h) ≅ T.balanced,
      ∀ (F : M ⟶ M) (G : N ⟶ N) (m : M.carrier) (n : N.carrier),
        ((e.hom.natTrans.app F).app G).1.app ((c.functor.functor.obj m).obj n) ≫
          (T.iso F G m n).hom = (c.endProdIso F G m n).hom :=
  (EndComposition.ofEndBalancedFunctor c h).existsUnique_iso T

end Published.Links.EndComposition
