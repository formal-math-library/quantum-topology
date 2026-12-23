/-
The balancing of the product of two categories of bimodule endofunctors, and the balancing of the
composition functor.
-/
import Canon.Lemmas.Links.TensorCategory.EndComposition

/-!
# The balancing of the composition of bimodule endofunctors

Let `c` present `P` as the relative product of the bimodule categories `M` and `N` over `D`.  The
isomorphism `TensorCat.FinBimodCat.Composite.endBalancing` moves a central object `z` of `D` from
the endofunctor `F` of `M` to the endofunctor `G` of `N`, between the endofunctors
`TensorCat.FinBimodCat.Composite.endProd` of `P`.  It is the balancing of every composition functor
`Published.TensorCategory.EndComposition`: the values `F ⊠_D G` of the composition functor are
isomorphic to the endofunctors `endProd` in exactly one way that respects the isomorphisms with
`F m ⊠ G n` at `m ⊠ n`, and these isomorphisms carry one balancing to the other.

## Main results

* `Published.Links.EndBalancing.existsUnique_iso`: the comparison of the endofunctors.
* `Published.Links.EndBalancing.endBalancing_eq`: the balancings agree.
-/

noncomputable section

namespace Published.Links.EndBalancing

open CategoryTheory MonoidalCategory TensorCat TensorCategory

open DrinfeldCenter (linearMonoidalCat)

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

attribute [local instance] centreRightAction centreLeftAction

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, v} k} {M : FinBimodCat k C D}
  {N : FinBimodCat k D E} {P : FinBimodCat k C E} {c : FinBimodCat.Composite M N P}

variable (T : EndComposition c c) (F : M ⟶ M) (z : linearMonoidalCat k D.carrier) (G : N ⟶ N)

/-- The value `F ⊠_D G` of a composition functor is isomorphic to the endofunctor
`c.endProd F G` in exactly one way that respects the values at `m ⊠ n`. -/
theorem existsUnique_iso :
    ∃! γ : (T.balanced.functor.obj F).obj G ≅ c.endProd F G,
      ∀ m n, γ.hom.1.app ((c.functor.functor.obj m).obj n) ≫ (c.endProdIso F G m n).hom =
        (T.iso F G m n).hom :=
  EndComposition.existsUnique_iso_of_isInducedIso (T.isInducedIso F G)
    (c.isInducedIso_endProdIso F G)

/-- The isomorphism between the value `F ⊠_D G` of a composition functor and `c.endProd F G`. -/
def compare : (T.balanced.functor.obj F).obj G ≅ c.endProd F G :=
  (existsUnique_iso T F G).choose

/-- The comparison respects the values at `m ⊠ n`. -/
theorem compare_app (m : M.carrier) (n : N.carrier) :
    (compare T F G).hom.1.app ((c.functor.functor.obj m).obj n) ≫ (c.endProdIso F G m n).hom =
      (T.iso F G m n).hom :=
  (existsUnique_iso T F G).choose_spec.1 m n

/-- Two paths agree when they agree up to the isomorphism at their end. -/
theorem comp_eq_comp {X : Type*} [Category X] {x₀ x₁ x₂ x₃ x₄ x₅ y z : X} {a : x₀ ⟶ x₁}
    {b : x₁ ⟶ y} {e₁ : x₁ ⟶ x₂} {i : x₀ ⟶ x₂} {p : x₂ ⟶ x₃} {q : x₃ ⟶ x₄} {r : x₄ ⟶ x₅}
    {s : x₅ ⟶ x₄} {e : y ≅ x₅} {t : x₀ ⟶ z} {d : z ⟶ y} {j : z ⟶ x₅} (h₁ : a ≫ e₁ = i)
    (h₂ : b = e₁ ≫ p ≫ q ≫ r ≫ e.inv) (h₃ : d ≫ e.hom = j) (h₄ : t ≫ j ≫ s = i ≫ p ≫ q)
    (h : s ≫ r = 𝟙 x₅) : a ≫ b = t ≫ d := by
  rw [h₂, reassoc_of% h₁, ← reassoc_of% h₄, reassoc_of% h, ← h₃, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The isomorphism `TensorCat.FinBimodCat.Composite.endBalancing` is the balancing of every
composition functor `Published.TensorCategory.EndComposition`. -/
theorem endBalancing_eq :
    c.endBalancing F z G =
      (compare T (F ⊙ᵣ z) G).symm ≪≫ T.balanced.balancing F z G ≪≫ compare T F (z ⊙ₗ G) := by
  refine Iso.ext ((Iso.eq_inv_comp _).2 (c.endHom_ext fun m n => ?_))
  exact comp_eq_comp (compare_app T (F ⊙ᵣ z) G m n) (c.endBalancingHom_app F z G m n)
    (compare_app T F (z ⊙ₗ G) m n) (T.balancing F z G m n)
    (((c.functor.functor.obj _).map_comp _ _).symm.trans
      ((congrArg _ (Iso.hom_inv_id _)).trans (CategoryTheory.Functor.map_id _ _)))

end Published.Links.EndBalancing
