/-
Uniqueness of the composition functor on bimodule functors, and its existence for endofunctors.
-/
import Canon.Lemmas.Links.TensorCategory.EndofunctorOrder
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndBalancedFunctor
import Canon.Published.TensorCategory.EndComposition

/-!
# The composition functor on bimodule functors

By the universal property of the relative product, bimodule functors out of it that are induced by
the same functors of the factors are isomorphic, and so are composition functors.

For endofunctors the functor of two variables that sends a pair of bimodule endofunctors of `M` and
of `N` to the induced endofunctor of the relative product `P` is balanced over the centre of the
middle category, `TensorCat.FinBimodCat.Composite.endBalancedFunctor`, where it is right exact in
each variable.  It is then a composition functor.

## Main definitions and results

* `Published.TensorCategory.EndComposition.existsUnique_iso`: uniqueness.
* `Published.TensorCategory.EndComposition.ofEndCat`: a balanced functor of pairs of endofunctors,
  for the monoidal categories with `F ⊗ G = F ∘ G`, read on the endofunctors themselves.
* `Published.TensorCategory.EndComposition.ofEndBalancedFunctor`: the composition functor on
  endofunctors.
-/

noncomputable section

namespace Published.TensorCategory.EndComposition

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open FinBimodCat.Composite

open DrinfeldCenter (linearMonoidalCat)

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

attribute [local instance] centreRightAction centreLeftAction

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, v} k} {M M' : FinBimodCat k C D}
  {N N' : FinBimodCat k D E} {P P' : FinBimodCat k C E} {c : FinBimodCat.Composite M N P}
  {c' : FinBimodCat.Composite M' N' P'}

/-- Transformations of bimodule functors are composed objectwise. -/
theorem app_comp {H H' H'' : P ⟶ P'} (γ : H ⟶ H') (δ : H' ⟶ H'') (p : P.carrier) :
    (γ ≫ δ).1.app p = γ.1.app p ≫ δ.1.app p := rfl

/-- Transformations between bimodule functors out of a relative product agree when they agree at the
objects `m ⊠ n`. -/
theorem hom_ext_of_product (c : FinBimodCat.Composite M N P) {H H' : P ⟶ P'} {γ γ' : H ⟶ H'}
    (h : ∀ m n, γ.1.app ((c.functor.functor.obj m).obj n) =
      γ'.1.app ((c.functor.functor.obj m).obj n)) : γ = γ' :=
  BimoduleFunctor.hom_ext (c.isRelativeDeligneProduct.natTrans_ext P'.isFiniteAbelian.abelian
    H.isRightExactLinear H'.isRightExactLinear h)

section Comparison

variable {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
  {e : ∀ m n, H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
    (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e' : ∀ m n, H'.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
    (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}

/-- Two functors between relative products that are induced by the same functors of the factors have
a transformation between them that respects their values at the objects `m ⊠ n`. -/
theorem exists_hom_of_isInducedIso (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F G H' e') :
    ∃ γ : H ⟶ H', ∀ m n, γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom =
      (e m n).hom := by
  obtain ⟨γ, hγ⟩ := he.exists_hom he' (𝟙 _) (𝟙 _)
  exact ⟨γ, fun m n => (hγ m n).trans (by simp)⟩

/-- Two functors between relative products that are induced by the same functors of the factors are
isomorphic in exactly one way that respects their values at the objects `m ⊠ n`. -/
theorem existsUnique_iso_of_isInducedIso (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F G H' e') :
    ∃! i : H ≅ H', ∀ m n, i.hom.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom =
      (e m n).hom := by
  obtain ⟨γ, hγ⟩ := exists_hom_of_isInducedIso he he'
  obtain ⟨δ, hδ⟩ := exists_hom_of_isInducedIso he' he
  refine ⟨⟨γ, δ, hom_ext_of_product c fun m n => ?_, hom_ext_of_product c fun m n => ?_⟩, hγ,
    fun i hi => Iso.ext (hom_ext_of_product c fun m n => ?_)⟩
  · rw [app_comp, ← cancel_mono (e m n).hom, Category.assoc, hδ, hγ]
    exact (Category.id_comp _).symm
  · rw [app_comp, ← cancel_mono (e' m n).hom, Category.assoc, hγ, hδ]
    exact (Category.id_comp _).symm
  · rw [← cancel_mono (e' m n).hom, hi, hγ]

end Comparison

/-- Two functors of two variables whose values are induced by `F` and `G`, naturally in `F` and `G`,
are isomorphic, respecting their values at the objects `m ⊠ n`. -/
theorem exists_iso_functor {S S' : (M ⟶ M') ⥤ (N ⟶ N') ⥤ (P ⟶ P')}
    {e : ∀ (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier),
      ((S.obj F).obj G).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    {e' : ∀ (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier),
      ((S'.obj F).obj G).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (he : ∀ F G, c.IsInducedIso c' F G ((S.obj F).obj G) (e F G))
    (he' : ∀ F G, c.IsInducedIso c' F G ((S'.obj F).obj G) (e' F G))
    (hn : ∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'} (θ : F ⟶ F') (η : G ⟶ G') (m : M.carrier)
      (n : N.carrier), ((S.map θ).app G ≫ (S.obj F').map η).1.app
          ((c.functor.functor.obj m).obj n) ≫ (e F' G' m n).hom =
        (e F G m n).hom ≫ (c'.functor.functor.map (θ.1.app m)).app _ ≫
          (c'.functor.functor.obj _).map (η.1.app n))
    (hn' : ∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'} (θ : F ⟶ F') (η : G ⟶ G') (m : M.carrier)
      (n : N.carrier), ((S'.map θ).app G ≫ (S'.obj F').map η).1.app
          ((c.functor.functor.obj m).obj n) ≫ (e' F' G' m n).hom =
        (e' F G m n).hom ≫ (c'.functor.functor.map (θ.1.app m)).app _ ≫
          (c'.functor.functor.obj _).map (η.1.app n)) :
    ∃ j : S ≅ S', ∀ (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier),
      ((j.hom.app F).app G).1.app ((c.functor.functor.obj m).obj n) ≫ (e' F G m n).hom =
        (e F G m n).hom := by
  choose γ hγ using fun F G => (existsUnique_iso_of_isInducedIso (he F G) (he' F G)).exists
  have hnat : ∀ {F F' : M ⟶ M'} {G G' : N ⟶ N'} (θ : F ⟶ F') (η : G ⟶ G'),
      ((S.map θ).app G ≫ (S.obj F').map η) ≫ (γ F' G').hom =
        (γ F G).hom ≫ (S'.map θ).app G ≫ (S'.obj F').map η :=
    fun {F F' G G'} θ η => hom_ext_of_product c fun m n => by
      rw [app_comp _ (γ F' G').hom, app_comp (γ F G).hom, ← cancel_mono (e' F' G' m n).hom,
        Category.assoc, hγ, Category.assoc, hn, hn', reassoc_of% hγ F G m n]
  refine ⟨NatIso.ofComponents (fun F => NatIso.ofComponents (γ F) fun {G G'} η => by
    simpa using hnat (𝟙 F) η) fun {F F'} θ => NatTrans.ext (funext fun G => ?_), hγ⟩
  simpa using hnat θ (𝟙 G)

/-- **Uniqueness.** The composition functor is unique up to a unique isomorphism of balanced
functors that respects its values at the objects `m ⊠ n`. -/
theorem existsUnique_iso (T T' : EndComposition c c') :
    ∃! e : T.balanced ≅ T'.balanced, ∀ (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier),
      ((e.hom.natTrans.app F).app G).1.app ((c.functor.functor.obj m).obj n) ≫
        (T'.iso F G m n).hom = (T.iso F G m n).hom := by
  obtain ⟨j, hj⟩ := exists_iso_functor T.isInducedIso T'.isInducedIso T.naturality T'.naturality
  refine ⟨BalancedFunctor.isoMk j fun F z G => hom_ext_of_product c fun m n => ?_, hj,
    fun e he => Iso.ext (BalancedFunctor.Hom.ext (NatTrans.ext (funext fun F => NatTrans.ext
      (funext fun G => hom_ext_of_product c fun m n => ?_))))⟩
  · rw [app_comp, app_comp, ← cancel_mono (T'.iso F (z ⊙ₗ G) m n).hom,
      ← cancel_mono ((c'.functor.functor.obj _).map (actLeftIso z G n).hom)]
    simp only [Category.assoc]
    rw [T'.balancing, reassoc_of% hj F (z ⊙ₗ G) m n, T.balancing, reassoc_of% hj (F ⊙ᵣ z) G m n]
  · rw [← cancel_mono (T'.iso F G m n).hom, he]
    exact (hj F G m n).symm

section Endofunctors

attribute [local instance] CentralBimodule.leftAction CentralBimodule.rightAction

/-- A balanced functor of pairs of bimodule endofunctors, read in the other order of composition. -/
def ofEndCat {M : FinBimodCat k C D} {N : FinBimodCat k D E} {P : FinBimodCat k C E}
    (T : TensorCat.BalancedFunctor k (linearMonoidalCat k D.carrier) M.endBimodule.carrier
      N.endBimodule.carrier P.endBimodule.carrier) :
    TensorCat.BalancedFunctor k (linearMonoidalCat k D.carrier) (M ⟶ M) (N ⟶ N) (P ⟶ P) where
  functor := (endCatEquiv M).functor ⋙ T.functor ⋙
    (Functor.whiskeringLeft _ _ _).obj (endCatEquiv N).functor ⋙
      (Functor.whiskeringRight _ _ _).obj (endCatEquiv P).inverse
  isRightExactBilinear :=
    ⟨fun F => (isRightExactLinear_endCatEquiv N).comp ((T.isRightExactBilinear.1 (mop F)).comp
        (isRightExactLinear_endCatEquiv_inverse P)),
      fun G => (isRightExactLinear_endCatEquiv M).comp ((T.isRightExactBilinear.2 (mop G)).comp
        (isRightExactLinear_endCatEquiv_inverse P))⟩
  balancing F z G := (endCatEquiv P).inverse.mapIso (T.balancing (mop F) z (mop G))
  balancing_naturality f g g' :=
    congrArg Quiver.Hom.unmop (T.balancing_naturality f.mop g g'.mop)
  pentagon F z z' G := congrArg Quiver.Hom.unmop (T.pentagon (mop F) z z' (mop G))
  triangle F G := congrArg Quiver.Hom.unmop (T.triangle (mop F) (mop G))

/-- The endofunctors induced by pairs of endofunctors are natural at the objects `m ⊠ n`. -/
theorem endProdHom_map_app (c : FinBimodCat.Composite M N P) {F F' : M ⟶ M} {G G' : N ⟶ N}
    (θ : F ⟶ F') (η : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    ((c.endProdHom.map θ).app G ≫ (c.endProdHom.obj F').map η).1.app
        ((c.functor.functor.obj m).obj n) ≫ (c.endProdIso F' G' m n).hom =
      (c.endProdIso F G m n).hom ≫ (c.functor.functor.map (θ.1.app m)).app _ ≫
        (c.functor.functor.obj _).map (η.1.app n) := by
  have h1 : c.endProdMap θ (𝟙 G) ≫ c.endProdMap (𝟙 F') η = c.endProdMap θ η := by
    rw [← endProdMap_comp, Category.comp_id, Category.id_comp]
  refine (congrArg (fun γ => γ.1.app ((c.functor.functor.obj m).obj n) ≫ _) h1).trans ?_
  exact (congrArg (· ≫ _) (c.endProdMap_app _ _ m n)).trans (by simp)

/-- **Endofunctors.** The functor of induced endofunctors, where it is right exact and linear in
each variable, is a composition functor. -/
def ofEndBalancedFunctor (c : FinBimodCat.Composite M N P)
    (h : IsRightExactBilinear k c.endProdFunctor) : EndComposition c c where
  balanced := ofEndCat (c.endBalancedFunctor h)
  iso F G m n := c.endProdIso F G m n
  isInducedIso F G := c.isInducedIso_endProdIso F G
  naturality θ η m n := endProdHom_map_app c θ η m n
  balancing F z G m n := comp_eq_of_eq_comp_inv (c.endBalancingHom_app F z G m n)
    (((c.functor.functor.obj _).map_comp _ _).symm.trans
      ((congrArg _ (Iso.inv_hom_id _)).trans (CategoryTheory.Functor.map_id _ _)))

end Endofunctors

end Published.TensorCategory.EndComposition
