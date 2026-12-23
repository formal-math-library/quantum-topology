import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne
import Canon.Lemmas.TensorCat.InducedFunctorCongr
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct
import Canon.Lemmas.TensorCat.LineatorGenerators
import Canon.TensorCat.DeligneFunctor

/-!
# Products of endofunctors

Let the finite bimodule category `P` be a composite of `M` and `N`, their relative Deligne tensor
product over a finite tensor category `B`. For bimodule endofunctors `F` of `M` and `G` of `N`,
`TensorCat.FinBimodCat.Composite.endProd` chooses an endofunctor of `P` and
`TensorCat.FinBimodCat.Composite.endProdIso` isomorphisms from its values at the objects `m ⊠ n` to
the objects `F m ⊠ G n`.

`CategoryTheory.Abelian.IsDeligneTensorOfFunctors` says that a functor is a Deligne tensor product
`F ⊠ G`. It is about the Deligne tensor product over the field, so `P` has to be the Deligne tensor
product of `M` and `N`, as it is if `B` is the category of vector spaces. In this case the Deligne
tensor products of `F` and `G` are the functors that are isomorphic to the chosen one. For every `B`
the functors that `F` and `G` induce on `P`, in the sense of
`TensorCat.FinBimodCat.Composite.IsInduced`, are those isomorphic to the chosen one.

## Main results

* `Published.Links.EndofunctorProduct.isDeligneTensorOfFunctors_iff`: the Deligne tensor products of
  `F` and `G`.
* `Published.Links.EndofunctorProduct.isDeligneTensorOfFunctors_vect_iff`: the same over vector
  spaces, where `P` is always the Deligne tensor product.
* `Published.Links.EndofunctorProduct.existsUnique_iso`: the isomorphism with the chosen functor is
  unique when it has to respect the isomorphisms with `F m ⊠ G n`.
* `Published.Links.EndofunctorProduct.isInduced_iff`: the functors that `F` and `G` induce.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open CategoryTheory.Abelian (IsDeligneTensorOfFunctors)
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace Published.Links.EndofunctorProduct

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P) (F : M ⟶ M) (G : N ⟶ N)

/-- The isomorphisms `TensorCat.FinBimodCat.Composite.endProdIso` from `(F ⊠ G) (m ⊠ n)` to
`F m ⊠ G n` are the components of a natural isomorphism of functors of two variables, as
`CategoryTheory.Abelian.IsDeligneTensorOfFunctors` asks for. -/
noncomputable def natIso :
    c.functor.functor ⋙ (Functor.whiskeringRight _ _ _).obj (c.endProd F G).toFunctor ≅
      F.toFunctor ⋙ c.functor.functor ⋙ (Functor.whiskeringLeft _ _ _).obj G.toFunctor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents (fun n => c.endProdIso F G m n) fun g => by
      simpa using (c.isInducedIso_endProdIso F G).1 (𝟙 m) g)
    fun f => by
      ext n
      simpa using (c.isInducedIso_endProdIso F G).1 f (𝟙 n)

/-- For every middle category, `F` and `G` induce the endofunctor `H` of the composite, in the sense
of `TensorCat.FinBimodCat.Composite.IsInduced`, exactly when `H` is isomorphic to the chosen functor
`TensorCat.FinBimodCat.Composite.endProd`. -/
theorem isInduced_iff (H : P ⟶ P) : c.IsInduced c F G H ↔ Nonempty (H ≅ c.endProd F G) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨γ, hγ, -⟩ := he.existsUnique_hom (c.isInducedIso_endProdIso F G)
      (c.isBalancedFamily_pairFamily (𝟙 F) (𝟙 G)) (c.isOuterCompatible_pairFamily (𝟙 F) (𝟙 G))
    have h (m : M.carrier) (n : N.carrier) : γ.1.app ((c.functor.functor.obj m).obj n) =
        (e m n).hom ≫ (c.endProdIso F G m n).inv := by
      have h₁ : c.pairFamily (𝟙 F) (𝟙 G) m n = 𝟙 _ := by
        change (c.functor.functor.map (𝟙 (F.toFunctor.obj m))).app (G.toFunctor.obj n) ≫
          (c.functor.functor.obj (F.toFunctor.obj m)).map (𝟙 (G.toFunctor.obj n)) = _
        simp
      rw [← cancel_mono (c.endProdIso F G m n).hom, ← cancel_epi (e m n).inv, hγ, h₁]
      simp
    have := c.endHom_isIso γ fun m n => by rw [h]; infer_instance
    exact ⟨asIso γ⟩
  · rintro ⟨φ⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isInducedIso_endProdIso F G
    have hφ {p p' : P.carrier} (f : p ⟶ p') : H.toFunctor.map f ≫ φ.hom.1.app p' =
        φ.hom.1.app p ≫ (c.endProd F G).toFunctor.map f := φ.hom.1.naturality f
    refine ⟨fun m n => BimoduleFunctor.isoApp φ _ ≪≫ c.endProdIso F G m n, ?_, ?_, ?_, ?_⟩
    · intro m m' n n' f g
      change H.toFunctor.map _ ≫ φ.hom.1.app _ ≫ _ = (φ.hom.1.app _ ≫ _) ≫ _
      rw [reassoc_of% hφ, h₁, Category.assoc]
    · intro m β n
      change H.toFunctor.map _ ≫ (φ.hom.1.app _ ≫ _) ≫ _ = (φ.hom.1.app _ ≫ _) ≫ _
      rw [Category.assoc, reassoc_of% hφ, h₂, Category.assoc]
    · intro a m n
      have h : H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          φ.hom.1.app (a ⊙ₗ (c.functor.functor.obj m).obj n) =
            φ.hom.1.app ((c.functor.functor.obj (a ⊙ₗ m)).obj n) ≫
              (c.endProd F G).toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) := hφ _
      change H.toFunctor.map _ ≫ _ ≫ (a ⊴ₗ (φ.hom.1.app _ ≫ _)) = (φ.hom.1.app _ ≫ _) ≫ _
      rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% (φ.hom.2.1 a _), reassoc_of% h, h₃,
        Category.assoc]
      rfl
    · intro m n x
      change H.toFunctor.map _ ≫ _ ≫ ((φ.hom.1.app _ ≫ _) ⊵ᵣ x) = (φ.hom.1.app _ ≫ _) ≫ _
      rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% (φ.hom.2.2 _ x), reassoc_of% hφ, h₄,
        Category.assoc]

/-- **The isomorphisms with `F m ⊠ G n`.** Let the composite be a Deligne tensor product over the
field, and let `H` be a Deligne tensor product of `F` and `G`, with a natural isomorphism `e` from
`H (m ⊠ n)` to `F m ⊠ G n`. There is exactly one isomorphism from `H` to the chosen functor that
takes `e` to the isomorphisms `TensorCat.FinBimodCat.Composite.endProdIso`. -/
theorem existsUnique_iso (hT : IsDeligneTensorProduct k c.functor.functor)
    {H : P.carrier ⥤ P.carrier} (hH : IsRightExactLinear k H)
    (e : c.functor.functor ⋙ (Functor.whiskeringRight _ _ _).obj H ≅
      F.toFunctor ⋙ c.functor.functor ⋙ (Functor.whiskeringLeft _ _ _).obj G.toFunctor) :
    ∃! θ : H ≅ (c.endProd F G).toFunctor, ∀ (m : M.carrier) (n : N.carrier),
      θ.hom.app ((c.functor.functor.obj m).obj n) ≫ (c.endProdIso F G m n).hom =
        (e.hom.app m).app n := by
  have hF := (c.endProd F G).isRightExactLinear
  have hP := P.isFiniteAbelian.abelian
  let i := e ≪≫ (natIso c F G).symm
  obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app hP hH hF (fun m n => (i.hom.app m).app n)
    fun {m m' n n'} f g => by
      have h₁ : H.map ((c.functor.functor.obj m').map g) ≫ (i.hom.app m').app n' =
          (i.hom.app m').app n ≫ (c.endProd F G).toFunctor.map ((c.functor.functor.obj m').map g) :=
        (i.hom.app m').naturality g
      have h₂ : H.map ((c.functor.functor.map f).app n) ≫ (i.hom.app m').app n =
          (i.hom.app m).app n ≫ (c.endProd F G).toFunctor.map ((c.functor.functor.map f).app n) :=
        congrArg (fun t => t.app n) (i.hom.naturality f)
      rw [Functor.map_comp, Category.assoc, h₁, reassoc_of% h₂, ← Functor.map_comp]
  have hi (m : M.carrier) (n : N.carrier) : IsIso (γ.app ((c.functor.functor.obj m).obj n)) := by
    rw [hγ]
    infer_instance
  have := c.isRelativeDeligneProduct.isIso_of_isIso_app hP hH hF γ hi
  refine ⟨asIso γ, fun m n => ?_, fun θ hθ => ?_⟩
  · simp [hγ, i, natIso]
  · refine Iso.ext (c.isRelativeDeligneProduct.natTrans_ext hP hH hF fun m n => ?_)
    rw [← cancel_mono (c.endProdIso F G m n).hom, hθ]
    simp [hγ, i, natIso]

/-- **Deligne tensor products of endofunctors.** A functor `H` is a Deligne tensor product of `F`
and `G`, in the sense of `CategoryTheory.Abelian.IsDeligneTensorOfFunctors`, exactly when the
composite is a Deligne tensor product over the field and `H` is isomorphic to the chosen functor
`TensorCat.FinBimodCat.Composite.endProd`. -/
theorem isDeligneTensorOfFunctors_iff (H : P.carrier ⥤ P.carrier) :
    IsDeligneTensorOfFunctors k c.functor.functor c.functor.functor F.toFunctor G.toFunctor H ↔
      IsDeligneTensorProduct k c.functor.functor ∧ Nonempty (H ≅ (c.endProd F G).toFunctor) := by
  refine ⟨fun h => ⟨h.source, ?_⟩, fun ⟨hT, ⟨θ⟩⟩ => ?_⟩
  · obtain ⟨e⟩ := h.nonempty_iso
    exact (existsUnique_iso c F G h.source h.isRightExactLinear e).exists.nonempty
  · exact ⟨hT, hT, F.isRightExactLinear, G.isRightExactLinear,
      (c.endProd F G).isRightExactLinear.of_iso θ.symm,
      ⟨Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso θ) ≪≫ natIso c F G⟩⟩

/-- **Deligne tensor products of endofunctors over vector spaces.** If the middle category is the
category of vector spaces, a functor `H` is a Deligne tensor product of `F` and `G`, in the sense of
`CategoryTheory.Abelian.IsDeligneTensorOfFunctors`, exactly when it is isomorphic to the chosen
functor `TensorCat.FinBimodCat.Composite.endProd`. -/
theorem isDeligneTensorOfFunctors_vect_iff {A C : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) C}
    {P : FinBimodCat k A C} (c : Composite M N P) (F : M ⟶ M) (G : N ⟶ N)
    (H : P.carrier ⥤ P.carrier) :
    IsDeligneTensorOfFunctors k c.functor.functor c.functor.functor F.toFunctor G.toFunctor H ↔
      Nonempty (H ≅ (c.endProd F G).toFunctor) :=
  (isDeligneTensorOfFunctors_iff c F G H).trans (and_iff_right c.isDeligneTensorProduct_vect)

end Published.Links.EndofunctorProduct
