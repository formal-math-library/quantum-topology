import Canon.Bridge.Proofs.TensorCat.TC.Composite

/-!
# Horizontal composites of bimodule functors in two versions

Bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'` induce a bimodule functor between the relative
tensor products of `M`, `N` and of `M'`, `N'`. `Canon.BimoduleFunctor.HorizontalComposite` records
the isomorphisms that exhibit a functor as the induced one for bimodule categories over all linear
monoidal categories, `TensorCat.FinBimodCat.Composite.IsInduced` says that there are such
isomorphisms for finite bimodule categories over finite tensor categories. There the two agree.

## Main results

* `Published2.Links.HorizontalComposite.horizontalCompositeEquiv`: horizontal composites are the
  isomorphisms that exhibit a functor as induced.
* `Published2.Links.HorizontalComposite.nonempty_horizontalComposite_iff`: a functor is a horizontal
  composite exactly if it is induced.
-/

universe w

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace Published2.Links.HorizontalComposite

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : Composite M N P} {c' : Composite M' N' P'} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}

/-- The laws of a horizontal composite, which use the lineators in one direction, imply those of an
induced functor, which use the other direction. -/
theorem isInducedIso_of_laws
    {e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (hl : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier),
      H.toFunctor.map ((c.functor.functor.map f).app n) ≫ (e m' n).hom =
        (e m n).hom ≫ (c'.functor.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n))
    (hr : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      H.toFunctor.map ((c.functor.functor.obj m).map g) ≫ (e m n').hom =
        (e m n).hom ≫ (c'.functor.functor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g))
    (hb : ∀ (m : M.carrier) (β : B.carrier) (n : N.carrier),
      H.toFunctor.map (c.functor.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom =
        (e (m ⊙ᵣ β) n).hom ≫
          (c'.functor.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom ≫
              (c'.functor.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n))
    (ha : ∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
      μₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
          H.toFunctor.map (μₗ (c.functor.functor.flip.obj n) a m) ≫ (e (a ⊙ₗ m) n).hom =
        a ⊴ₗ (e m n).hom ≫
          μₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫
            (c'.functor.functor.map (μₗ F.toFunctor a m)).app (G.toFunctor.obj n))
    (hc : ∀ (m : M.carrier) (n : N.carrier) (γ : C.carrier),
      μᵣ H.toFunctor ((c.functor.functor.obj m).obj n) γ ≫
          H.toFunctor.map (μᵣ (c.functor.functor.obj m) n γ) ≫ (e m (n ⊙ᵣ γ)).hom =
        (e m n).hom ⊵ᵣ γ ≫
          μᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) γ ≫
            (c'.functor.functor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n γ)) :
    c.IsInducedIso c' F G H e := by
  refine ⟨fun {m m' n n'} f g => ?_, fun m β n => ?_, fun a m n => ?_, fun m n γ => ?_⟩
  · rw [Functor.map_comp, Category.assoc, hr, reassoc_of% (hl f n)]
  · rw [reassoc_of% (hb m β n), ← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ]
    simp
  · have h : a ⊴ₗ (e m n).hom =
        (μₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
          H.toFunctor.map (μₗ (c.functor.functor.flip.obj n) a m) ≫ (e (a ⊙ₗ m) n).hom) ≫
            (c'.functor.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
              δₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) := by
      rw [ha]
      simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]
    rw [h]
    simp [← Functor.map_comp_assoc]
  · have h : (e m n).hom ⊵ᵣ γ =
        (μᵣ H.toFunctor ((c.functor.functor.obj m).obj n) γ ≫
          H.toFunctor.map (μᵣ (c.functor.functor.obj m) n γ) ≫ (e m (n ⊙ᵣ γ)).hom) ≫
            (c'.functor.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n γ) ≫
              δᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) γ := by
      rw [hc]
      simp [← Functor.map_comp_assoc]
    rw [h]
    simp [← Functor.map_comp_assoc]

variable (c c' F G H) in
/-- **Horizontal composites agree.** Let `c` and `c'` present `P` and `P'` as composites of finite
bimodule categories over finite tensor categories. To exhibit a bimodule functor `H : P ⟶ P'` as the
horizontal composite of `F` and `G` in the sense of `Canon.BimoduleFunctor.HorizontalComposite` is
to give isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` that exhibit it as induced in the sense of
`TensorCat.FinBimodCat.Composite.IsInducedIso`. -/
noncomputable def horizontalCompositeEquiv :
    Canon.BimoduleFunctor.HorizontalComposite c.toOther c'.toOther (toOtherFunctor F)
        (toOtherFunctor G) (toOtherFunctor H) ≃
      {e : ∀ (m : M.carrier) (n : N.carrier),
        H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
          (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) //
        c.IsInducedIso c' F G H e} where
  toFun h := ⟨h.iso, isInducedIso_of_laws h.naturality_left h.naturality_right h.balance
    h.leftAction h.rightAction⟩
  invFun e := c.toHorizontalComposite c' e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Let `T` and `T'` be relative tensor products of finite bimodule categories over finite tensor
categories. A bimodule functor `H` between them is a horizontal composite of `F` and `G` in the
sense of `Canon.BimoduleFunctor.HorizontalComposite` exactly if it is induced by `F` and `G` in the
sense of `TensorCat.FinBimodCat.Composite.IsInduced`. -/
theorem nonempty_horizontalComposite_iff
    {T : Canon.BimoduleBalancedFunctor k A.toOther.carrier B.toOther.carrier C.toOther.carrier
      M.toOther.carrier N.toOther.carrier P.toOther.carrier}
    (hT : T.toBalancedFunctor.IsRelativeTensor)
    {T' : Canon.BimoduleBalancedFunctor k A.toOther.carrier B.toOther.carrier C.toOther.carrier
      M'.toOther.carrier N'.toOther.carrier P'.toOther.carrier}
    (hT' : T'.toBalancedFunctor.IsRelativeTensor)
    (F : Canon.BimoduleFunctor k A.toOther.carrier B.toOther.carrier M.toOther.carrier
      M'.toOther.carrier)
    (G : Canon.BimoduleFunctor k B.toOther.carrier C.toOther.carrier N.toOther.carrier
      N'.toOther.carrier)
    (H : Canon.BimoduleFunctor k A.toOther.carrier C.toOther.carrier P.toOther.carrier
      P'.toOther.carrier) :
    Nonempty (Canon.BimoduleFunctor.HorizontalComposite T T' F G H) ↔
      (Composite.ofOther T hT).IsInduced (Composite.ofOther T' hT') (ofOtherFunctor F)
        (ofOtherFunctor G) (ofOtherFunctor H) :=
  (horizontalCompositeEquiv (Composite.ofOther T hT) (Composite.ofOther T' hT') (ofOtherFunctor F)
    (ofOtherFunctor G) (ofOtherFunctor H)).nonempty_congr.trans nonempty_subtype

end Published2.Links.HorizontalComposite
