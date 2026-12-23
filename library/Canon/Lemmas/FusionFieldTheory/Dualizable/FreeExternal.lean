/-
Freeness of rank one of external products of bimodule categories.
-/
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.TC.Product

/-!
# External products of free bimodule categories

An external product of bimodule categories that are free of rank one on `m` and on `n` is free
of rank one on `m ⊠ n`, and conversely a bimodule category is free when its product with the
unit bimodule category of `Vect` is.

* `FusionFieldTheory.Dualizable.externalLeftIso`, `FusionFieldTheory.Dualizable.externalRightIso`:
  the actions on a pure tensor, natural in both acting objects.
* `FusionFieldTheory.Dualizable.isEquivalence_actionLeft_external`: freeness of a product as a
  right module category.
* `FusionFieldTheory.Dualizable.isEquivalence_flip_obj_unit`: `m ↦ m ⊠ k` is an equivalence.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

section Product

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A₁ B₁}
  {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}

/-- The left action of a product on a pure tensor, natural in both acting objects. -/
noncomputable def externalLeftIso (X : FinBimodCat.ExternalProduct M N TA TB P) (m : M.carrier)
    (n : N.carrier) :
    MonoidalLeftAction.actionRight A₁.carrier m ⋙ X.functor ⋙
        (Functor.whiskeringLeft A₂.carrier N.carrier P.carrier).obj
          (MonoidalLeftAction.actionRight A₂.carrier n) ≅
      Functor.curry.obj TA.functor ⋙ (Functor.whiskeringRight A₂.carrier A.carrier P.carrier).obj
        (MonoidalLeftAction.actionRight A.carrier ((X.functor.obj m).obj n)) :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun b => X.leftIso a b m n) fun {b b'} g => by
      have h := X.leftIso_naturality (𝟙 a) g (𝟙 m) (𝟙 n)
      simp at h
      exact h)
    fun {a a'} f => by
      ext b
      have h := X.leftIso_naturality f (𝟙 b) (𝟙 m) (𝟙 n)
      simp at h
      exact h

/-- The right action of a product on a pure tensor, natural in both acting objects. -/
noncomputable def externalRightIso (X : FinBimodCat.ExternalProduct M N TA TB P) (m : M.carrier)
    (n : N.carrier) :
    MonoidalRightAction.actionLeft B₁.carrier m ⋙ X.functor ⋙
        (Functor.whiskeringLeft B₂.carrier N.carrier P.carrier).obj
          (MonoidalRightAction.actionLeft B₂.carrier n) ≅
      Functor.curry.obj TB.functor ⋙ (Functor.whiskeringRight B₂.carrier B.carrier P.carrier).obj
        (MonoidalRightAction.actionLeft B.carrier ((X.functor.obj m).obj n)) :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun b => X.rightIso m n a b) fun {b b'} g => by
      have h := X.rightIso_naturality (𝟙 m) (𝟙 n) (𝟙 a) g
      simp at h
      exact h)
    fun {a a'} f => by
      ext b
      have h := X.rightIso_naturality (𝟙 m) (𝟙 n) f (𝟙 b)
      simp at h
      exact h

/-- A product of right module categories free of rank one is free of rank one. -/
theorem isEquivalence_actionLeft_external (X : FinBimodCat.ExternalProduct M N TA TB P)
    (m : M.carrier) [(MonoidalRightAction.actionLeft B₁.carrier m).IsEquivalence] (n : N.carrier)
    [(MonoidalRightAction.actionLeft B₂.carrier n).IsEquivalence] :
    (MonoidalRightAction.actionLeft B.carrier ((X.functor.obj m).obj n)).IsEquivalence :=
  TB.isDeligneTensorProduct.isEquivalence_of_postcomp _ (P.rightAction_bilinear.2 _)
    ((X.isDeligneTensorProduct.precomp_of_isEquivalence _ (M.rightAction_bilinear.2 m) _
      (N.rightAction_bilinear.2 n)).of_iso (externalRightIso X m n))

end Product

/-- In a Deligne tensor product with `Vect` as second factor, `m ↦ m ⊠ k` is an equivalence. -/
theorem isEquivalence_flip_obj_unit {M : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [IsFiniteAbelian k M] {P : Type (w + 1)} [Category.{w} P] [Preadditive P]
    [Linear k P] {T : M ⥤ FGModuleCat.{w} k ⥤ P} (hT : IsDeligneTensorProduct k T) :
    (T.flip.obj (𝟙_ (FGModuleCat.{w} k))).IsEquivalence := by
  obtain ⟨T₀, hT₀, ⟨u⟩⟩ := IsFiniteAbelian.exists_vectTensoring k M
  obtain ⟨e, -, ⟨φ⟩⟩ := (isDeligneTensorProduct_of_unitIso u hT₀
    (inferInstance : IsFiniteAbelian k M).abelian).exists_equivalence hT
  exact Functor.isEquivalence_of_iso ((Functor.leftUnitor e.functor).symm ≪≫
    Functor.isoWhiskerRight u.symm e.functor ≪≫
    ((flipFunctor M (FGModuleCat.{w} k) P).mapIso φ).app (𝟙_ (FGModuleCat.{w} k)))

end FusionFieldTheory.Dualizable
