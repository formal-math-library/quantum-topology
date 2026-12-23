/-
Transformations induced on composites from the first factor alone.
-/
import Canon.Lemmas.TensorCat.InducedDiagramUniverse
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms

/-!
# Induced functors with a fixed second factor

Bimodule functors of the first factors of two composites induce functors of the composites once a
functor of the second factors is fixed, and transformations of the first factors induce
transformations, linearly.

* `FusionFieldTheory.Boundary.exists_inducedLinearMap`: the induced transformation is linear.
* `FusionFieldTheory.Boundary.exists_inducedFunctor`: **the functor with a fixed second factor.**
-/

open CategoryTheory Bicategory TensorCat TensorCat.SubThreeCat

universe w

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
  {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
  {e : ∀ (m : M.carrier) (n : N.carrier),
    H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e' : ∀ (m : M.carrier) (n : N.carrier),
    H'.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}

/-- A transformation between composites is determined by the two that induce it. -/
theorem inducedTransformation_unique {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'}
    (h : IsInducedTransformation c c' e e' α β γ)
    (h' : IsInducedTransformation c c' e e' α β γ') : γ = γ' := by
  refine BimoduleFunctor.hom_ext (c.isRelativeDeligneProduct.natTrans_ext
    P'.isFiniteAbelian.abelian H.isRightExactLinear H'.isRightExactLinear fun m n => ?_)
  rw [← cancel_mono (e' m n).hom, h.2.2 m n, h'.2.2 m n]

/-- The induced transformation is linear in that of the first factor. -/
theorem exists_inducedLinearMap (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e') (β : G ⟶ G') :
    ∃ L : (F ⟶ F') →ₗ[k] (H ⟶ H'), ∀ α, IsInducedTransformation c c' e e' α β (L α) := by
  choose γ hγ using fun α => he.exists_hom he' α β
  have hT : ∀ α, IsInducedTransformation c c' e e' α β (γ α) := fun α => ⟨he, he', hγ α⟩
  refine ⟨{ toFun := γ, map_add' := fun α α' => ?_, map_smul' := fun r α => ?_ }, hT⟩
  · refine inducedTransformation_unique (hT _) ⟨he, he', fun m n => ?_⟩
    have := (c'.functor.isRightExactBilinear.2 (G.toFunctor.obj n)).1
    have hadd := (c'.functor.functor.flip.obj (G.toFunctor.obj n)).map_add
      (f := α.1.app m) (g := α'.1.app m)
    simp only [FinBimodCat.add₂_val_app, Preadditive.add_comp, hγ]
    rw [show (c'.functor.functor.map (α.1.app m + α'.1.app m)).app (G.toFunctor.obj n) = _ from
      hadd]
    simp [Preadditive.add_comp, Preadditive.comp_add]
  · refine inducedTransformation_unique (hT _) ⟨he, he', fun m n => ?_⟩
    have := (c'.functor.isRightExactBilinear.2 (G.toFunctor.obj n)).2.1
    have hsmul := (c'.functor.functor.flip.obj (G.toFunctor.obj n)).map_smul r (α.1.app m)
    simp only [RingHom.id_apply, FinBimodCat.smul₂_val_app, Linear.smul_comp, hγ]
    rw [show (c'.functor.functor.map (r • α.1.app m)).app (G.toFunctor.obj n) = _ from hsmul]
    simp [Linear.smul_comp, Linear.comp_smul]

variable (c c')

/-- With a functor `g` of the second factors fixed, the functors of the first factors induce,
additively, functors of the composites. -/
theorem exists_inducedFunctor (g : N ⟶ N') :
    ∃ I : (M ⟶ M') ⥤ (P ⟶ P'), I.Additive ∧ ∀ d : M ⟶ M', c.IsInduced c' d g (I.obj d) := by
  have hI : ∀ d : M ⟶ M', ∃ X, c.IsInduced c' d g X := fun d =>
    c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
      c.isBimoduleBalanced c'.isBimoduleBalanced P.leftAction_bilinear.1
      P.rightAction_bilinear.1 P'.leftAction_bilinear.1 P'.rightAction_bilinear.1 d g
  choose X u hu using hI
  let T : (M ⟶ M') → InducedTriple c c' := fun d => ⟨d, g, X d, u d, hu d⟩
  choose L hL using fun d d' : M ⟶ M' => exists_inducedLinearMap (hu d) (hu d') (𝟙 g)
  let I : (M ⟶ M') ⥤ (P ⟶ P') :=
    { obj := X
      map := fun {d d'} h => L d d' h
      map_id := fun d => inducedTransformation_unique (hL d d (𝟙 d))
        (InducedTriple.Hom.isInduced (𝟙 (T d)))
      map_comp := fun {d d' d''} h h' => by
        refine inducedTransformation_unique (hL d d'' (h ≫ h')) ?_
        let a : T d ⟶ T d' := ⟨h, 𝟙 g, L d d' h, hL d d' h⟩
        let a' : T d' ⟶ T d'' := ⟨h', 𝟙 g, L d' d'' h', hL d' d'' h'⟩
        have := (a ≫ a').isInduced
        rwa [show (a ≫ a').right = 𝟙 g from Category.id_comp (𝟙 g)] at this }
  exact ⟨I, ⟨fun {d d' h h'} => map_add (L d d') h h'⟩, fun d => ⟨u d, hu d⟩⟩

end FusionFieldTheory.Boundary
