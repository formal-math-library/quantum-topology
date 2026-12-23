import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.ArrowClasses

/-!
# Labels and invertible cells

* `isCompleteNFoldSegal_oneHom`: the space of 1-morphisms between two labelled objects is complete.
* `oneClass`: the class of the 1-morphism of a bimodule category, in the homotopy category of
  `A⟨1⟩`.
* `oneClass_regular`: the class of a tensor category as a bimodule category over itself is the
  identity.
* `threeFunctor`: the bimodule functors between two bimodule categories, as a functor to the
  homotopy category of the space of 2-morphisms between their labels.
* `exists_compositionFunctor_iso`: Composition of the labels of two bimodule functors is the label
  of their composite, naturally in bimodule transformations of both.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- The space of 1-morphisms between two labelled objects is complete. -/
theorem isCompleteNFoldSegal_oneHom (C D : FinTensorCat.{w, w, w + 1} k) :
    IsCompleteNFoldSegal (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) :=
  isCompleteNFoldSegal_homSpace P.complete _ _

end FusionFieldTheory

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {B C D : FinTensorCat.{w, w, w + 1} k}

/-! ### 1-morphisms -/

/-- The class of the 1-morphism of a bimodule category, in the homotopy category of `A⟨1⟩`. -/
noncomputable def oneClass (M : FinBimodCat k C D) :
    (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj D) :=
  hoCat.homMk (P.one M)

/-- The class of a tensor category as a bimodule category over itself is the identity. -/
theorem oneClass_regular (C : FinTensorCat.{w, w, w + 1} k) :
    oneClass P (FinBimodCat.regular C) = 𝟙 (hoCat.mk (P.obj C)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.one_regular C)).trans (hoCat.homMk_idHom _)

/-! ### 2-morphisms -/

/-! ### 3-morphisms -/

/-- The bimodule functors between two bimodule categories, as a functor to the homotopy category
of the space of 2-morphisms between their labels. -/
noncomputable def threeFunctor (M N : FinBimodCat k C D) :
    (M ⟶ N) ⥤ hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) where
  obj f := hoCat.mk (P.two f)
  map η := hoCat.homMk (P.three η)
  map_id f := (hoCat.homMk_eq_of_isEquivalentObj (P.three_id f)).trans (hoCat.homMk_idHom _)
  map_comp η θ := (hoCat_homMk_comp_of_isCompositeArrow (P.three_comp η θ)).symm

/-- Distinct bimodule transformations have distinct classes. -/
instance faithful_threeFunctor (M N : FinBimodCat k C D) : (threeFunctor P M N).Faithful where
  map_injective {_ _ η θ} h :=
    P.three_injective η θ ((homMk_eq_iff
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C D) _ _)).1 h)

/-- Every class of 3-morphisms is that of a bimodule transformation. -/
instance full_threeFunctor (M N : FinBimodCat k C D) : (threeFunctor P M N).Full where
  map_surjective {_ _} φ := by
    obtain ⟨a, rfl⟩ :=
      exists_homMk_eq (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C D) _ _) φ
    obtain ⟨η, hη⟩ := P.three_surjective a
    exact ⟨η, hoCat.homMk_eq_of_isEquivalentObj hη⟩

/-- Every object of the homotopy category of 2-morphisms is isomorphic to a labelled one. -/
instance essSurj_threeFunctor (M N : FinBimodCat k C D) : (threeFunctor P M N).EssSurj where
  mem_essImage x := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
    obtain ⟨f, hf⟩ := P.two_essSurj x
    exact ⟨f, HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hf⟩

/-- The bimodule functors between two bimodule categories and their transformations are
equivalent to the homotopy category of the space of 2-morphisms. -/
theorem isEquivalence_threeFunctor (M N : FinBimodCat k C D) :
    (threeFunctor P M N).IsEquivalence where

end FusionFieldTheory

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

namespace FusionFieldTheory

open CategoryTheory Bicategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- Composition of the labels of two bimodule functors is the label of their composite, naturally
in bimodule transformations of both. -/
theorem exists_compositionFunctor_iso (M N Q : FinBimodCat k C D) :
    ∃ e : ∀ (f : M ⟶ N) (g : N ⟶ Q),
        (Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
          (isCompleteNFoldSegal_oneHom P C D)).obj
            ((threeFunctor P M N).obj f, (threeFunctor P N Q).obj g) ≅
          (threeFunctor P M Q).obj (f ≫ g),
      ∀ {f f' : M ⟶ N} {g g' : N ⟶ Q} (a : f ⟶ f') (b : g ⟶ g'),
        (Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
          (isCompleteNFoldSegal_oneHom P C D)).map
            (Prod.mkHom ((threeFunctor P M N).map a) ((threeFunctor P N Q).map b)) ≫
              (e f' g').hom =
          (e f g).hom ≫ (threeFunctor P M Q).map ((a ▷ g) ≫ (f' ◁ b)) := by
  obtain ⟨t, ht⟩ := P.three_hcomp M N Q
  obtain ⟨i, j, l, hu⟩ := exists_natIso_of_isNaturalCompositeAt ht
  let c := Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
    (isCompleteNFoldSegal_oneHom P C D)
  let η := Core.compositionFunctorIso (P.one M) (P.one N) (P.one Q)
    (isCompleteNFoldSegal_oneHom P C D)
  refine ⟨fun f g => c.mapIso (Iso.prod (i (f, g)).symm (j (f, g)).symm) ≪≫
    η.app (hoCat.mk (t (f, g))) ≪≫ l (f, g), fun {f f' g g'} a b => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hu (τ := (f, g)) (τ' := (f', g')) (a, b)
  have e₁ : hoCat.homMk (P.three a) ≫ (i (f', g')).inv =
      (i (f, g)).inv ≫ (hoCat.map ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).compFirst
        (P.one M) (P.one N) (P.one Q))).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have e₂ : hoCat.homMk (P.three b) ≫ (j (f', g')).inv =
      (j (f, g)).inv ≫ (hoCat.map ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).compSecond
        (P.one M) (P.one N) (P.one Q))).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  have e₀ : Prod.mkHom ((threeFunctor P M N).map a) ((threeFunctor P N Q).map b) ≫
        (Iso.prod (i (f', g')).symm (j (f', g')).symm).hom =
      (Iso.prod (i (f, g)).symm (j (f, g)).symm).hom ≫ (Core.witnessPair _ _ _).map u :=
    Prod.ext e₁ e₂
  have nat : (Core.witnessPair _ _ _ ⋙ c).map u ≫ η.hom.app _ =
      η.hom.app _ ≫ _ := η.hom.naturality u
  refine ((c.map_comp_assoc _ _ _).symm.trans ((congrArg (c.map · ≫ _) e₀).trans
    (c.map_comp_assoc _ _ _))).trans ((congrArg (c.map _ ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (l (f', g')).hom) nat).trans
    ((Category.assoc _ _ _).trans ((congrArg (η.hom.app _ ≫ ·) h₃).trans
      (Category.assoc _ _ _).symm)))

end FusionFieldTheory

end FurtherTheory.FusionLoops
