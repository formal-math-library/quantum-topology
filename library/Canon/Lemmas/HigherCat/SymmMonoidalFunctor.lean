import Canon.Bordism.Higher.BoundaryTheory
import Canon.HigherCat.LaxArrow
import Canon.HigherCat.SymmMonoidalFunctor
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.MonoidalFunctorCategory

/-!
# Symmetric monoidal functors are the morphisms of a localisation

Calaque and Scheimbauer, Definition 3.6, obtain the `(∞, 1)`-category of symmetric monoidal complete
n-fold Segal spaces by inverting the levelwise weak homotopy equivalences, and call its 1-morphisms
symmetric monoidal functors.  Its homotopy category is the localisation of the category of symmetric
monoidal complete n-fold Segal spaces and strict maps at these equivalences.  Up to equivalence the
symmetric monoidal functors `HigherCat.SymmMonoidalFunctor A B` are the morphisms of the
localisation.

## Main definitions and results

* `HigherCat.SymmMonoidalInftyNCat n`: the category that is localised.
* `HigherCat.SymmMonoidalFunctor.exists_localizedHom`: the comparison.
-/

universe u v

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat (isEquivalentObj_iff_of_isCompleteNFoldSegal)
open Published3.VogtTheorem (levelwise)

/-- The category of symmetric monoidal complete n-fold Segal spaces and their strict maps, the
natural transformations of functors from Segal's category `Γ`. -/
abbrev SymmMonoidalInftyNCat (n : ℕ) :=
  ObjectProperty.FullSubcategory (@IsSymmetricMonoidalComplete.{u} n)

variable {n : ℕ}

/-- The morphisms of the localisation are the path components of the spaces of symmetric monoidal
functors, and composition with a strict map in front is restriction. -/
theorem symmMonoidalFun.exists_equiv_precomp {H : Type*} [Category* H]
    (L : SymmMonoidalInftyNCat.{u} n ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.hom.app m).app k)]
    (B : SymmMonoidalInftyNCat.{u} n) :
    ∃ e : ∀ A : SymmMonoidalInftyNCat n,
        (L.obj A ⟶ L.obj B) ≃ SSet.π₀ (symmMonoidalFun A.obj B.obj).core,
      (∀ (A : SymmMonoidalInftyNCat n) (f : A ⟶ B),
        e A (L.map f) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans f.hom)) ∧
      ∀ {A A' : SymmMonoidalInftyNCat n} (f : A ⟶ A') (m : L.obj A' ⟶ L.obj B),
        e A (L.map f ≫ m) = SSet.mapπ₀ ((symmMonoidalFun.precomp f.hom B.obj).app _) (e A' m) := by
  let U := ObjectProperty.ι (@IsSymmetricMonoidalComplete.{u} n) ⋙ Functor.uncurry
  have h : (levelwise _).inverseImage U =
      fun _ _ f => ∀ m k, IsWeakEquivalence ((f.hom.app m).app k) := by
    ext A A' f
    exact ⟨fun h m k => h (m, k), fun h d => h d.1 d.2⟩
  have : L.IsLocalization ((levelwise _).inverseImage U) := by rwa [h]
  obtain ⟨e, he, he'⟩ := Checks.DiagramLocalization.exists_equiv isReplete_symmetricMonoidal L B
  let r A := coherentNat.precomp (fst (U.obj A)
    (CategoryTheory.Prod.snd SegalGamma _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (U.obj B)
  refine ⟨fun A => (e A).trans (Equiv.ofBijective (SSet.mapπ₀ (r A))
    (isWeakEquivalence_of_isIso (r A)).bijective_mapπ₀), fun A f => ?_, fun {A A'} f m => ?_⟩
  · exact (congrArg (SSet.mapπ₀ (r A)) (he f)).trans
      (congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _))
  · have hr : coherentNat.precomp (U.map f) (U.obj B) ≫ r A =
        r A' ≫ (symmMonoidalFun.precomp f.hom B.obj).app (op (zeroIndex n)) :=
      (coherentNat.precomp_comp _ _ _).symm.trans ((congrArg (coherentNat.precomp · _)
        (whiskerRight_fst _ _).symm).trans (coherentNat.precomp_comp _ _ _))
    exact (congrArg (SSet.mapπ₀ (r A)) (he' f m)).trans ((SSet.mapπ₀_comp_apply _ _ _).symm.trans
      ((congrArg (fun t => SSet.mapπ₀ t _) hr).trans (SSet.mapπ₀_comp_apply _ _ _)))

/-- **Symmetric monoidal functors are the morphisms of the localisation.**  Let `L` invert the
levelwise weak homotopy equivalences of symmetric monoidal complete n-fold Segal spaces.  Every
symmetric monoidal functor `F` from `A` to `B` has a class, a morphism from `L A` to `L B`, and
every morphism is the class of one.  Two symmetric monoidal functors have one class exactly when
they are equivalent objects of the `(∞, n)`-category of symmetric monoidal functors.  The class of a
natural transformation is its image under `L`, and composition of `F` with natural transformations
on either side goes to composition in the localisation. -/
theorem SymmMonoidalFunctor.exists_localizedHom {H : Type*} [Category.{v} H]
    (L : SymmMonoidalInftyNCat.{u} n ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.hom.app m).app k)] :
    ∃ c : ∀ A B : SymmMonoidalInftyNCat n,
        SymmMonoidalFunctor A.obj B.obj → (L.obj A ⟶ L.obj B),
      (∀ A B : SymmMonoidalInftyNCat n, Function.Surjective (c A B)) ∧
      (∀ (A B : SymmMonoidalInftyNCat n) (F F' : SymmMonoidalFunctor A.obj B.obj),
        c A B F = c A B F' ↔ IsEquivalentObj (symmMonoidalFun A.obj B.obj) F F') ∧
      (∀ (A B : SymmMonoidalInftyNCat n) (f : A ⟶ B),
        c A B (symmMonoidalFun.ofNatTrans f.hom) = L.map f) ∧
      (∀ (A A' B : SymmMonoidalInftyNCat n) (f : A ⟶ A') (F : SymmMonoidalFunctor A'.obj B.obj),
        c A B (objMap (symmMonoidalFun.precomp f.hom B.obj) F) = L.map f ≫ c A' B F) ∧
      ∀ (A B B' : SymmMonoidalInftyNCat n) (F : SymmMonoidalFunctor A.obj B.obj) (g : B ⟶ B'),
        c A B' (symmMonoidalFun.postcompObj g.hom F) = c A B F ≫ L.map g := by
  choose e he he' using fun B => symmMonoidalFun.exists_equiv_precomp L B
  refine ⟨fun A B F => (e B A).symm (SSet.π₀.mk F), fun A B g => ?_, fun A B F F' => ?_,
    fun A B f => (e B A).symm_apply_eq.2 (he B A f).symm, fun A A' B f F => ?_,
    fun A B B' F g => ?_⟩
  · obtain ⟨F, hF⟩ := (e B A g).mk_surjective
    exact ⟨F, (congrArg (e B A).symm hF).trans ((e B A).symm_apply_apply g)⟩
  · exact ((e B A).symm.injective.eq_iff).trans (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun A.obj (B := B.obj) B.property.2)
        F F').symm
  · exact (e B A).symm_apply_eq.2 (Eq.trans (he' B f _)
      (congrArg (SSet.mapπ₀ _) ((e B A').apply_symm_apply (SSet.π₀.mk F)))).symm
  let p (A : SymmMonoidalInftyNCat n) : (symmMonoidalFun A.obj B.obj).core ⟶
      (symmMonoidalFun A.obj B'.obj).core := coherentNat.postcomp _ (Functor.uncurry.map g.hom)
  have hp {A A' : SymmMonoidalInftyNCat n} (f : A ⟶ A') :
      p A' ≫ (symmMonoidalFun.precomp f.hom B'.obj).app (op (zeroIndex n)) =
        (symmMonoidalFun.precomp f.hom B.obj).app (op (zeroIndex n)) ≫ p A :=
    coherentNat.precomp_postcomp _ _
  have h := Checks.LocalizedHom.app_map_eq L
    (fun _ _ f => ∀ (m : SegalGamma) k, IsWeakEquivalence ((f.hom.app m).app k))
    (F := yoneda.obj (L.obj B)) (G := yoneda.obj (L.obj B'))
    (fun A m => (e B' A).symm (SSet.mapπ₀ (p A) (e B A m))) (fun {A A'} f m => ?_)
    ((e B A).symm (SSet.π₀.mk F)) (𝟙 _)
  · have h₁ : e B B (𝟙 _) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans (𝟙 B.obj)) :=
      (congrArg (e B B) (L.map_id B).symm).trans (he B B (𝟙 B))
    have h₂ : (e B' B).symm (SSet.mapπ₀ (p B) (e B B (𝟙 _))) = L.map g := by
      refine (e B' B).symm_apply_eq.2 ((congrArg (SSet.mapπ₀ (p B)) h₁).trans ?_)
      refine Eq.trans (congrArg SSet.π₀.mk ?_) (he B' B g).symm
      refine (coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    refine Eq.trans (congrArg (e B' A).symm ?_) (h.trans (congrArg (_ ≫ ·) h₂))
    exact congrArg (SSet.mapπ₀ (p A)) (((congrArg (e B A) (Category.comp_id
      ((e B A).symm (SSet.π₀.mk F)))).trans ((e B A).apply_symm_apply _)).symm :
        SSet.π₀.mk F = _)
  · refine (e B' A).symm_apply_eq.2 (Eq.trans ?_ (he' B' f _).symm)
    refine (congrArg (SSet.mapπ₀ (p A)) (he' B f m)).trans ?_
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ _) ((e B' A').apply_symm_apply _).symm)
    exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans ((congrArg (fun t => SSet.mapπ₀ t _)
      (hp f).symm).trans (SSet.mapπ₀_comp_apply _ _ _))

end HigherCat
