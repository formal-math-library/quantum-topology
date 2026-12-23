import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.Checks.Localization.Values
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.EvaluationFamily

/-!
# The universal property of the symmetric monoidal functors

A symmetric monoidal `(∞, n)`-category is a functor from Segal's category `Γ` to
`(∞, n)`-categories, and a symmetric monoidal functor is a morphism of the `(∞, 1)`-category of
these functors (Calaque and Scheimbauer, Definition 3.6).  Its isomorphism classes are the morphisms
of the category of strict functors with the levelwise weak homotopy equivalences inverted.

The `(∞, n)`-category of symmetric monoidal functors from `A` to `B` is characterised by a universal
property, as the one of all functors (Lurie, Notation 2.4.1 and Variant 2.4.3): for every
`(∞, n)`-category `E` the isomorphism classes of functors from `E` to it are the isomorphism classes
of functors from `E × A` to `B` that are symmetric monoidal in `A`, the morphisms from the levelwise
product of the constant functor `E` with `A` to `B`.

## Main results

* `HigherCat.symmMonoidalFun.exists_equiv_monoidalFunctors`: the universal property.
* `HigherCat.symmMonoidalFun.exists_equiv_monoidalClasses`: the objects.
* `HigherCat.symmMonoidalFun.exists_equiv_evalAt`: evaluation at a cell.
* `HigherCat.symmMonoidalFun.exists_equiv_evalObj`: evaluation at an object.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Checks.DiagramLocalization (IsReplete)
open FurtherTheory.FusionLoops.HigherCat (isSymmetricMonoidal_iff_of_levelwise)
open FurtherTheorems.TangleHypothesis (exists_equiv_coherentHom toSpaces)
open Published3.VogtTheorem (levelwise)

namespace HigherCat

variable {n : ℕ}

variable {J : Type} [SmallCategory J]

/-- A levelwise weak homotopy equivalence out of a diagram of n-uple simplicial spaces, written as
one diagram of simplicial sets, is one of diagrams of n-uple simplicial spaces. -/
theorem exists_hom_curry {A : J ⥤ NUpleSimplicialSpace.{u} n}
    {Z : J × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (f : Functor.uncurry.obj A ⟶ Z)
    (hf : ∀ d, IsWeakEquivalence (f.app d)) :
    ∃ α : A ⟶ Functor.curry.obj Z, ∀ j k, IsWeakEquivalence ((α.app j).app k) :=
  ⟨Functor.currying.unitIso.hom.app A ≫ Functor.curry.map f, fun j k =>
    (isWeakEquivalence_of_isIso (((Functor.currying.unitIso.hom.app A).app j).app k)).comp
      (hf (j, k))⟩

/-- A diagram of `(∞, n)`-categories as one diagram of simplicial sets. -/
abbrev InftyNCat.flatten (n : ℕ) (J : Type) [SmallCategory J] :
    (J ⥤ InftyNCat.{u} n) ⥤ J × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (toSpaces n) ⋙ Functor.uncurry

/-- The diagrams of `(∞, n)`-categories are closed under levelwise weak homotopy equivalences. -/
theorem InftyNCat.isReplete_flatten : IsReplete (InftyNCat.flatten.{u} n J) where
  kanComplex A d := (A.obj d.1).property.2.1 d.2.unop
  exists_iso {A Z} f hZ hf :=
    have ⟨α, hα⟩ := exists_hom_curry f hf
    ⟨ObjectProperty.lift _ (Functor.curry.obj Z) fun j =>
      (isCompleteNFoldSegal_iff_of_isWeakEquivalence (α.app j) (hα j)
        (fun k => (A.obj j).property.2.1 k.unop) fun k => hZ (j, k)).1 (A.obj j).property,
      ⟨Functor.currying.counitIso.app Z⟩⟩

/-- The levelwise weak homotopy equivalences of diagrams. -/
theorem InftyNCat.inverseImage_flatten : (levelwise _).inverseImage (InftyNCat.flatten.{u} n J) =
    fun _ _ f => ∀ j k, IsWeakEquivalence ((f.app j).hom.app k) := by
  ext A A' f
  exact ⟨fun h j k => h (j, k), fun h d => h d.1 d.2⟩

/-- The products of `(∞, n)`-categories with a diagram as products of diagrams of simplicial
sets. -/
def InftyNCat.flattenProdIso (A : J ⥤ InftyNCat.{u} n) :
    (Functor.const J ⋙ tensorRight A) ⋙ InftyNCat.flatten n J ≅ toSpaces n ⋙
      (Functor.whiskeringLeft _ _ SSet.{u}).obj (CategoryTheory.Prod.snd J _) ⋙
        tensorLeft ((InftyNCat.flatten n J).obj A) :=
  NatIso.ofComponents (fun E => NatIso.ofComponents (fun d => β_ (E.obj.obj d.2) _)
    fun {d d'} f => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp) fun f =>
        NatTrans.ext (funext fun d => by
          change f.hom.app d.2 ▷ _ ≫ (β_ _ _).hom = (β_ _ _).hom ≫ _ ◁ _
          simp)

/-- **The universal property of the symmetric monoidal functors.** -/
theorem symmMonoidalFun.exists_equiv_monoidalFunctors {H H' : Type*} [Category* H] [Category* H']
    (L : InftyNCat.{u} n ⥤ H) [L.IsLocalization fun _ _ f => ∀ k, IsWeakEquivalence (f.hom.app k)]
    (L' : (SegalGamma ⥤ InftyNCat.{u} n) ⥤ H')
    [L'.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.app m).hom.app k)]
    (A B : SegalGamma ⥤ InftyNCat.{u} n) :
    ∃ (hX : IsCompleteNFoldSegal
        (symmMonoidalFun (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)))
      (e : ∀ E, (L.obj E ⟶ L.obj ⟨_, hX⟩) ≃ (L'.obj ((Functor.const _).obj E ⊗ A) ⟶ L'.obj B)),
      ∀ {E E' : InftyNCat.{u} n} (f : E ⟶ E') (F : L.obj E' ⟶ L.obj ⟨_, hX⟩),
        e E (L.map f ≫ F) = L'.map ((Functor.const _).map f ▷ A) ≫ e E' F := by
  have : L.IsLocalization ((levelwise _).inverseImage (toSpaces n)) := ‹L.IsLocalization _›
  have : L'.IsLocalization ((levelwise _).inverseImage (InftyNCat.flatten n SegalGamma)) := by
    rwa [InftyNCat.inverseImage_flatten]
  have hX := Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun (A ⋙ toSpaces n)
    (B := B ⋙ toSpaces n) fun m => (B.obj m).property
  exact ⟨hX, exists_equiv_coherentHom L InftyNCat.isReplete_flatten L' hX
    (InftyNCat.flattenProdIso A)⟩

/-- The symmetric monoidal `(∞, n)`-categories are closed under levelwise weak homotopy
equivalences. -/
theorem isReplete_symmetricMonoidal : IsReplete
    (ObjectProperty.ι (@IsSymmetricMonoidalComplete.{u} n) ⋙ Functor.uncurry) where
  kanComplex A d := (A.property.2 d.1).2.1 d.2.unop
  exists_iso {A Z} f hZ hf :=
    have ⟨α, hα⟩ := exists_hom_curry f hf
    have hA := fun m (k : (Fin n → SimplexCategory)ᵒᵖ) => (A.property.2 m).2.1 k.unop
    ⟨⟨Functor.curry.obj Z, (isSymmetricMonoidal_iff_of_levelwise α hA (fun m k => hZ (m, k))
      hα).1 A.property.1, fun m => (isCompleteNFoldSegal_iff_of_isWeakEquivalence (α.app m) (hα m)
        (hA m) fun k => hZ (m, k)).1 (A.property.2 m)⟩, ⟨Functor.currying.counitIso.app Z⟩⟩

/-- **Evaluation at a cell is the value there.**  Let `Q` be the extension to the localisation of
the functor that sends a symmetric monoidal `(∞, n)`-category to the homotopy classes of its cells
of multi-index `k`.  On path components `symmMonoidalFun.evalAt B k p` sends the object of
`symmMonoidalFun A B` that a symmetric monoidal functor `F` gives to the class of `F(p)`. -/
theorem symmMonoidalFun.exists_equiv_evalAt {H : Type*} [Category* H]
    (L : ObjectProperty.FullSubcategory (@IsSymmetricMonoidalComplete.{u} n) ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.hom.app m).app k)]
    (A B : ObjectProperty.FullSubcategory (@IsSymmetricMonoidalComplete.{u} n))
    (k : (Fin n → SimplexCategory)ᵒᵖ) {Q : H ⥤ Type u}
    (q : L ⋙ Q ≅ ObjectProperty.ι _ ⋙ (evaluation _ _).obj (1 : ℕ) ⋙
      (evaluation _ _).obj k ⋙ SSet.π₀Functor) :
    ∃ e : (L.obj A ⟶ L.obj B) ≃ SSet.π₀ (symmMonoidalFun A.obj B.obj).core,
      (∀ f : A ⟶ B, e (L.map f) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans f.hom)) ∧
      ∀ F (p : ((A.obj.obj (1 : ℕ)).obj k) _⦋0⦌),
        SSet.mapπ₀ (symmMonoidalFun.evalAt B.obj k p) (e F) =
          q.hom.app B (Q.map F (q.inv.app A (SSet.π₀.mk p))) := by
  let U := ObjectProperty.ι (@IsSymmetricMonoidalComplete.{u} n) ⋙ Functor.uncurry
  have h : (levelwise _).inverseImage U =
      fun _ _ f => ∀ m k, IsWeakEquivalence ((f.hom.app m).app k) := by
    ext A A' f
    exact ⟨fun h m k => h (m, k), fun h d => h d.1 d.2⟩
  have : L.IsLocalization ((levelwise _).inverseImage U) := by rwa [h]
  obtain ⟨e, he, he'⟩ := Checks.DiagramLocalization.exists_equiv isReplete_symmetricMonoidal L B
  let r := coherentNat.precomp (fst (U.obj A)
    (CategoryTheory.Prod.snd SegalGamma _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (U.obj B)
  refine ⟨(e A).trans (Equiv.ofBijective (SSet.mapπ₀ r)
    (isWeakEquivalence_of_isIso r).bijective_mapπ₀), fun f => (congrArg (SSet.mapπ₀ r) (he f)).trans
      (congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _)), fun F p => ?_⟩
  have h₁ : e B (𝟙 _) = SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)) := by
    rw [← L.map_id, he, U.map_id]
  refine Eq.trans ?_ (Checks.DiagramLocalization.mapπ₀_evalAt_eq (U := U)
    (((1 : ℕ), k) : SegalGamma × _) L ((levelwise _).inverseImage U) (fun a => e a) h₁ he' q F p)
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans
    (congrArg (fun t => SSet.mapπ₀ t (e A F)) (coherentNat.precomp_evalAt _ _ _))

/-- **Evaluation at an object is the value there.**  Let `Q` be the extension to the localisation of
the functor that sends a symmetric monoidal `(∞, n)`-category to the isomorphism classes of its
objects.  On path components `symmMonoidalFun.evalObj B p` sends the object of `symmMonoidalFun A B`
that a symmetric monoidal functor `F` gives to the class of `F(p)`. -/
theorem symmMonoidalFun.exists_equiv_evalObj {H : Type*} [Category* H]
    (L : ObjectProperty.FullSubcategory (@IsSymmetricMonoidalComplete.{u} n) ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.hom.app m).app k)]
    (A B : ObjectProperty.FullSubcategory (@IsSymmetricMonoidalComplete.{u} n)) {Q : H ⥤ Type u}
    (q : L ⋙ Q ≅ ObjectProperty.ι _ ⋙ (evaluation _ _).obj (1 : ℕ) ⋙
      (evaluation _ _).obj (op (zeroIndex n)) ⋙ SSet.π₀Functor) :
    ∃ e : (L.obj A ⟶ L.obj B) ≃ SSet.π₀ (symmMonoidalFun A.obj B.obj).core,
      (∀ f : A ⟶ B, e (L.map f) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans f.hom)) ∧
      ∀ F (p : (A.obj.obj (1 : ℕ)).Obj), SSet.mapπ₀ (symmMonoidalFun.evalObj B.obj p) (e F) =
        q.hom.app B (Q.map F (q.inv.app A (SSet.π₀.mk p))) := by
  obtain ⟨e, he, he'⟩ := exists_equiv_evalAt L A B (op (zeroIndex n)) q
  refine ⟨e, he, fun F p => ?_⟩
  rw [symmMonoidalFun.evalObj_eq]
  exact he' F p

/-- **The objects are the symmetric monoidal functors**: the path components of the space of objects
of `symmMonoidalFun A B` are the isomorphism classes of symmetric monoidal functors from `A` to `B`,
and the class of a natural transformation goes to the object it gives. -/
theorem symmMonoidalFun.exists_equiv_monoidalClasses {H : Type*} [Category* H]
    (L : ObjectProperty.FullSubcategory (@IsSymmetricMonoidalComplete.{u} n) ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.hom.app m).app k)]
    (A B : ObjectProperty.FullSubcategory (@IsSymmetricMonoidalComplete.{u} n)) :
    ∃ e : (L.obj A ⟶ L.obj B) ≃ SSet.π₀ (symmMonoidalFun A.obj B.obj).core,
      ∀ f : A ⟶ B, e (L.map f) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans f.hom) :=
  have ⟨e, he, _⟩ := exists_equiv_evalObj L A B (Localization.fac
    (W := fun _ _ f => ∀ (m : SegalGamma) k, IsWeakEquivalence ((f.hom.app m).app k)) _
    (fun _ _ _ hf => (isIso_iff_bijective _).2 (hf (1 : ℕ) (op (zeroIndex n))).bijective_mapπ₀) L)
  ⟨e, he⟩

end HigherCat
