import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedAboveComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionTor
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormCompositionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftSheaf

/-!
# Direct images along a composite which starts with a closed immersion

For a closed immersion `g : X ⟶ Z` and a map `p : Z ⟶ Y` of smooth schemes `p_* g_*` and
`(g ≫ p)_*` agree on objects bounded above, so on holonomic complexes. The comparison is that of
`SixOperations.DirectImageCompositionHolonomic`; here it is only asserted to exist.

## Main results

* `LanglandsSatake.nonempty_directImage_comp_iso`
* `LanglandsSatake.nonempty_holPush_comp`: as
  `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holPush_comp`.
-/

noncomputable section

universe w w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

/-- A natural map invertible at the complexes bounded above is an isomorphism of functors on the
objects bounded above. -/
theorem nonempty_minus_iso {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w} A]
    {B : Type*} [Category B] {F G : DerivedCategory A ⥤ B} (τ : F ⟶ G)
    (h : ∀ (L : CochainComplex A ℤ) {b : ℤ}, (∀ n, b < n → IsZero (L.X n)) →
      IsIso (τ.app (DerivedCategory.Q.obj L))) :
    Nonempty ((DerivedCategory.TStructure.t (C := A)).minus.ι ⋙ F ≅
      (DerivedCategory.TStructure.t (C := A)).minus.ι ⋙ G) := by
  have : ∀ K, IsIso ((Functor.whiskerLeft
      (DerivedCategory.TStructure.t (C := A)).minus.ι τ).app K) := fun K => by
    obtain ⟨L, ⟨b, hL⟩, ⟨i⟩⟩ := DerivedCategory.exists_isStrictlyLE_iso K
    exact (NatTrans.isIso_app_iff_of_iso _ i).1
      (h L fun n hn => L.isZero_of_isStrictlyLE b n hn)
  exact ⟨@asIso _ _ _ _ _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this)⟩

/-- Lifts to full subcategories compose as the functors lifted do, on the objects of a larger
property. -/
theorem nonempty_lift_comp_lift_iso {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {PA M : ObjectProperty A} {PB : ObjectProperty B} {PC : ObjectProperty C} {F : A ⥤ B}
    {G : B ⥤ C} {H : A ⥤ C} (hM : PA ≤ M) {hF : ∀ K : PA.FullSubcategory, PB (F.obj K.obj)}
    {hG : ∀ K : PB.FullSubcategory, PC (G.obj K.obj)}
    {hH : ∀ K : PA.FullSubcategory, PC (H.obj K.obj)} (e : M.ι ⋙ F ⋙ G ≅ M.ι ⋙ H) :
    Nonempty (PB.lift (PA.ι ⋙ F) hF ⋙ PC.lift (PB.ι ⋙ G) hG ≅ PC.lift (PA.ι ⋙ H) hH) :=
  ⟨(PC.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hM) e)⟩

section Comp

variable {k : Type u} [Field k] [CharZero k] {X Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom] (g : X ⟶ Z) [IsClosedImmersion g.left] (p : Z ⟶ Y)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **`p_* g_* ≅ (g ≫ p)_*`** on objects bounded above, along a closed immersion `g`. -/
theorem nonempty_directImage_comp_iso :
    Nonempty ((DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        directImage g ⋙ directImage p ≅
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        directImage (g ≫ p)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing (g.left.base ≫ p.left.base)
      (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj)
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj)
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj)
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing (g.left.base ≫ p.left.base) (differentialOperatorSheaf Y).obj)
  -- elaborated before the goal is seen, so that the two functors keep the names of the map
  have key := nonempty_minus_iso
    (RelativeBimodule.compositionHom g.left.base p.left.base (differentialOperatorSheaf Y)
      (constantsHom Z) (constantsHom X) (transferBimoduleLeft p)
      (isSheaf_transferBimoduleLeft p) (transferBimoduleLeft g) (transferBimoduleLeft (g ≫ p))
      (formCompositionHom g p))
    fun L _ hL => RelativeBimodule.isIso_compositionHom_app (g := g.left.base)
      p.left.base (differentialOperatorSheaf Y) (constantsHom Z) (constantsHom X)
      (transferBimoduleLeft p) (isSheaf_transferBimoduleLeft p) (transferBimoduleLeft g)
      (transferBimoduleLeft (g ≫ p)) (formCompositionHom g p) g.left.isClosedEmbedding
      (isTorAcyclicAt_inverseImage_transferBimoduleLeft g p)
      (bijective_stalkMap_formCompositionHom g p) L hL
  exact key

end Comp

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

open ProperComparison in
/-- **Direct images compose along a closed immersion** on holonomic complexes. -/
theorem nonempty_holPush_comp (P : HolonomicPreservation.{w} k) {X Z Y : SmoothVariety k}
    (g : X ⟶ Z) [IsClosedImmersion (toSchemeHom g)] (p : Z ⟶ Y) :
    Nonempty (P.holPush g ⋙ P.holPush p ≅ P.holPush (g ≫ p)) := by
  have : IsClosedImmersion g.hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom g))
  obtain ⟨e⟩ := nonempty_directImage_comp_iso g.hom p.hom
  exact nonempty_lift_comp_lift_iso (fun _ h => h.1.2) e

end LanglandsSatake

end
