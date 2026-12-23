import Canon.Lemmas.CategoryTheory.EssImageEquivalence
import Canon.Lemmas.CategoryTheory.NaturalHomEquiv
import Canon.Lemmas.Knot.ConormalSheaf.GluedClasses

/-!
# Equivalences of glued complexes keep the open and the closed class

Let two classes of complexes be glued from an open class `U` and a closed class `K` each, with a
fibre functor that sees `U` and does not see `K`. An equivalence between them that commutes with
shifts and with the fibre functors restricts to equivalences of the open classes and of the closed
classes, and keeps the extensions of the closed objects by the open ones.

## Main results

* `Knot.ConormalSheaf.exists_openEquivalence`
* `Knot.ConormalSheaf.exists_openEquivalence_closedEquivalence`
-/

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace Knot.ConormalSheaf

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {A' : Type u₂} [Category.{v₂} A'] [Abelian A'] [HasDerivedCategory.{w₂} A']
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]
  {U K : ObjectProperty A} {U' K' : ObjectProperty A'} [U.ContainsZero] [K.ContainsZero]
  [U'.ContainsZero] [K'.ContainsZero] {s : A ⥤ C} {s' : A' ⥤ C}
  {P : ObjectProperty (DerivedCategory A)} {P' : ObjectProperty (DerivedCategory A')}

section Inclusion

variable (h : IsGlued U K s P) {S : ObjectProperty A} (hS : S ≤ extensionClass U K)

/-- The objects of a class, as glued complexes in degree zero. -/
def IsGlued.inclusion : S.FullSubcategory ⥤ P.FullSubcategory :=
  P.lift (S.ι ⋙ singleFunctor A 0) fun X => h.prop_single (hS X.obj X.property) 0

instance : (h.inclusion hS).Full := inferInstanceAs (P.lift _ _).Full

instance : (h.inclusion hS).Faithful := inferInstanceAs (P.lift _ _).Faithful

omit [Abelian C] [HasDerivedCategory C] in
theorem IsGlued.essImage_inclusion_iff (F : P.FullSubcategory) : (h.inclusion hS).essImage F ↔
    ∃ X, S X ∧ Nonempty ((singleFunctor A 0).obj X ≅ F.obj) :=
  ⟨fun ⟨X, ⟨e⟩⟩ => ⟨X.obj, X.property, ⟨P.ι.mapIso e⟩⟩,
    fun ⟨X, hX, ⟨e⟩⟩ => ⟨⟨X, hX⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

variable [s.Additive] [PreservesFiniteLimits s] [PreservesFiniteColimits s]

/-- The fibre in degree zero. -/
def IsGlued.inclusionFibreIso :
    h.inclusion hS ⋙ (P.ι ⋙ s.mapDerivedCategory) ⋙ homologyFunctor C 0 ≅ S.ι ⋙ s :=
  Functor.isoWhiskerLeft (S.ι ⋙ singleFunctor A 0) (s.mapDerivedHomologyIso 0) ≪≫
    Functor.isoWhiskerLeft S.ι
      (Functor.isoWhiskerRight (singleFunctorCompHomologyFunctorIso A 0) s)

end Inclusion

variable [U.IsClosedUnderIsomorphisms] [K.IsClosedUnderIsomorphisms]
  [U'.IsClosedUnderIsomorphisms] [K'.IsClosedUnderIsomorphisms] [s.Additive]
  [PreservesFiniteLimits s] [PreservesFiniteColimits s] [s'.Additive] [PreservesFiniteLimits s']
  [PreservesFiniteColimits s']

/-- An equivalence of glued complexes over the fibre restricts to the open classes. -/
private theorem exists_open (h : IsGlued U K s P) (h' : IsGlued U' K' s' P')
    (e : P.FullSubcategory ≌ P'.FullSubcategory)
    (i : e.functor ⋙ P'.ι ⋙ s'.mapDerivedCategory ≅ P.ι ⋙ s.mapDerivedCategory) :
    ∃ E : U.FullSubcategory ≌ U'.FullSubcategory,
      Nonempty (E.functor ⋙ h'.inclusion le_extensionClass_left ≅
        h.inclusion le_extensionClass_left ⋙ e.functor) :=
  e.exists_equivalence_of_essImage _ _ fun F => by
    rw [h.essImage_inclusion_iff, h'.essImage_inclusion_iff, ← h.isOpenModule_iff_exists,
      ← h'.isOpenModule_iff_exists, isOpenModule_iff e i (Iso.refl _)]

/-- The restriction to the open classes keeps the fibre. -/
private def openFibreIso (h : IsGlued U K s P) (h' : IsGlued U' K' s' P')
    (e : P.FullSubcategory ≌ P'.FullSubcategory)
    (i : e.functor ⋙ P'.ι ⋙ s'.mapDerivedCategory ≅ P.ι ⋙ s.mapDerivedCategory)
    {E : U.FullSubcategory ≌ U'.FullSubcategory}
    (a : E.functor ⋙ h'.inclusion le_extensionClass_left ≅
      h.inclusion le_extensionClass_left ⋙ e.functor) : E.functor ⋙ U'.ι ⋙ s' ≅ U.ι ⋙ s :=
  Functor.isoWhiskerLeft E.functor (h'.inclusionFibreIso le_extensionClass_left).symm ≪≫
    Functor.isoWhiskerRight a ((P'.ι ⋙ s'.mapDerivedCategory) ⋙ homologyFunctor C 0) ≪≫
    Functor.isoWhiskerLeft (h.inclusion le_extensionClass_left)
      (Functor.isoWhiskerRight i (homologyFunctor C 0)) ≪≫
    h.inclusionFibreIso le_extensionClass_left

/-- An equivalence of glued complexes over the fibre restricts to an equivalence of the open
classes over the fibre. -/
theorem exists_openEquivalence (h : IsGlued U K s P) (h' : IsGlued U' K' s' P')
    (e : P.FullSubcategory ≌ P'.FullSubcategory)
    (i : e.functor ⋙ P'.ι ⋙ s'.mapDerivedCategory ≅ P.ι ⋙ s.mapDerivedCategory) :
    ∃ E : U.FullSubcategory ≌ U'.FullSubcategory,
      Nonempty (E.functor ⋙ U'.ι ⋙ s' ≅ U.ι ⋙ s) := by
  obtain ⟨E, ⟨a⟩⟩ := exists_open h h' e i
  exact ⟨E, ⟨openFibreIso h h' e i a⟩⟩

/-- An equivalence of glued complexes over the fibre that commutes with shifts restricts to
equivalences of the open classes and of the closed classes, and keeps the extensions of closed
objects by open ones. -/
theorem exists_openEquivalence_closedEquivalence [P.IsStableUnderShift ℤ] [P'.IsStableUnderShift ℤ]
    (h : IsGlued U K s P) (h' : IsGlued U' K' s' P')
    (hK : ∀ Y, K Y → ¬ IsZero Y → ∃ X, U X ∧
      ∃ f : (singleFunctor A 0).obj Y ⟶ ((singleFunctor A 0).obj X)⟦(1 : ℤ)⟧, f ≠ 0)
    (hK' : ∀ Y, K' Y → ¬ IsZero Y → ∃ X, U' X ∧
      ∃ f : (singleFunctor A' 0).obj Y ⟶ ((singleFunctor A' 0).obj X)⟦(1 : ℤ)⟧, f ≠ 0)
    (e : P.FullSubcategory ≌ P'.FullSubcategory) [e.functor.CommShift ℤ]
    (i : e.functor ⋙ P'.ι ⋙ s'.mapDerivedCategory ≅ P.ι ⋙ s.mapDerivedCategory) :
    ∃ (E : U.FullSubcategory ≌ U'.FullSubcategory) (F : K.FullSubcategory ≌ K'.FullSubcategory)
      (α : ∀ (Y : K.FullSubcategory) (X : U.FullSubcategory),
        ((singleFunctor A 0).obj Y.obj ⟶ ((singleFunctor A 0).obj X.obj)⟦(1 : ℤ)⟧) ≃
          ((singleFunctor A' 0).obj (F.functor.obj Y).obj ⟶
            ((singleFunctor A' 0).obj (E.functor.obj X).obj)⟦(1 : ℤ)⟧)),
      Nonempty (E.functor ⋙ U'.ι ⋙ s' ≅ U.ι ⋙ s) ∧
      (∀ {Y₁ Y₂ : K.FullSubcategory} (g : Y₁ ⟶ Y₂) (X f),
        α Y₁ X ((singleFunctor A 0).map g.hom ≫ f) =
          (singleFunctor A' 0).map (F.functor.map g).hom ≫ α Y₂ X f) ∧
      ∀ (Y) {X₁ X₂ : U.FullSubcategory} (g : X₁ ⟶ X₂) (f),
        α Y X₂ (f ≫ ((singleFunctor A 0).map g.hom)⟦(1 : ℤ)⟧' ) =
          α Y X₁ f ≫ ((singleFunctor A' 0).map (E.functor.map g).hom)⟦(1 : ℤ)⟧' := by
  obtain ⟨E, ⟨a⟩⟩ := exists_open h h' e i
  obtain ⟨F, ⟨b⟩⟩ := e.exists_equivalence_of_essImage (h.inclusion le_extensionClass_right)
    (h'.inclusion le_extensionClass_right) fun F => by
      rw [h.essImage_inclusion_iff, h'.essImage_inclusion_iff, ← h.isClosedModule_iff_exists hK,
        ← h'.isClosedModule_iff_exists hK', isClosedModule_iff e i (Iso.refl _)]
  let j := h.inclusion (le_extensionClass_left (U := U) (K := K))
  obtain ⟨α, hα, hα'⟩ := exists_natural_homEquiv P.ι (e.functor ⋙ P'.ι)
    (y := h.inclusion (le_extensionClass_right (U := U) (K := K))) (x := j ⋙ shiftFunctor _ (1 : ℤ))
    (S := K.ι ⋙ singleFunctor A 0) (T := U.ι ⋙ singleFunctor A 0 ⋙ shiftFunctor _ (1 : ℤ))
    (S' := F.functor ⋙ K'.ι ⋙ singleFunctor A' 0)
    (T' := E.functor ⋙ U'.ι ⋙ singleFunctor A' 0 ⋙ shiftFunctor _ (1 : ℤ))
    (Iso.refl _) (Functor.isoWhiskerLeft j (P.ι.commShiftIso (1 : ℤ)))
    (Functor.isoWhiskerRight b.symm P'.ι)
    (Functor.isoWhiskerLeft j ((e.functor ⋙ P'.ι).commShiftIso (1 : ℤ)) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight a.symm P'.ι) (shiftFunctor _ (1 : ℤ)))
  exact ⟨E, F, α, ⟨openFibreIso h h' e i a⟩, hα, hα'⟩

end Knot.ConormalSheaf
