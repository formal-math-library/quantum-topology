import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.LanglandsSatake.Exact.Amplitude
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# The cohomology of the value of an exact functor

A triangulated functor that keeps the members of a class in degree zero commutes with the
cohomology of bounded complexes whose cohomology is in that class.

## Main results

* `DerivedCategory.nonempty_homology_obj_iso_of_isGE`
* `DerivedCategory.nonempty_homology_obj_iso`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
  {S : ObjectProperty C} [S.IsClosedUnderIsomorphisms]

/-- The two maps of a triangle next to a vanishing part give an isomorphism on cohomology. -/
theorem isIso_homologyMap_mor₁ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (i : ℤ)
    (h : IsZero ((homologyFunctor C (i - 1)).obj T.obj₃))
    (h' : IsZero ((homologyFunctor C i).obj T.obj₃)) :
    IsIso ((homologyFunctor C i).map T.mor₁) :=
  have := (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i).2 (h.eq_of_src _ _)
  have := (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2 (h'.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

/-- **An exact functor commutes with the lowest cohomology.** -/
theorem nonempty_homology_obj_iso_of_isGE
    (hge : ∀ Y, S Y → (F.obj ((singleFunctor C 0).obj Y)).IsGE 0) (hS : ∀ Y, IsZero Y → S Y)
    {X : DerivedCategory C} {n b : ℤ} (hn : X.IsGE n) (hb : X.IsLE b)
    (hX : ∀ i, S ((homologyFunctor C i).obj X)) :
    Nonempty ((homologyFunctor D n).obj (F.obj X) ≅
      (homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj ((homologyFunctor C n).obj X)))) := by
  let T := (TStructure.t.triangleLEGE n (n + 1) rfl).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLEGE_distinguished n (n + 1) rfl X
  have h₁ : T.obj₁.IsLE n := inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE n).obj X) n)
  have h₁' : T.obj₁.IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE n).obj X) n)
  have h₃ : T.obj₃.IsGE (n + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (n + 1)).obj X) (n + 1))
  have hb' : T.obj₂.IsLE b := hb
  have h₃' : T.obj₃.IsLE (max b n) := by
    refine (isLE_iff _ _).2 fun i hi => (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isLE T.obj₂ b i (by omega)).eq_of_src _ _)
      ((isZero_of_isLE T.obj₁ n (i + 1) (by omega)).eq_of_tgt _ _)
  have hS₃ : ∀ i, S ((homologyFunctor C i).obj T.obj₃) := fun i => by
    rcases lt_or_ge n i with hi | hi
    · have := isIso_homologyMap_mor₁ (rot_of_distTriang _ hT) i
        ((isZero_of_isLE T.obj₁ n (i - 1 + 1) (by omega)).of_iso
          (((homologyFunctor C 0).shiftIso 1 (i - 1) (i - 1 + 1) (by omega)).app T.obj₁))
        ((isZero_of_isLE T.obj₁ n (i + 1) (by omega)).of_iso
          (((homologyFunctor C 0).shiftIso 1 i (i + 1) (by omega)).app T.obj₁))
      have : IsIso ((homologyFunctor C i).map T.mor₂) := this
      exact S.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₂)) (hX i)
    · exact hS _ (isZero_of_isGE T.obj₃ (n + 1) i (by omega))
  have hF₃ : (F.obj T.obj₃).IsGE (n + 1 + 0) := isGE_obj_of_single F S hge h₃ h₃' hS₃
  have := isIso_homologyMap_mor₁ hT n (isZero_of_isGE T.obj₃ (n + 1) (n - 1) (by omega))
    (isZero_of_isGE T.obj₃ (n + 1) n (by omega))
  have := isIso_homologyMap_mor₁ (F.map_distinguished T hT) n
    (isZero_of_isGE (F.obj T.obj₃) (n + 1 + 0) (n - 1) (by omega))
    (isZero_of_isGE (F.obj T.obj₃) (n + 1 + 0) n (by omega))
  have : IsIso ((homologyFunctor D n).map (F.map T.mor₁)) :=
    ‹IsIso ((homologyFunctor D n).map (F.mapTriangle.obj T).mor₁)›
  obtain ⟨e⟩ := nonempty_iso_single_homology T.obj₁ n
  let Y := (homologyFunctor C n).obj X
  exact ⟨(asIso ((homologyFunctor D n).map (F.map T.mor₁))).symm ≪≫
    (homologyFunctor D n).mapIso (F.mapIso (e ≪≫
      (singleFunctor C n).mapIso (asIso ((homologyFunctor C n).map T.mor₁))) ≪≫ objSingleIso F n Y) ≪≫
    ((homologyFunctor D 0).shiftIso (-n) n 0 (by omega)).app _⟩

/-- **An exact functor commutes with cohomology.** -/
theorem nonempty_homology_obj_iso
    (hge : ∀ Y, S Y → (F.obj ((singleFunctor C 0).obj Y)).IsGE 0)
    (hle : ∀ Y, S Y → (F.obj ((singleFunctor C 0).obj Y)).IsLE 0) (hS : ∀ Y, IsZero Y → S Y)
    {X : DerivedCategory C} {a b : ℤ} (ha : X.IsGE a) (hb : X.IsLE b)
    (hX : ∀ i, S ((homologyFunctor C i).obj X)) (n : ℤ) :
    Nonempty ((homologyFunctor D n).obj (F.obj X) ≅
      (homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj ((homologyFunctor C n).obj X)))) := by
  let T := (TStructure.t.triangleLEGE (n - 1) n (by omega)).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLEGE_distinguished (n - 1) n (by omega) X
  have h₁ : T.obj₁.IsLE (n - 1) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE (n - 1)).obj X) (n - 1))
  have h₃ : T.obj₃.IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE n).obj X) n)
  have ha' : T.obj₂.IsGE a := ha
  have hb' : T.obj₂.IsLE b := hb
  have h₁' : T.obj₁.IsGE (min a n) := (isGE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₁ T hT (i - 1) i (by omega)).isZero_of_both_zeros
      ((isZero_of_isGE T.obj₃ n (i - 1) (by omega)).eq_of_src _ _)
      ((isZero_of_isGE T.obj₂ a i (by omega)).eq_of_tgt _ _)
  have h₃' : T.obj₃.IsLE (max b n) := (isLE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isLE T.obj₂ b i (by omega)).eq_of_src _ _)
      ((isZero_of_isLE T.obj₁ (n - 1) (i + 1) (by omega)).eq_of_tgt _ _)
  have hiso : ∀ i, i < n → IsIso ((homologyFunctor C i).map T.mor₁) := fun i hi =>
    isIso_homologyMap_mor₁ hT i (isZero_of_isGE T.obj₃ n (i - 1) (by omega))
      (isZero_of_isGE T.obj₃ n i (by omega))
  have hiso' : ∀ i, n ≤ i → IsIso ((homologyFunctor C i).map T.mor₂) := fun i hi =>
    isIso_homologyMap_mor₁ (rot_of_distTriang _ hT) i
      ((isZero_of_isLE T.obj₁ (n - 1) (i - 1 + 1) (by omega)).of_iso
        (((homologyFunctor C 0).shiftIso 1 (i - 1) (i - 1 + 1) (by omega)).app T.obj₁))
      ((isZero_of_isLE T.obj₁ (n - 1) (i + 1) (by omega)).of_iso
        (((homologyFunctor C 0).shiftIso 1 i (i + 1) (by omega)).app T.obj₁))
  have hS₃ : ∀ i, S ((homologyFunctor C i).obj T.obj₃) := fun i => by
    rcases le_or_gt n i with hi | hi
    · have := hiso' i hi
      exact S.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₂)) (hX i)
    · exact hS _ (isZero_of_isGE T.obj₃ n i (by omega))
  have hS₁ : ∀ i, S ((homologyFunctor C i).obj T.obj₁) := fun i => by
    rcases le_or_gt n i with hi | hi
    · exact hS _ (isZero_of_isLE T.obj₁ (n - 1) i (by omega))
    · have := hiso i hi
      exact S.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₁)).symm (hX i)
  have hF₁ : (F.obj T.obj₁).IsLE (n - 1 + 0) := isLE_obj_of_single F S hle h₁' h₁ hS₁
  obtain ⟨e⟩ := nonempty_homology_obj_iso_of_isGE F hge hS h₃ h₃' hS₃
  have := hiso' n le_rfl
  have : IsIso ((homologyFunctor D n).map (F.map T.mor₂)) :=
    isIso_homologyMap_mor₁ (rot_of_distTriang _ (F.map_distinguished T hT)) n
      ((isZero_of_isLE (F.obj T.obj₁) (n - 1 + 0) (n - 1 + 1) (by omega)).of_iso
        (((homologyFunctor D 0).shiftIso 1 (n - 1) (n - 1 + 1) (by omega)).app (F.obj T.obj₁)))
      ((isZero_of_isLE (F.obj T.obj₁) (n - 1 + 0) (n + 1) (by omega)).of_iso
        (((homologyFunctor D 0).shiftIso 1 n (n + 1) (by omega)).app (F.obj T.obj₁)))
  exact ⟨@asIso _ _ _ _ ((homologyFunctor D n).map (F.map T.mor₂)) this ≪≫ e ≪≫
    (homologyFunctor D 0).mapIso (F.mapIso ((singleFunctor C 0).mapIso
      (asIso ((homologyFunctor C n).map T.mor₂)).symm))⟩

end DerivedCategory

end
