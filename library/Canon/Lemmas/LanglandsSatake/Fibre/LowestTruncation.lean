import Canon.Lemmas.LanglandsSatake.Exact.Amplitude
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# A functor of one degree commutes with the lowest truncation

Let `F` be a triangulated functor that sends the members of a class `S`, placed in degree zero, to
a single degree `m`, as the extraordinary inverse image to a fibre does on modules that are
products with the base. Then on bounded objects in degrees at least `n` with cohomology in `S`
the truncation `τ_{≤n}` followed by `F` is `F` followed by `τ_{≤n+m}`, naturally.

## Main results

* `LanglandsSatake.isIso_truncLE_map_truncLEι`: the comparison is invertible.
* `LanglandsSatake.isLE_isGE_obj_truncLE`: the value on the lowest truncation.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w w' v v' u u'

namespace LanglandsSatake

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
  {S : ObjectProperty C} [S.IsClosedUnderIsomorphisms] (hzero : ∀ Y, IsZero Y → S Y) {m : ℤ}
  (hge : ∀ Y, S Y → (F.obj ((singleFunctor C 0).obj Y)).IsGE m)
  (hle : ∀ Y, S Y → (F.obj ((singleFunctor C 0).obj Y)).IsLE m)
  {X : DerivedCategory C} {n b : ℤ} (hn : X.IsGE n) (hb : X.IsLE b)
  (hX : ∀ i, S ((homologyFunctor C i).obj X))

/-- The truncation `τ_{≤n}` on objects in degrees at least `n`, as a triangle. -/
theorem lowestTriangle_mem :
    (TStructure.t.triangleLEGT n).obj X ∈ distTriang (DerivedCategory C) :=
  TStructure.t.triangleLEGT_distinguished n X

include hzero hn hX in
omit [S.IsClosedUnderIsomorphisms] in
/-- The cohomology of the truncation and of the rest stays in the class. -/
theorem homology_truncLE_mem [S.IsClosedUnderIsomorphisms] (i : ℤ) :
    S ((homologyFunctor C i).obj ((TStructure.t.truncLE n).obj X)) ∧
      S ((homologyFunctor C i).obj ((TStructure.t.truncGT n).obj X)) := by
  let T := (TStructure.t.triangleLEGT n).obj X
  have hT : T ∈ distTriang (DerivedCategory C) := lowestTriangle_mem
  have h₁ : T.obj₁.IsLE n :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE n).obj X) n)
  have h₁' : T.obj₁.IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE n).obj X) n)
  have h₃ : T.obj₃.IsGE (n + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGT n).obj X) (n + 1))
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne i n with rfl | hi
    · have : IsIso ((homologyFunctor C i).map T.mor₁) :=
        have := (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i).2
          ((isZero_of_isGE T.obj₃ (i + 1) (i - 1) (by omega)).eq_of_src _ _)
        have := (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
          ((isZero_of_isGE T.obj₃ (i + 1) i (by omega)).eq_of_tgt _ _)
        isIso_of_mono_of_epi _
      exact S.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₁)).symm (hX i)
    · exact hzero _ (hi.lt_or_gt.elim (fun h => isZero_of_isGE T.obj₁ n i h)
        fun h => isZero_of_isLE T.obj₁ n i h)
  · rcases lt_or_ge i (n + 1) with hi | hi
    · exact hzero _ (isZero_of_isGE T.obj₃ (n + 1) i hi)
    · have : IsIso ((homologyFunctor C i).map T.mor₂) :=
        have := (HomologySequence.mono_homologyMap_mor₂_iff T hT i).2
          ((isZero_of_isLE T.obj₁ n i (by omega)).eq_of_src _ _)
        have := (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).2
          ((isZero_of_isLE T.obj₁ n (i + 1) (by omega)).eq_of_tgt _ _)
        isIso_of_mono_of_epi _
      exact S.prop_of_iso (@asIso _ _ _ _ _ this) (hX i)

include hzero hge hle hn hX in
/-- The value on the lowest truncation is in the single degree `n + m`. -/
theorem isLE_isGE_obj_truncLE :
    (F.obj ((TStructure.t.truncLE n).obj X)).IsLE (n + m) ∧
      (F.obj ((TStructure.t.truncLE n).obj X)).IsGE (n + m) :=
  have h₁ : ((TStructure.t.truncLE n).obj X).IsLE n :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE n).obj X) n)
  have h₁' : ((TStructure.t.truncLE n).obj X).IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE n).obj X) n)
  ⟨isLE_obj_of_single F S hle h₁' h₁ fun i => (homology_truncLE_mem hzero hn hX i).1,
    isGE_obj_of_single F S hge h₁' h₁ fun i => (homology_truncLE_mem hzero hn hX i).1⟩

include hzero hge hn hb hX in
/-- **Invertibility of the comparison.** `τ_{≤n+m} F (τ_{≤n} X) ⟶ τ_{≤n+m} F X` is invertible;
its source is `F (τ_{≤n} X)`, which is in degree `n + m`. -/
theorem isIso_truncLE_map_truncLEι :
    IsIso ((TStructure.t.truncLE (n + m)).map (F.map ((TStructure.t.truncLEι n).app X))) := by
  let T := (TStructure.t.triangleLEGT n).obj X
  have hT : T ∈ distTriang (DerivedCategory C) := lowestTriangle_mem
  have h₃ : T.obj₃.IsGE (n + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGT n).obj X) (n + 1))
  have hb₃ : T.obj₃.IsLE (max b n) := (isLE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isLE X b i (by omega)).eq_of_src _ _)
      ((isZero_of_isLE ((TStructure.t.truncLE n).obj X) n (i + 1) (by omega)).eq_of_tgt _ _)
  have h := isGE_obj_of_single F S hge h₃ hb₃ fun i => (homology_truncLE_mem hzero hn hX i).2
  exact TStructure.t.isIso₁_truncLE_map_of_isGE _ (F.map_distinguished T hT) (n + m) (n + 1 + m)
    (by omega) h

end LanglandsSatake

end
