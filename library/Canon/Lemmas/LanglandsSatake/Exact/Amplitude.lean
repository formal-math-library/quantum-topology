import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Amplitude of a triangulated functor from its values on objects in degree zero

If a triangulated functor sends the members of a class `S`, placed in degree zero, to degrees at
least `a`, it sends a bounded object in degrees at least `n` with cohomology in `S` to degrees at
least `n + a`; the same holds for upper bounds.

## Main results

* `DerivedCategory.isGE_obj_of_single`
* `DerivedCategory.isLE_obj_of_single`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w w' v v' u u'

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The middle term of a distinguished triangle is in degrees at least `n` when the two others
are. -/
theorem isGE_obj₂ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (n : ℤ)
    (h₁ : T.obj₁.IsGE n) (h₃ : T.obj₃.IsGE n) : T.obj₂.IsGE n :=
  (isGE_iff _ n).2 fun i hi => (HomologySequence.exact₂ T hT i).isZero_of_both_zeros
    ((isZero_of_isGE _ n i hi).eq_of_src _ _) ((isZero_of_isGE _ n i hi).eq_of_tgt _ _)

/-- The middle term of a distinguished triangle is in degrees at most `n` when the two others
are. -/
theorem isLE_obj₂ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (n : ℤ)
    (h₁ : T.obj₁.IsLE n) (h₃ : T.obj₃.IsLE n) : T.obj₂.IsLE n :=
  (isLE_iff _ n).2 fun i hi => (HomologySequence.exact₂ T hT i).isZero_of_both_zeros
    ((isZero_of_isLE _ n i hi).eq_of_src _ _) ((isZero_of_isLE _ n i hi).eq_of_tgt _ _)

/-- An object in degrees between `lo` and `b` is an extension of its cohomology in degree `b` by
an object in degrees between `lo` and `b - 1` with the other cohomology. -/
theorem exists_triangle_top_homology (X : DerivedCategory C) (lo b : ℤ) (hlo : lo ≤ b)
    [X.IsGE lo] [X.IsLE b] :
    ∃ T ∈ distTriang (DerivedCategory C), T.obj₂ = X ∧ T.obj₁.IsGE lo ∧ T.obj₁.IsLE (b - 1) ∧
      (∀ i, i < b → Nonempty ((homologyFunctor C i).obj T.obj₁ ≅ (homologyFunctor C i).obj X)) ∧
      Nonempty (T.obj₃ ≅ (singleFunctor C b).obj ((homologyFunctor C b).obj X)) := by
  let T := (TStructure.t.triangleLTGE b).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished b X
  have h₁ : T.obj₁.IsLE (b - 1) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT b).obj X) (b - 1))
  have h₃ : T.obj₃.IsGE b :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE b).obj X) b)
  have hiso : ∀ i, i < b →
      Nonempty ((homologyFunctor C i).obj T.obj₁ ≅ (homologyFunctor C i).obj X) := fun i hi => by
    have : Mono ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)).2
        ((isZero_of_isGE T.obj₃ b (i - 1) (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
        ((isZero_of_isGE T.obj₃ b i hi).eq_of_tgt _ _)
    have hh : IsIso ((homologyFunctor C i).map T.mor₁) := isIso_of_mono_of_epi _
    exact ⟨@asIso _ _ _ _ _ hh⟩
  refine ⟨T, hT, rfl, (isGE_iff _ lo).2 fun i hi => ?_, h₁, hiso, ?_⟩
  · obtain ⟨e⟩ := hiso i (by omega)
    exact (isZero_of_isGE X lo i hi).of_iso e
  · have : T.obj₃.IsLE b := (isLE_iff _ b).2 fun i hi =>
      (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
        ((isZero_of_isLE X b i hi).eq_of_src _ _)
        ((isZero_of_isLE T.obj₁ (b - 1) (i + 1) (by omega)).eq_of_tgt _ _)
    have : Mono ((homologyFunctor C b).map T.mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff T hT b).2
        ((isZero_of_isLE T.obj₁ (b - 1) b (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor C b).map T.mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff T hT b (b + 1) rfl).2
        ((isZero_of_isLE T.obj₁ (b - 1) (b + 1) (by omega)).eq_of_tgt _ _)
    have : IsIso ((homologyFunctor C b).map T.mor₂) := isIso_of_mono_of_epi _
    obtain ⟨e⟩ := nonempty_iso_single_homology T.obj₃ b
    exact ⟨e ≪≫ (singleFunctor C b).mapIso (asIso ((homologyFunctor C b).map T.mor₂)).symm⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
  (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms]

/-- The value of a shift-commuting functor in degree `q` is a shift of its value in degree zero. -/
def objSingleIso (q : ℤ) (Y : C) :
    F.obj ((singleFunctor C q).obj Y) ≅ (F.obj ((singleFunctor C 0).obj Y))⟦-q⟧ :=
  (F.mapIso (((singleFunctors C).shiftIso (-q) q 0 (by omega)).app Y)).symm ≪≫
    (F.commShiftIso (-q)).app _

/-- **Lower bound from modules.** -/
theorem isGE_obj_of_single {a : ℤ}
    (h : ∀ Y, S Y → (F.obj ((singleFunctor C 0).obj Y)).IsGE a) {X : DerivedCategory C}
    {n b : ℤ} (hn : X.IsGE n) (hb : X.IsLE b) (hX : ∀ i, S ((homologyFunctor C i).obj X)) :
    (F.obj X).IsGE (n + a) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b + 1 ≤ n + m := ⟨(b + 1 - n).toNat, by omega⟩
  induction m generalizing b X with
  | zero =>
    have hz : IsZero X := TStructure.t.isZero X b n (by omega)
    exact (isGE_iff _ _).2 fun i _ =>
      (homologyFunctor D i).map_isZero (F.map_isZero hz)
  | succ m ih =>
    rcases lt_or_ge b n with hbn | hbn
    · exact ih hn hb hX (by omega)
    obtain ⟨T, hT, rfl, h₁, h₁', hiso, ⟨e⟩⟩ := exists_triangle_top_homology X n b hbn
    refine isGE_obj₂ (F.map_distinguished T hT) _ (ih h₁ h₁' (fun i => ?_) (by omega)) ?_
    · rcases lt_or_ge i b with hi | hi
      · obtain ⟨ei⟩ := hiso i hi
        exact S.prop_of_iso ei.symm (hX i)
      · exact S.prop_of_iso (((isZero_of_isLE T.obj₁ (b - 1) i (by omega))).iso
          (isZero_of_isLE T.obj₂ b (b + 1) (by omega))).symm (hX (b + 1))
    · have := h _ (hX b)
      have h' : ((F.obj ((singleFunctor C 0).obj
          ((homologyFunctor C b).obj T.obj₂)))⟦-b⟧).IsGE (b + a) :=
        TStructure.t.isGE_shift _ a (-b) (b + a) (by omega)
      have h'' := TStructure.t.isGE_of_iso (objSingleIso F b ((homologyFunctor C b).obj T.obj₂)).symm (b + a)
      have h₃ : (F.obj T.obj₃).IsGE (b + a) := TStructure.t.isGE_of_iso (F.mapIso e).symm _
      exact TStructure.t.isGE_of_ge (F.obj T.obj₃) (n + a) (b + a) (by omega)

/-- **Upper bound from modules.** -/
theorem isLE_obj_of_single {a : ℤ}
    (h : ∀ Y, S Y → (F.obj ((singleFunctor C 0).obj Y)).IsLE a) {X : DerivedCategory C}
    {n b : ℤ} (hn : X.IsGE n) (hb : X.IsLE b) (hX : ∀ i, S ((homologyFunctor C i).obj X)) :
    (F.obj X).IsLE (b + a) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b + 1 ≤ n + m := ⟨(b + 1 - n).toNat, by omega⟩
  induction m generalizing b X with
  | zero =>
    have hz : IsZero X := TStructure.t.isZero X b n (by omega)
    exact (isLE_iff _ _).2 fun i _ =>
      (homologyFunctor D i).map_isZero (F.map_isZero hz)
  | succ m ih =>
    rcases lt_or_ge b n with hbn | hbn
    · exact ih hn hb hX (by omega)
    obtain ⟨T, hT, rfl, h₁, h₁', hiso, ⟨e⟩⟩ := exists_triangle_top_homology X n b hbn
    refine isLE_obj₂ (F.map_distinguished T hT) _ ?_ ?_
    · have hle : (F.obj T.obj₁).IsLE (b - 1 + a) := ih h₁ h₁' (fun i => ?_) (by omega)
      · exact TStructure.t.isLE_of_le (F.obj T.obj₁) (b - 1 + a) (b + a) (by omega)
      rcases lt_or_ge i b with hi | hi
      · obtain ⟨ei⟩ := hiso i hi
        exact S.prop_of_iso ei.symm (hX i)
      · exact S.prop_of_iso (((isZero_of_isLE T.obj₁ (b - 1) i (by omega))).iso
          (isZero_of_isLE T.obj₂ b (b + 1) (by omega))).symm (hX (b + 1))
    · have := h _ (hX b)
      have h' : ((F.obj ((singleFunctor C 0).obj
          ((homologyFunctor C b).obj T.obj₂)))⟦-b⟧).IsLE (b + a) :=
        TStructure.t.isLE_shift _ a (-b) (b + a) (by omega)
      have h'' := TStructure.t.isLE_of_iso (objSingleIso F b ((homologyFunctor C b).obj T.obj₂)).symm (b + a)
      exact TStructure.t.isLE_of_iso (F.mapIso e).symm _

end DerivedCategory

end
