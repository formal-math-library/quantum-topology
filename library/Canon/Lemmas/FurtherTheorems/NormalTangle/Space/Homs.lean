/-
Framed tangles in space and the morphisms of the presented ribbon category.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Dagger

/-!
# Framed tangles in space as morphisms

## Main definitions

* `FurtherTheorems.FramedCurves.toHom`: the morphism of the presented ribbon category that a framed
  tangle
  stands for.

## Main statements

* `FurtherTheorems.FramedCurves.toHom_eq_toHom_iff`: two tangles stand for the same morphism exactly
  when
  they are isotopic.
-/

open Set CategoryTheory MonoidalCategory TangleB TangleB.FT TangleB.RibbonCat

namespace FurtherTheorems.FramedCurves

/-- The morphism of the presented ribbon category that a framed tangle stands for. -/
noncomputable def toHom {v w : RibbonCat} (M : FramedCurves 1 v w) : v ⟶ w :=
  wordHom (v := v) (w := w) M.exists_hasClass.choose

variable {u v w z : RibbonCat}

theorem toHom_eq_iff {M : FramedCurves 1 v w} {f : v ⟶ w} :
    M.toHom = f ↔ M.HasClass (classFunctor.map f) := by
  refine ⟨?_, fun h => classFunctor_map_injective ?_⟩
  · rintro rfl
    exact (classFunctor_map_wordHom (v := v) (w := w) M.exists_hasClass.choose).symm ▸
      M.exists_hasClass.choose_spec
  · exact (classFunctor_map_wordHom (v := v) (w := w) M.exists_hasClass.choose).trans
      (M.exists_hasClass.choose_spec.unique h)

theorem toHom_eq_toHom_iff {M N : FramedCurves 1 v w} : M.toHom = N.toHom ↔ M.IsIsotopic N := by
  have hN := toHom_eq_iff.1 (rfl : N.toHom = N.toHom)
  rw [toHom_eq_iff]
  exact ⟨fun h => h.isIsotopic hN, fun h => hN.of_isIsotopic h.symm⟩

theorem exists_toHom_eq (f : v ⟶ w) : ∃ M : FramedCurves 1 v w, M.toHom = f := by
  obtain ⟨M, hM⟩ := exists_of_framedHom (classFunctor.map f)
  exact ⟨M, toHom_eq_iff.2 hM⟩

/-- Composition stacks framed tangles. -/
theorem exists_isStack_toHom (f : u ⟶ v) (g : v ⟶ w) :
    ∃ (L : FramedCurves 1 u w) (M : FramedCurves 1 u v) (N : FramedCurves 1 v w),
      M.toHom = f ∧ N.toHom = g ∧ L.toHom = f ≫ g ∧ L.IsStack M N := by
  obtain ⟨M, rfl⟩ := exists_toHom_eq f
  obtain ⟨N, rfl⟩ := exists_toHom_eq g
  obtain ⟨L, M', N', hM, hN, hL⟩ := exists_isStack M N
  have hM' := toHom_eq_toHom_iff.2 hM.symm
  have hN' := toHom_eq_toHom_iff.2 hN.symm
  refine ⟨L, M', N', hM', hN', ?_, hL⟩
  rw [← hM', ← hN', toHom_eq_iff, classFunctor.map_comp]
  exact (toHom_eq_iff.1 rfl).isStack (toHom_eq_iff.1 rfl) hL

/-- The tensor product places framed tangles side by side. -/
theorem exists_isBeside_toHom (f : u ⟶ v) (g : w ⟶ z) :
    ∃ (L : FramedCurves 1 (u ⊗ w : RibbonCat) (v ⊗ z : RibbonCat)) (M : FramedCurves 1 u v)
      (N : FramedCurves 1 w z),
      M.toHom = f ∧ N.toHom = g ∧ L.toHom = f ⊗ₘ g ∧ L.IsBeside M N := by
  obtain ⟨M, rfl⟩ := exists_toHom_eq f
  obtain ⟨N, rfl⟩ := exists_toHom_eq g
  obtain ⟨L, M', N', hM, hN, hL⟩ := exists_isBeside M N
  have hM' := toHom_eq_toHom_iff.2 hM.symm
  have hN' := toHom_eq_toHom_iff.2 hN.symm
  refine ⟨L, M', N', hM', hN', ?_, hL⟩
  rw [← hM', ← hN']
  have h : L.HasClass (FramedHom.tensor (classFunctor.map M'.toHom) (classFunctor.map N'.toHom)) :=
    (toHom_eq_iff.1 rfl).isBeside (toHom_eq_iff.1 rfl) hL
  exact toHom_eq_iff.2 ((congrArg L.HasClass (classFunctor_map_tensorHom M'.toHom N'.toHom)).mpr h)

/-- Adjoints are mirror images. -/
theorem exists_isMirror_toHom [DaggerCategory RibbonCat] [IsDaggerMonoidal RibbonCat]
    (hc : ∀ s, (RibbonCat.cup s)† = RibbonCat.cap' s) (hX : ∀ s t, (X s t).hom† = (X s t).inv)
    (f : v ⟶ w) : ∃ (M : FramedCurves 1 w v) (N : FramedCurves 1 v w),
      N.toHom = f ∧ M.toHom = f† ∧ M.IsMirror N := by
  obtain ⟨N, M, hN, hM, h⟩ := areMirrored_dagger hc hX f
  exact ⟨M, N, toHom_eq_iff.2 hN, toHom_eq_iff.2 hM, h⟩

/-- Identities are vertical. -/
theorem exists_isUpright_toHom (h : v = w) :
    ∃ M : FramedCurves 1 v w, M.toHom = eqToHom h ∧ M.framing.IsUpright univ := by
  subst h
  obtain ⟨U, hU⟩ := exists_isUpright 1 v
  refine ⟨U, toHom_eq_iff.2 ?_, hU⟩
  rw [eqToHom_refl, classFunctor.map_id]
  exact hasClass_of_isUpright hU

/-- The cup of a single point. -/
theorem exists_isCup_toHom (s : Bool) : ∃ M : FramedCurves 1 [] [!s, s],
    toHom (v := ofList []) (w := ofList [!s, s]) M = RibbonCat.cup' s ∧ M.IsCup := by
  have h (s : Bool) : ∃ M : FramedCurves 1 [] [s, !s],
      toHom (v := ofList []) (w := ofList [s, !s]) M = RibbonCat.cup s ∧ M.IsCup := by
    obtain ⟨M, -, hM, h, -⟩ := exists_isCup s
    exact ⟨M, toHom_eq_iff.2 ((classFunctor_map_cup s).symm ▸ h), hM⟩
  cases s
  exacts [h true, h false]

/-- The braiding of two single points is a crossing. -/
theorem exists_isCrossing_toHom (s t : Bool) : ∃ M : FramedCurves 1 [s, t] [t, s],
    toHom (v := ofList [s, t]) (w := ofList [t, s]) M = (X s t).hom ∧ M.IsCrossing := by
  obtain ⟨M, -, hM, h, -⟩ := exists_isCrossing s t
  exact ⟨M, toHom_eq_iff.2 ((FramedHom.stacking.real_X_hom s t).symm ▸ h :), hM⟩

end FurtherTheorems.FramedCurves
