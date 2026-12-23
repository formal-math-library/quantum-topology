import Canon.Lemmas.LanglandsSatake.DerivedCategory.KInjectiveMate
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Objects adapted to a left exact functor

An object with an injective resolution that a left exact functor `G` carries to a complex exact in
positive degrees computes the derived functor of `G`, in every degree it is placed in.

## Main results

* `LanglandsSatake.isIso_derivedUnitApp_of_quasiIso`
* `LanglandsSatake.isIso_derivedUnitApp_single`
* `LanglandsSatake.isZero_homology_kInjectiveDerived_single`
-/

noncomputable section

open CategoryTheory Limits DerivedCategory HomologicalComplex

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace LanglandsSatake

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  [(Qh (C := B)).IsLeftAdjoint] (G : B ⥤ A) [G.Additive]

/-- A complex with a quasi-isomorphism to a K-injective one that `G` keeps a quasi-isomorphism
computes the derived functor of `G`. -/
theorem isIso_derivedUnitApp_of_quasiIso {K I : CochainComplex B ℤ} (s : K ⟶ I) [QuasiIso s]
    [I.IsKInjective] [QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map s)] :
    IsIso (derivedUnitApp G ((HomotopyCategory.quotient B (.up ℤ)).obj K)) := by
  let q := HomotopyCategory.quotient B (.up ℤ)
  have hI : IsIso (derivedUnitApp G (q.obj I)) :=
    @Functor.map_isIso _ _ _ _ _ _ Qh _ (@Functor.map_isIso _ _ _ _ _ _
      (G.mapHomotopyCategory (.up ℤ)) _ (isIso_unit_of_isKInjective I))
  have hs : IsIso ((kInjectiveDerived G).map (Qh.map (q.map s))) := by
    have : IsIso (Qh.map (q.map s)) :=
      (NatIso.isIso_map_iff (quotientCompQhIso B) s).2 inferInstance
    infer_instance
  have hG : IsIso (Qh.map ((G.mapHomotopyCategory (.up ℤ)).map (q.map s))) :=
    (NatIso.isIso_map_iff ((Functor.associator q _ _).symm ≪≫
      Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors (.up ℤ)) Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (quotientCompQhIso A)) s).2
        (inferInstanceAs (IsIso (Q.map ((G.mapHomologicalComplex (.up ℤ)).map s))))
  have h : derivedUnitApp G (q.obj K) ≫ (kInjectiveDerived G).map (Qh.map (q.map s)) =
      Qh.map ((G.mapHomotopyCategory (.up ℤ)).map (q.map s)) ≫ derivedUnitApp G (q.obj I) := by
    have e := (Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.naturality (q.map s)
    exact (Functor.map_comp (G.mapHomotopyCategory (.up ℤ) ⋙ Qh) _ _).symm.trans
      ((congrArg (G.mapHomotopyCategory (.up ℤ) ⋙ Qh).map e.symm).trans (Functor.map_comp _ _ _))
  have : IsIso (derivedUnitApp G (q.obj K) ≫
      (kInjectiveDerived G).map (Qh.map (q.map s))) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((kInjectiveDerived G).map (Qh.map (q.map s)))

variable [PreservesFiniteLimits G] {M : B} (R : InjectiveResolution M)

omit [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [(Qh (C := B)).IsLeftAdjoint]
  [PreservesFiniteLimits G] in
/-- Exactness of the image of a resolution in positive degrees does not depend on the indexing
by natural numbers or integers. -/
theorem exactAt_map_cochainComplex
    (hR : ∀ n, ((G.mapHomologicalComplex (.up ℕ)).obj R.cocomplex).ExactAt (n + 1)) {n : ℤ}
    (hn : 0 < n) : ((G.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).ExactAt n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
  have h := hR m
  rw [exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp)] at h
  rw [exactAt_iff' _ (m : ℤ) (m + 1) (m + 2) (by simp) (by simp; omega)]
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (G.mapIso (R.cochainComplexXIso _ m rfl)).symm
    (G.mapIso (R.cochainComplexXIso _ (m + 1) (by simp))).symm
    (G.mapIso (R.cochainComplexXIso _ (m + 2) (by simp))).symm ?_ ?_) h
  · change G.map _ ≫ G.map (R.cochainComplex.d _ _) = G.map (R.cocomplex.d _ _) ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    rw [R.cochainComplex_d (m : ℤ) (m + 1) m (m + 1) rfl (by simp), Iso.inv_hom_id_assoc]
  · change G.map _ ≫ G.map (R.cochainComplex.d _ _) = G.map (R.cocomplex.d _ _) ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    rw [R.cochainComplex_d ((m : ℤ) + 1) (m + 2) (m + 1) (m + 2) (by simp) (by simp),
      Iso.inv_hom_id_assoc]

variable (h : ∀ n : ℤ, 0 < n → ((G.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).ExactAt n)

include h

omit [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [(Qh (C := B)).IsLeftAdjoint] in
/-- `G` keeps the augmentation of the resolution a quasi-isomorphism. -/
theorem quasiIso_map_ι' : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map R.ι') := by
  refine (quasiIso_iff _).2 fun n => ?_
  have hz : ∀ m : ℤ, m ≠ 0 → IsZero (((G.mapHomologicalComplex (.up ℤ)).obj
      ((CochainComplex.singleFunctor B 0).obj M)).X m) := fun m hm =>
    G.map_isZero (isZero_single_obj_X (.up ℤ) 0 M m hm)
  have hz' : ∀ m : ℤ, m < 0 → IsZero (((G.mapHomologicalComplex (.up ℤ)).obj
      R.cochainComplex).X m) := fun m hm =>
    G.map_isZero (CochainComplex.isZero_of_isStrictlyGE R.cochainComplex 0 m hm)
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · refine (quasiIsoAt_iff_exactAt _ n ?_).2 ?_
    · exact ShortComplex.exact_of_isZero_X₂ _ (hz n hn.ne)
    · exact ShortComplex.exact_of_isZero_X₂ _ (hz' n hn)
  · have h₀ : QuasiIsoAt R.ι' 0 := inferInstance
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.quasiIso_iff_of_zeros _
        ((isZero_single_obj_X (.up ℤ) 0 M (-1) (by decide)).eq_of_src _ _)
        ((isZero_single_obj_X (.up ℤ) 0 M 1 (by decide)).eq_of_tgt _ _)
        ((CochainComplex.isZero_of_isStrictlyGE R.cochainComplex 0 (-1) (by decide)).eq_of_src
          _ _)] at h₀
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.quasiIso_iff_of_zeros _ ((hz _ (by decide)).eq_of_src _ _)
        ((hz _ (by decide)).eq_of_tgt _ _) ((hz' _ (by decide)).eq_of_src _ _)]
    exact ⟨h₀.1.map_of_mono_of_preservesKernel G h₀.2 inferInstance,
      @Functor.map_mono _ _ _ _ G _ _ _ _ h₀.2⟩
  · refine (quasiIsoAt_iff_exactAt _ n ?_).2 (h n hn)
    exact ShortComplex.exact_of_isZero_X₂ _ (hz n hn.ne')

/-- An adapted object computes the derived functor in every degree. -/
theorem isIso_derivedUnitApp_single (m : ℤ) :
    IsIso (derivedUnitApp G ((HomotopyCategory.quotient B (.up ℤ)).obj
      (((CochainComplex.singleFunctor B 0).obj M)⟦m⟧))) := by
  have := quasiIso_map_ι' G R h
  have : R.cochainComplex.IsKInjective := inferInstance
  have : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map
      ((CategoryTheory.shiftFunctor (CochainComplex B ℤ) m).map R.ι')) := by
    have e := (((G.mapHomologicalComplex (.up ℤ)).commShiftIso m).hom.naturality R.ι')
    rw [← quasiIso_iff_comp_right _ (((G.mapHomologicalComplex (.up ℤ)).commShiftIso m).hom.app
      R.cochainComplex)]
    erw [e]
    have : QuasiIso ((G.mapHomologicalComplex (.up ℤ) ⋙
        CategoryTheory.shiftFunctor (HomologicalComplex A (.up ℤ)) m).map R.ι') :=
      inferInstanceAs (QuasiIso ((CategoryTheory.shiftFunctor (HomologicalComplex A (.up ℤ)) m).map
        ((G.mapHomologicalComplex (.up ℤ)).map R.ι')))
    exact quasiIso_comp _ _
  exact isIso_derivedUnitApp_of_quasiIso G
    ((CategoryTheory.shiftFunctor (CochainComplex B ℤ) m).map R.ι')

omit h

omit [PreservesFiniteLimits G] in
omit [(Qh (C := B)).IsLeftAdjoint] [G.Additive] in
/-- A shifted object in degree zero as a complex in the derived category. -/
theorem nonempty_single_shift_iso (M : B) (m : ℤ) :
    Nonempty (((singleFunctor B 0).obj M)⟦m⟧ ≅ Qh.obj ((HomotopyCategory.quotient B (.up ℤ)).obj
      (((CochainComplex.singleFunctor B 0).obj M)⟦m⟧))) :=
  ⟨(((singleFunctorIsoCompQ B 0).app M) |> (shiftFunctor _ m).mapIso) ≪≫
    ((Q (C := B)).commShiftIso m).symm.app _ ≪≫ ((quotientCompQhIso B).app _).symm⟩

include h in
/-- The derived functor has no other cohomology at an adapted object than in its own degree. -/
theorem isZero_homology_kInjectiveDerived_single {m j : ℤ} (hmj : m + j ≠ 0) :
    IsZero ((homologyFunctor A j).obj
      ((kInjectiveDerived G).obj (((singleFunctor B 0).obj M)⟦m⟧))) := by
  obtain ⟨e⟩ := nonempty_single_shift_iso (B := B) M m
  have := isIso_derivedUnitApp_single G R h m
  let K := ((CochainComplex.singleFunctor B 0).obj M)⟦m⟧
  have hK : IsZero (((G.mapHomologicalComplex (.up ℤ)).obj K).homology j) :=
    HomologicalComplex.ExactAt.isZero_homology (ShortComplex.exact_of_isZero_X₂ _
      (G.map_isZero ((isZero_single_obj_X (.up ℤ) 0 M (j + m) (by omega)).of_iso
        (CochainComplex.shiftFunctorObjXIso _ m j (j + m) rfl))))
  refine hK.of_iso ((homologyFunctor A j).mapIso ((kInjectiveDerived G).mapIso e ≪≫
    (asIso (derivedUnitApp G ((HomotopyCategory.quotient B (.up ℤ)).obj K))).symm ≪≫
    Qh.mapIso ((G.mapHomotopyCategoryFactors (.up ℤ)).app K) ≪≫ (quotientCompQhIso A).app _) ≪≫
    (homologyFunctorFactors A j).app _)

end LanglandsSatake

end
