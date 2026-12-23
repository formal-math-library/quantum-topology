import Canon.Lemmas.LanglandsSatake.Exact.Amplitude
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# The image of the lowest cohomology object

Let `G` be a triangulated functor of derived categories sending a class `S` of objects, placed in
degree zero, to degrees `≥ 0`. For complexes in degrees at least `a` with cohomology above `a`
in `S`, the cohomology in degree `a` of `G` is naturally that in degree zero of `G` applied to
the lowest cohomology object. This is how a direct image in the lowest degree is computed in two
steps.

## Main results

* `LanglandsSatake.nonempty_iso_lowest_single`: complexes in one degree are their cohomology.
* `LanglandsSatake.nonempty_lowest_image_iso`: the lowest cohomology of the image.
* `LanglandsSatake.nonempty_lowest_image_iso_of_degree`: the same in any degree.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w w' v v' v'' u u' u''

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {J : Type u''} [Category.{v''} J]

/-- Complexes in the single degree `a` are naturally their cohomology placed in degree `a`. -/
theorem nonempty_iso_lowest_single (Φ : J ⥤ DerivedCategory A) (a : ℤ)
    (hge : ∀ j, (Φ.obj j).IsGE a) (hle : ∀ j, (Φ.obj j).IsLE a) :
    Nonempty (Φ ≅ Φ ⋙ homologyFunctor A a ⋙ singleFunctor A a) := by
  have key : ∀ j, ∃ Y, Nonempty (Φ.obj j ≅ (singleFunctor A a).obj Y) := fun j =>
    haveI := hge j; haveI := hle j
    exists_iso_singleFunctor_obj_of_isGE_of_isLE (Φ.obj j) a
  choose Y e using key
  let φ := singleFunctorCompHomologyFunctorIso A a
  let ε : ∀ j, Φ.obj j ≅ (singleFunctor A a).obj ((homologyFunctor A a).obj (Φ.obj j)) := fun j =>
    (e j).some ≪≫
      (singleFunctor A a).mapIso ((φ.app (Y j)).symm ≪≫ (homologyFunctor A a).mapIso (e j).some.symm)
  refine ⟨NatIso.ofComponents ε fun {i j} f => ?_⟩
  obtain ⟨g, hg⟩ := (singleFunctor A a).map_surjective ((e i).some.inv ≫ Φ.map f ≫ (e j).some.hom)
  have hn := φ.inv.naturality g
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at hn
  simp only [ε, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Functor.comp_map,
    Category.assoc, ← Functor.map_comp]
  have hg' : Φ.map f ≫ (e j).some.hom = (e i).some.hom ≫ (singleFunctor A a).map g := by simp [hg]
  rw [reassoc_of% hg']
  simp only [← Functor.map_comp]
  congr 2
  rw [← Category.assoc, hn, Category.assoc, ← (homologyFunctor A a).map_comp,
    hg]
  simp

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  (G : DerivedCategory A ⥤ DerivedCategory B) [G.CommShift ℤ] [G.IsTriangulated]
  (S : ObjectProperty A) [S.IsClosedUnderIsomorphisms]

/-- **The lowest cohomology of the image, in any degree.** If the complexes `Φ j` are bounded, in
degrees at least `a`, with cohomology above `a` in `S`, and `G` sends `S` to degrees at least `e`,
then `H^e G` of their cohomology in degree `a` is `H^{a+e} G`, naturally. -/
theorem nonempty_lowest_image_iso_of_degree
    (e : ℤ) (hG : ∀ Y, S Y → (G.obj ((singleFunctor A 0).obj Y)).IsGE e) (hzero : ∀ Y, IsZero Y → S Y)
    (Φ : J ⥤ DerivedCategory A) (a : ℤ) (hge : ∀ j, (Φ.obj j).IsGE a)
    (hle : ∀ j, ∃ b, (Φ.obj j).IsLE b)
    (hS : ∀ j i, a < i → S ((homologyFunctor A i).obj (Φ.obj j))) :
    Nonempty (Φ ⋙ homologyFunctor A a ⋙ singleFunctor A 0 ⋙ G ⋙ homologyFunctor B e ≅
      Φ ⋙ G ⋙ homologyFunctor B (a + e)) := by
  let t := TStructure.t (C := A)
  let Φ' := Φ ⋙ t.truncLE a
  let ι : Φ' ⟶ Φ := Functor.whiskerLeft Φ (t.truncLEι a) ≫ Φ.rightUnitor.hom
  have tri : ∀ j, ∃ T ∈ distTriang (DerivedCategory A), ∃ (e₁ : T.obj₁ ≅ Φ'.obj j)
      (e₂ : T.obj₂ ≅ Φ.obj j), T.mor₁ ≫ e₂.hom = e₁.hom ≫ ι.app j ∧ T.obj₃.IsGE (a + 1) ∧
        T.obj₁.IsLE a := fun j =>
    ⟨(t.triangleLEGE a (a + 1) rfl).obj (Φ.obj j), t.triangleLEGE_distinguished a (a + 1) rfl _,
      Iso.refl _, Iso.refl _, by
        show (t.truncLEι a).app (Φ.obj j) ≫ 𝟙 _ = 𝟙 _ ≫ (t.truncLEι a).app (Φ.obj j) ≫ 𝟙 _
        simp,
      inferInstanceAs (t.IsGE ((t.truncGE (a + 1)).obj (Φ.obj j)) (a + 1)),
      inferInstanceAs (t.IsLE ((t.truncLE a).obj (Φ.obj j)) a)⟩
  -- what the triangle gives at each object
  have main : ∀ j, (Φ'.obj j).IsGE a ∧ (Φ'.obj j).IsLE a ∧
      IsIso ((homologyFunctor A a).map (ι.app j)) ∧
      IsIso ((homologyFunctor B (a + e)).map (G.map (ι.app j))) := fun j => by
    obtain ⟨T, hT, e₁, e₂, he, h₃, h₁⟩ := tri j
    obtain ⟨b, hb⟩ := hle j
    have h₂ : T.obj₂.IsGE a := TStructure.t.isGE_of_iso e₂.symm a
    have h₂' : T.obj₂.IsLE b := TStructure.t.isLE_of_iso e₂.symm b
    have h₁' : T.obj₁.IsGE a := (isGE_iff _ _).2 fun i hi => by
      rcases lt_or_ge (i - 1) (a + 1) with h | h
      · exact (HomologySequence.exact₁ T hT (i - 1) i (by omega)).isZero_of_both_zeros
          ((isZero_of_isGE T.obj₃ (a + 1) (i - 1) h).eq_of_src _ _)
          ((isZero_of_isGE T.obj₂ a i hi).eq_of_tgt _ _)
      · omega
    have h₃' : T.obj₃.IsLE (max b a) := (isLE_iff _ _).2 fun i hi =>
      (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
        ((isZero_of_isLE T.obj₂ b i (by omega)).eq_of_src _ _)
        ((isZero_of_isLE T.obj₁ a (i + 1) (by omega)).eq_of_tgt _ _)
    have hS₃ : ∀ i, S ((homologyFunctor A i).obj T.obj₃) := fun i => by
      rcases lt_or_ge i (a + 1) with hi | hi
      · exact hzero _ (isZero_of_isGE T.obj₃ (a + 1) i hi)
      · have : Mono ((homologyFunctor A i).map T.mor₂) :=
          (HomologySequence.mono_homologyMap_mor₂_iff T hT i).2
            ((isZero_of_isLE T.obj₁ a i (by omega)).eq_of_src _ _)
        have : Epi ((homologyFunctor A i).map T.mor₂) :=
          (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).2
            ((isZero_of_isLE T.obj₁ a (i + 1) (by omega)).eq_of_tgt _ _)
        have := isIso_of_mono_of_epi ((homologyFunctor A i).map T.mor₂)
        exact S.prop_of_iso ((homologyFunctor A i).mapIso e₂.symm ≪≫
          asIso ((homologyFunctor A i).map T.mor₂)) (hS j i (by omega))
    have hG₃ : (G.obj T.obj₃).IsGE (a + 1 + e) := isGE_obj_of_single G S hG h₃ h₃' hS₃
    have hGT := G.map_distinguished T hT
    have iso₁ : IsIso ((homologyFunctor A a).map T.mor₁) := by
      have : Mono ((homologyFunctor A a).map T.mor₁) :=
        (HomologySequence.mono_homologyMap_mor₁_iff T hT (a - 1) a (by omega)).2
          ((isZero_of_isGE T.obj₃ (a + 1) (a - 1) (by omega)).eq_of_src _ _)
      have : Epi ((homologyFunctor A a).map T.mor₁) :=
        (HomologySequence.epi_homologyMap_mor₁_iff T hT a).2
          ((isZero_of_isGE T.obj₃ (a + 1) a (by omega)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    have iso₂ : IsIso ((homologyFunctor B (a + e)).map (G.map T.mor₁)) := by
      have : Mono ((homologyFunctor B (a + e)).map (G.mapTriangle.obj T).mor₁) :=
        (HomologySequence.mono_homologyMap_mor₁_iff _ hGT (a + e - 1) (a + e) (by omega)).2
          ((isZero_of_isGE (G.obj T.obj₃) (a + 1 + e) (a + e - 1) (by omega)).eq_of_src _ _)
      have : Epi ((homologyFunctor B (a + e)).map (G.mapTriangle.obj T).mor₁) :=
        (HomologySequence.epi_homologyMap_mor₁_iff _ hGT (a + e)).2
          ((isZero_of_isGE (G.obj T.obj₃) (a + 1 + e) (a + e) (by omega)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi ((homologyFunctor B (a + e)).map (G.mapTriangle.obj T).mor₁)
    have hι : ι.app j = e₁.inv ≫ T.mor₁ ≫ e₂.hom := by rw [he, e₁.inv_hom_id_assoc]
    refine ⟨TStructure.t.isGE_of_iso e₁ a, TStructure.t.isLE_of_iso e₁ a, ?_, ?_⟩
    · rw [hι, Functor.map_comp, Functor.map_comp]
      infer_instance
    · rw [hι, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
      infer_instance
  obtain ⟨e₀⟩ := nonempty_iso_lowest_single Φ' a (fun j => (main j).1) fun j => (main j).2.1
  let α : Φ' ⋙ homologyFunctor A a ⟶ Φ ⋙ homologyFunctor A a :=
    Functor.whiskerRight ι (homologyFunctor A a)
  let β : Φ' ⋙ G ⋙ homologyFunctor B (a + e) ⟶ Φ ⋙ G ⋙ homologyFunctor B (a + e) :=
    Functor.whiskerRight ι (G ⋙ homologyFunctor B (a + e))
  have : ∀ j, IsIso (α.app j) := fun j => (main j).2.2.1
  have : ∀ j, IsIso (β.app j) := fun j => (main j).2.2.2
  have := NatIso.isIso_of_isIso_app α
  have := NatIso.isIso_of_isIso_app β
  -- single in degree `a` is a shift of single in degree zero
  let σ : singleFunctor A a ⋙ G ⋙ homologyFunctor B (a + e) ≅
      singleFunctor A 0 ⋙ G ⋙ homologyFunctor B e :=
    Functor.isoWhiskerRight (((singleFunctors A).shiftIso (-a) a 0 (by omega)).symm) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (G.commShiftIso (-a)) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft G ((homologyFunctor B 0).shiftIso (-a) (a + e) e (by omega)))
  exact ⟨Functor.isoWhiskerLeft Φ (Functor.isoWhiskerLeft _ σ.symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (asIso α).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    (Functor.isoWhiskerLeft Φ' (Functor.associator _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₀.symm (G ⋙ homologyFunctor B (a + e))) ≪≫
    asIso β⟩

/-- **The lowest cohomology of the image.** If the complexes `Φ j` are bounded, in degrees at
least `a`, with cohomology above `a` in `S`, then `H^0 G` of their cohomology in degree `a` is
`H^a G`, naturally. -/
theorem nonempty_lowest_image_iso
    (hG : ∀ Y, S Y → (G.obj ((singleFunctor A 0).obj Y)).IsGE 0) (hzero : ∀ Y, IsZero Y → S Y)
    (Φ : J ⥤ DerivedCategory A) (a : ℤ) (hge : ∀ j, (Φ.obj j).IsGE a)
    (hle : ∀ j, ∃ b, (Φ.obj j).IsLE b)
    (hS : ∀ j i, a < i → S ((homologyFunctor A i).obj (Φ.obj j))) :
    Nonempty (Φ ⋙ homologyFunctor A a ⋙ singleFunctor A 0 ⋙ G ⋙ homologyFunctor B 0 ≅
      Φ ⋙ G ⋙ homologyFunctor B a) := by
  simpa only [add_zero] using nonempty_lowest_image_iso_of_degree G S 0 hG hzero Φ a hge hle hS

end LanglandsSatake

end
