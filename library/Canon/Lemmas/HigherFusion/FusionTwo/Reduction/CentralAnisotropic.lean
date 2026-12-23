/-
Algebras centralizing a central functor with a largest algebra.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentralAlgebra.Central
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.CentralMod.Cancellation
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.WittGroup.CondensationStep

/-!
# Algebras centralizing a surjective central functor

Let `G : B ⥤ Z(N)` be a braided functor from a braided fusion category whose composite with the
forgetful functor is surjective, and let `L` be a connected étale algebra of `Z(N)` centralized
by the values of `G`.  A diagonal component `N'` of the modules over `L` receives `B` surjectively
and centrally, and `FPdim N' * FPdim L = FPdim N`, so the algebra of this functor has `FPdim L`
times the dimension of that of `G`.

* `HigherFusion.exists_isMonHom_iso_unit_of_maximal`: when no connected étale algebra of
  `B` is larger than the algebra of `G`, the algebra `L` is the unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u v₁ u₁

noncomputable section

namespace HigherFusion

open TensorCat.DrinfeldCenter TensorCat.CentralMod

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalCategory N]
  [MonoidalPreadditive N] [MonoidalLinear k N] [IsFusion k N]
  {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B] [IsFusion k B]

omit [MonoidalLinear k B] in
/-- A connected étale algebra centralized by a surjective central functor is the unit when the
algebra of the functor is as large as possible. -/
theorem exists_isMonHom_iso_unit_of_maximal (L : DrinfeldCenter N) [MonObj L]
    (hL : IsCondensable k L) (G : B ⥤ DrinfeldCenter N) [G.Braided] [G.Additive] [G.Linear k]
    (hG : ∀ b, Centralize (G.obj b) L)
    (hgen : ∀ Y : N, Simple Y → ∃ (b : B) (f : (forget N).obj (G.obj b) ⟶ Y), f ≠ 0)
    (hmax : ∀ (D : B) [MonObj D], IsCondensable k D →
      FPdim D * FPdimCat k N ≤ FPdimCat k B) :
    ∃ e : L ≅ 𝟙_ (DrinfeldCenter N), IsMonHom e.hom := by
  have := hL.1
  obtain ⟨U, R, hF, hd⟩ := exists_component k L hL
  let P := componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)
  let Φ : B ⥤ DrinfeldCenter P.FullSubcategory :=
    central G hG ⋙ componentCenter R
  obtain ⟨D, _, hD, hdim⟩ := exists_condensable_of_central k Φ
  have hsurj : ∀ Y : P.FullSubcategory, Simple Y →
      ∃ (b : B) (f : (Φ ⋙ forget _).obj b ⟶ Y), f ≠ 0 := by
    intro Y hY
    have hY0 : ¬ IsZero Y.obj := fun h0 => Simple.not_isZero Y
      ((IsZero.iff_id_eq_zero Y).2 (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 h0)))
    obtain ⟨a, ha⟩ := exists_finrank_free_out_ne_zero L k hY0
    have : Nontrivial ((free L).obj a.out ⟶ Y.obj) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact ha Module.finrank_zero_of_subsingleton
    obtain ⟨g, hg⟩ := exists_ne (0 : (free L).obj a.out ⟶ Y.obj)
    obtain ⟨b, f, hf⟩ := hgen a.out (SimpleClass.simple_out a)
    obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := N)
    subst hab
    have : Simple a.out := SimpleClass.simple_out a
    have : Epi f := epi_of_nonzero_to_simple hf
    obtain ⟨⟨s, hs⟩⟩ :=
      (IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k f).exists_splitEpi
    let h : (free L).obj ((forget N).obj (G.obj b)) ⟶ Y.obj := (free L).map f ≫ g
    have hh : h ≠ 0 := fun h0 => hg (by
      rw [← Category.id_comp g, ← (free L).map_id, ← hs, (free L).map_comp, Category.assoc]
      exact (congrArg ((free L).map s ≫ ·) h0).trans comp_zero)
    refine ⟨b, ObjectProperty.homMk (ComponentCenter.incl R _ ≫ h), fun h0 => hh ?_⟩
    have h1 : ComponentCenter.incl R ((free L).obj ((forget N).obj (G.obj b))) ≫ h = 0 :=
      congrArg InducedCategory.Hom.hom h0
    have hact : ComponentCenter.act R Y.obj = 𝟙 Y.obj :=
      ((componentSubcategory_iff_unitor Y.obj).1 Y.property).2
    rw [← Category.comp_id h, ← hact, ← ComponentCenter.proj_incl,
      ComponentCenter.proj_naturality_assoc, ComponentCenter.incl_naturality, h1, comp_zero]
  have hmul := FPdimCat_eq_mul_FPdim_of_surjective k (Φ ⋙ forget _) D hdim hsurj
  have hle := hmax D hD
  rw [hmul, ← hd] at hle
  have hpos : 0 < FPdimCat k B :=
    one_pos.trans_le (one_le_FPdimCat_of_isFusion k B)
  rw [hmul] at hpos
  have hL1 : FPdim L ≤ 1 := by nlinarith
  have : IsFusion k (DrinfeldCenter N) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  exact exists_isMonHom_iso_unit_of_FPdim_lt_two k hL.2.2 (hL1.trans_lt one_lt_two)

end HigherFusion

end
