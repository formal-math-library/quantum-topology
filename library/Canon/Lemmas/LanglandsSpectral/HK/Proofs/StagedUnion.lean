import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.IndProper.IndSchemeStages
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# Left adjoints for crystals on a union of stages

Let subfunctors exhaust a functor of points on reduced algebras, any two of them lying in a third.
No scheme or finiteness enters: a map out of the functor has universally left adjointable de Rham
map when its restrictions to the stages and the inclusions of the stages in one another do.

## Main results

* `LanglandsSpectral.isUniversallyLeftAdjointable_functorDeRham_stage`
* `LanglandsSpectral.isUniversallyLeftAdjointable_functorDeRham_of_stages`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry
open DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {J : Type u}
  {Z : J → CommAlgCat.{u} k ⥤ Type u} {F G : CommAlgCat.{u} k ⥤ Type u} (ι : ∀ j, Z j ⟶ F)
  (hinj : ∀ j B, Function.Injective ((ι j).app B))
  (hexh : ∀ B : CommAlgCat.{u} k, IsReduced B → ∀ x : F.obj B, ∃ j z, (ι j).app B z = x)
  (htrans : ∀ a b, ∃ c, ∃ (s : Z a ⟶ Z c) (t : Z b ⟶ Z c), s ≫ ι c = ι a ∧ t ≫ ι c = ι b ∧
    IsUniversallyLeftAdjointable ((functorDeRham k).map s))

include hinj hexh htrans

/-- **The stages of a union are universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_functorDeRham_stage (a : J) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (ι a)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  rw [isUniversallyLeftAdjointable_iff_forall]
  intro A t
  obtain ⟨R, ξ, hξ⟩ := exists_element_functorDeRham t
  obtain ⟨b, z, hz⟩ := hexh R.obj R.property ξ
  obtain ⟨c, s, v, hs, hv, hU⟩ := htrans a b
  obtain ⟨t₀, ht₀⟩ := hξ (ι c) (v.app R.obj z) (by
    rw [← hz, ← hv, NatTrans.comp_app_apply])
  rw [← ht₀]
  refine hasKeptUniversalArrows_functorDeRham_of_isPullback (a := 𝟙 (Z a)) ?_ hU t₀
  refine IsPullback.of_forall_isPullback_app fun B => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun p q h => h.1, fun x y h => ⟨x, rfl, hinj c B ?_⟩⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, Category.id_comp, hs]
  · rw [← NatTrans.comp_app_apply, hs]
    exact h

/-- **A union of stages universally left adjointable over the target has it.** -/
theorem isUniversallyLeftAdjointable_functorDeRham_of_stages (q : F ⟶ G)
    (hq : ∀ j, IsUniversallyLeftAdjointable ((functorDeRham k).map (ι j ≫ q))) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map q) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
  let D := functorDeRham k
  let g := fun a => D.map (ι a)
  refine IsUniversallyLeftAdjointable.of_forall_comp (g := g) (fun a A t =>
    (isUniversallyLeftAdjointable_functorDeRham_stage ι hinj hexh htrans
      a).isLeftAdjointableAt_field _) (fun A t M hM => ?_) fun a => ?_
  · suffices IsIso (0 : M ⟶ M) by
      rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]
    refine isIso_of_forall_pullback_spec (isCoCartesianFamily_moduleFamilyProj k) 0 fun B x => ?_
    obtain ⟨R', ξ, hξ⟩ := exists_element_functorDeRham (x ≫ fibreProduct.fst (D.map q) t)
    obtain ⟨c, y, hy⟩ := hexh R'.obj R'.property ξ
    obtain ⟨p, hp⟩ := hξ (ι c) y hy
    have sq := fibreProduct.isPullback_fst_mapLeft (g c) (D.map q) t
    have w : p.hom.left ≫ (g c).hom.left = x.hom.left ≫ (fibreProduct.fst (D.map q) t).hom.left :=
      fibreProduct.left_congr hp
    let L : Prestack.Spec B ⟶ Prestack.fibreProduct (g c ≫ D.map q) t :=
      ObjectProperty.homMk (Over.homMk (sq.lift _ _ w) (by
        rw [← Over.w (fibreProduct.fst (g c ≫ D.map q) t).hom, sq.lift_fst_assoc]
        exact Over.w p.hom))
    have hL : L ≫ fibreProduct.mapLeft (g c) rfl = x :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ w))
    have hz : IsZero ((sheafPullback x).obj M) := by
      rw [← hL, sheafPullback_comp]
      exact (sheafPullback L).map_isZero (hM c)
    exact isIso_of_source_target_iso_zero _ hz.isoZero hz.isoZero
  · rw [← D.map_comp]
    exact hq a

end LanglandsSpectral
