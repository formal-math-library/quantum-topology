/-
Müger centres along surjective braided functors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperTannakian
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.TransparentAlgebra
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Fermionic
import Canon.Lemmas.TensorCat.FPdimValues

/-!
# Braided functors from categories with Tannakian Müger centre

Let every object of a braided fusion category be a retract of an image of a braided functor. Then
the transparent objects are retracts of images of transparent objects. So the Müger centre of the
target is Tannakian if that of the source is.

## Main results

* `FurtherProofs.EmergentFermions.exists_transparent_retract`: transparent objects.
* `FurtherProofs.EmergentFermions.isTannakian_of_functor`: symmetric fusion categories.
* `FurtherProofs.EmergentFermions.isTannakian_mugerCenter_of_functor`: Müger centres.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory Limits TensorCat Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace FurtherProofs.EmergentFermions

/-- A transparent object is a retract of the image of a transparent object. -/
theorem exists_transparent_retract (k : Type w) [Field k] [IsAlgClosed k] {B : Type u}
    [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
    [IsFusion k B] {S : Type u'} [Category.{v'} S] [Preadditive S] [Linear k S]
    [MonoidalCategory S] [BraidedCategory S] [IsFusion k S] (F : B ⥤ S) [F.Braided] [F.Additive]
    [F.Linear k] (hF : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X))) {T : S} (hT : mugerCenter S T) :
    ∃ R, mugerCenter B R ∧ Nonempty (Retract T (F.obj R)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsLocallyFinite.hasKernels k B
  have := fun X Y : B => IsLocallyFinite.finite_hom (k := k) X Y
  have := fun X Y : S => IsLocallyFinite.finite_hom (k := k) X Y
  let _ := IsMultitensor.rigidCategory k B
  obtain ⟨R, ψ, hψ, hnat⟩ := exists_bijective_of_isSemisimple k F T
  have he (X) (g : X ⟶ R) : F.map g ≫ ψ R (𝟙 R) = ψ X g := by
    rw [← hnat, Category.comp_id]
  refine ⟨R, (mugerCenter_iff B).2 fun Y => centralize_of_injective F
    (fun X => (mugerCenter_iff S).1 hT _) (ψ R (𝟙 R)) (fun X g g' h => (hψ X).1 ?_) Y (ᘁY : B), ?_⟩
  · rw [← he X g, ← he X g']
    exact h
  · obtain ⟨X, ⟨r⟩⟩ := hF T
    obtain ⟨g, hg⟩ := (hψ X).2 r.r
    exact ⟨⟨r.i ≫ F.map g, ψ R (𝟙 R), by rw [Category.assoc, he, hg, r.retract]⟩⟩

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {B : Type u} [Category.{v'} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {S : Type u'}
  [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S] [BraidedCategory S]
  [IsFusion k S] (F : B ⥤ S) [F.Braided] [F.Additive] [F.Linear k]
  (hF : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X)))
include hF

/-- **A symmetric fusion category is Tannakian** if all objects are retracts of images of a braided
functor on a Tannakian category. -/
theorem isTannakian_of_functor (hS : ∀ X Y : S, Centralize X Y) (hB : IsTannakian k B) :
    IsTannakian k S := by
  obtain ⟨G, _, _, d, _, hd⟩ := hB
  obtain ⟨H, _, _, v, hv, hv2, e, _, hl, he⟩ := isSupergroupRep_of_symmetric k hS
  refine (eq_one_iff_isTannakian hv2 e he).1 (eq_one_of_forall_rho (k := k) v fun Y => ?_)
  let _ := inverseBraided d
  have : d.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : d.inverse.Linear k := d.inverseLinear k
  have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products e.inverse
  have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
  let P := d.inverse ⋙ F
  let K := P ⋙ e.functor
  have h1 (X Y) : μ K X Y ≫ K.map (FDRep.superBraiding 1 (Subgroup.one_mem _) X Y) =
      FDRep.superBraiding v hv (K.obj X) (K.obj Y) ≫ μ K Y X := by
    rw [FurtherTheory.superBraiding_one, comp_μ P, comp_μ P, Category.assoc, Functor.comp_map,
      ← e.functor.map_comp, Functor.LaxBraided.braided, e.functor.map_comp, ← Category.assoc, he,
      Category.assoc]
    rfl
  -- the parity of `S` is trivial on the images, so it is trivial
  have := fdRep_isFusion k G
  have := fdRep_isFusion k H
  have := FibreFunctor.preservesFiniteLimits_of_semisimple K fun X => exists_bicone_simple k X
  have := FibreFunctor.preservesFiniteColimits_of_semisimple K fun X => exists_bicone_simple k X
  have h2 (X) : K.map (FDRep.parity 1 (Subgroup.one_mem _) X) = FDRep.parity v hv (K.obj X) :=
    (map_parity (one_mul 1) ((pow_two v).symm.trans hv2) K h1 X).2 (by
      have h := FrobeniusPerron.FPdim_map_obj k k K X
      rw [FrobeniusPerron.FPdim_fdRep, FrobeniusPerron.FPdim_fdRep] at h
      exact_mod_cast h)
  obtain ⟨X, ⟨r⟩⟩ := hF (e.inverse.obj Y)
  let t : Retract Y (K.obj (d.functor.obj X)) := (Retract.ofIso (e.counitIso.app Y).symm).trans
    ((r.map e.functor).trans (.ofIso (e.functor.mapIso (F.mapIso (d.unitIso.app X)))))
  have h3 : FDRep.parity 1 (Subgroup.one_mem _) (d.functor.obj X) = 𝟙 _ :=
    Action.Hom.ext (map_one (Action.ρ (d.functor.obj X)))
  have h4 : FDRep.parity v hv Y = 𝟙 Y := by
    rw [← Category.comp_id (FDRep.parity v hv Y), ← t.retract, ← Category.assoc,
      parity_naturality, ← h2, h3, K.map_id, Category.comp_id]
  exact congr($(h4).hom.hom.hom)

/-- **The Müger centre stays Tannakian** along a braided functor whose images have all objects as
retracts. -/
theorem isTannakian_mugerCenter_of_functor [IsFusion k B]
    (hB : IsTannakian k (mugerCenter B).FullSubcategory) :
    IsTannakian k (mugerCenter S).FullSubcategory := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have : IsFusion k (mugerCenter S).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (mugerCenter S)
  have h (X : (mugerCenter B).FullSubcategory) :
      mugerCenter S (((mugerCenter B).ι ⋙ F).obj X) := (mugerCenter_iff S).2 fun Y => by
    obtain ⟨Z, ⟨r⟩⟩ := hF Y
    exact ((((mugerCenter_iff B).1 X.property Z).map F).symm.of_retract r).symm
  let Φ := (mugerCenter S).lift ((mugerCenter B).ι ⋙ F) h
  let _ : Φ.Monoidal := SubcategoryLift.monoidal (mugerCenter S) _ h
  let _ : Φ.Braided := ⟨fun X Y => ObjectProperty.hom_ext _
    (Functor.Braided.braided (F := (mugerCenter B).ι ⋙ F) X Y)⟩
  have : Φ.Additive := SubcategoryLift.additive (mugerCenter S) _ h
  have : Φ.Linear k := SubcategoryLift.linear (mugerCenter S) _ h
  refine isTannakian_of_functor Φ (fun T => ?_)
    (fun X Y => ObjectProperty.hom_ext _ (X.property Y.obj trivial)) hB
  obtain ⟨R, hR, ⟨r⟩⟩ := exists_transparent_retract k F hF T.property
  exact ⟨⟨R, hR⟩, ⟨⟨ObjectProperty.homMk r.i, ObjectProperty.homMk r.r,
    ObjectProperty.hom_ext _ r.retract⟩⟩⟩

end FurtherProofs.EmergentFermions
