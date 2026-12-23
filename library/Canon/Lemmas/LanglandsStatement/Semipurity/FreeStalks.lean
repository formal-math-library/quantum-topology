import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage

/-!
# Stalks of free sheaves of modules on opens

The free sheaf on an open `U` has zero stalk outside `U`, and for `V ≤ U` the map of free sheaves
is an isomorphism on the stalks at the points of `V`. Both facts follow from the universal property
of the free sheaf, using sections supported in an open and direct images from an open.

## Main results

* `SheafOfModules.freeOnMap`, `SheafOfModules.freeOnEquiv_map_comp`.
* `SheafOfModules.isZero_stalkAb_freeOn`, `SheafOfModules.isIso_stalkAb_freeOnMap`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite LanglandsStatement

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The universal section of the free sheaf on an open. -/
def freeOnSection (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    (freeOn R U).val.obj (op U) :=
  freeOnEquiv U _ (𝟙 _)

/-- A map out of a free sheaf sends the universal section to the section it represents. -/
theorem app_freeOnSection {U : Opens X} {M : SheafOfModules.{u} R} (φ : freeOn R U ⟶ M) :
    φ.val.app (op U) (freeOnSection R U) = freeOnEquiv U M φ := by
  rw [freeOnSection, ← freeOnEquiv_comp, Category.id_comp]

variable (R) in
/-- The map of free sheaves of an inclusion of opens. -/
def freeOnMap {V U : Opens X} (h : V ≤ U) : freeOn R V ⟶ freeOn R U :=
  (freeOnEquiv V _).symm (restrictSection _ h (freeOnSection R U))

/-- Precomposition with the map of free sheaves is restriction of sections. -/
theorem freeOnEquiv_map_comp {V U : Opens X} (h : V ≤ U) {M : SheafOfModules.{u} R}
    (φ : freeOn R U ⟶ M) :
    freeOnEquiv V M (freeOnMap R h ≫ φ) = restrictSection M h (freeOnEquiv U M φ) := by
  rw [freeOnEquiv_comp, freeOnMap, AddEquiv.apply_symm_apply, ← restrictSection_app,
    app_freeOnSection]

/-- The maps of free sheaves compose. -/
theorem freeOnMap_comp {W V U : Opens X} (h : W ≤ V) (h' : V ≤ U) :
    freeOnMap R h ≫ freeOnMap R h' = freeOnMap R (h.trans h') := by
  apply (freeOnEquiv W _).injective
  rw [freeOnEquiv_map_comp, freeOnMap, freeOnMap, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, restrictSection_restrictSection]

/-- The free sheaf on an open has zero stalk outside it. -/
theorem isZero_stalkAb_freeOn {U : Opens X} {x : X} (hx : x ∉ U) :
    IsZero ((stalkAb R x).obj (freeOn R U)) := by
  let e : (sectionsSupportedIn (freeOn R U) U).val.obj (op U) :=
    ⟨freeOnSection R U, fun _ hy hyU => absurd hy hyU⟩
  have hs : (freeOnEquiv U _).symm e ≫ sectionsSupportedInι (freeOn R U) U = 𝟙 _ := by
    apply (freeOnEquiv U _).injective
    rw [freeOnEquiv_comp, AddEquiv.apply_symm_apply]
    rfl
  have h0 := isZero_stalkAb_sectionsSupportedIn (freeOn R U) hx
  rw [IsZero.iff_id_eq_zero, ← (stalkAb R x).map_id, ← hs, Functor.map_comp,
    h0.eq_of_tgt ((stalkAb R x).map ((freeOnEquiv U _).symm e)) 0, zero_comp]

/-- The unit of the direct image from an open is injective on the stalks at its points. -/
theorem eq_zero_of_toDirectImage {M : SheafOfModules.{u} R} {V : Opens X} {x : X} (hx : x ∈ V)
    {t : (stalkAb R x).obj M}
    (ht : (stalkAb R x).map (toDirectImage (sectionsSupportedInι M V)) t = 0) : t = 0 := by
  obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
  rw [stalkAb_map_stalkGerm] at ht
  obtain ⟨T, hxT, i, j, hij⟩ := TopCat.Presheaf.germ_eq
    ((openDirectImage V).obj M).val.presheaf x hW hW _ 0 (ht.trans (map_zero _).symm)
  have h0 : restrictSection M (inf_le_inf_left V i.le : V ⊓ T ≤ V ⊓ W)
      (restrictSection M inf_le_right s) = 0 :=
    hij.trans (map_zero _)
  rw [restrictSection_restrictSection] at h0
  refine (TopCat.Presheaf.germ_res_apply M.val.presheaf
    (homOfLE ((inf_le_right : V ⊓ T ≤ T).trans i.le)) x ⟨hx, hxT⟩ s).symm.trans ?_
  exact (congrArg _ h0).trans (map_zero _)

/-- The map of free sheaves is an isomorphism on stalks at the points of the smaller open. -/
theorem isIso_stalkAb_freeOnMap {V U : Opens X} (h : V ≤ U) {x : X} (hx : x ∈ V) :
    IsIso ((stalkAb R x).map (freeOnMap R h)) := by
  have hepi : Epi ((stalkAb R x).map (freeOnMap R h)) := by
    let p := cokernel.π (freeOnMap R h)
    have hη : toDirectImage (sectionsSupportedInι (cokernel (freeOnMap R h)) V) = 0 := by
      rw [← cancel_epi p, comp_zero]
      apply (freeOnEquiv U _).injective
      rw [freeOnEquiv_comp, map_zero]
      have h0 := congrArg (freeOnEquiv V (cokernel (freeOnMap R h)))
        (cokernel.condition (freeOnMap R h))
      rw [freeOnEquiv_map_comp, map_zero] at h0
      change restrictSection _ (inf_le_right : V ⊓ U ≤ U) (freeOnEquiv U _ p) = 0
      rw [← restrictSection_restrictSection _ (inf_le_left : V ⊓ U ≤ V) h]
      exact (congrArg _ h0).trans (map_zero _)
    have hQ : IsZero ((stalkAb R x).obj (cokernel (freeOnMap R h))) := by
      refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => ?_⟩
      suffices hz : ∀ t : (stalkAb R x).obj (cokernel (freeOnMap R h)), t = 0 from
        (hz a).trans (hz b).symm
      intro t
      refine eq_zero_of_toDirectImage hx ?_
      rw [hη, Functor.map_zero]
      rfl
    exact Preadditive.epi_of_isZero_cokernel _ (hQ.of_iso (PreservesCokernel.iso _ _).symm)
  have hmono : Mono ((stalkAb R x).map (freeOnMap R h)) := by
    let e : ((openDirectImage V).obj (freeOn R V)).val.obj (op U) :=
      restrictSection (freeOn R V) (inf_le_left : V ⊓ U ≤ V) (freeOnSection R V)
    have hρ : freeOnMap R h ≫ (freeOnEquiv U _).symm e =
        toDirectImage (sectionsSupportedInι (freeOn R V) V) := by
      apply (freeOnEquiv V _).injective
      rw [freeOnEquiv_map_comp, AddEquiv.apply_symm_apply, ← app_freeOnSection]
      change restrictSection (freeOn R V) (inf_le_inf_left V h) e =
        restrictSection (freeOn R V) (inf_le_right : V ⊓ V ≤ V) (freeOnSection R V)
      exact restrictSection_restrictSection _ _ _ _
    refine (AddCommGrpCat.mono_iff_injective _).2
      ((injective_iff_map_eq_zero _).2 fun t ht => eq_zero_of_toDirectImage hx ?_)
    rw [← hρ, Functor.map_comp, ConcreteCategory.comp_apply, ht, map_zero]
  exact isIso_of_mono_of_epi _

end SheafOfModules
