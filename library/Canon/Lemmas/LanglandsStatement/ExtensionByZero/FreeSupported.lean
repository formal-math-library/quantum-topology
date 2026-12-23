import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator

/-!
# The part supported in an open of a sheaf that is free there

A map of sheaves of modules is an isomorphism on the stalk at a point with small neighbourhoods over
which it is bijective. So the part supported in an open `U` of a sheaf that is freely generated on
`U` by one section is the free sheaf on `U`.

## Main results

* `LanglandsStatement.isIso_stalkAb_of_bijective`: the stalks.
* `LanglandsStatement.isIso_sectionHom_supported`: the part supported in an open.
-/

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A map is an isomorphism on the stalk at a point with small neighbourhoods over which it is
bijective. -/
theorem isIso_stalkAb_of_bijective {M N : SheafOfModules.{u} R} (f : M ⟶ N) (x : X)
    (h : ∀ W : Opens X, x ∈ W → ∃ V ≤ W, x ∈ V ∧ Function.Bijective (f.val.app (op V))) :
    IsIso ((stalkAb R x).map f) := by
  have hres : ∀ (P : SheafOfModules.{u} R) {V W : Opens X} (i : V ≤ W) (hx : x ∈ V)
      (s : P.val.obj (op W)), stalkGerm P V x hx (restrictSection P i s) =
        stalkGerm P W x (i hx) s := fun P V W i hx s =>
    TopCat.Presheaf.germ_res_apply P.val.presheaf (homOfLE i) x hx s
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero ((stalkAb R x).map f).hom).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨T, hxT, i, j, hij⟩ := TopCat.Presheaf.germ_eq N.val.presheaf x hW hW _ 0
      (((stalkAb_map_stalkGerm f W x hW s).symm.trans ht).trans (map_zero _).symm)
    obtain ⟨V, hV, hxV, hb⟩ := h T hxT
    have h0 : restrictSection N (hV.trans i.le) (f.val.app (op W) s) = 0 :=
      (restrictSection_restrictSection N hV i.le _).symm.trans
        ((congrArg (restrictSection N hV) (hij.trans (map_zero _))).trans (map_zero _))
    rw [← hres M (hV.trans i.le) hxV]
    refine (congrArg _ (hb.1 ?_)).trans (map_zero _)
    exact ((restrictSection_app f _ s).symm.trans h0).trans (map_zero (f.val.app (op V)).hom).symm
  · obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨V, hV, hxV, hb⟩ := h W hW
    obtain ⟨r, hr⟩ := hb.2 (restrictSection N hV s)
    exact ⟨stalkGerm M V x hxV r, (stalkAb_map_stalkGerm f V x hxV r).trans
      ((congrArg _ hr).trans (hres N hV hxV s))⟩

/-- The part supported in an open of a sheaf that is freely generated there by a section is the free
sheaf on the open. -/
theorem isIso_sectionHom_supported (M : SheafOfModules.{u} R) (U : Opens X)
    (s : (sectionsSupportedIn M U).val.obj (op U))
    (h : ∀ x ∈ U, ∀ W : Opens X, x ∈ W → ∃ (V : Opens X) (hV : V ≤ U), V ≤ W ∧ x ∈ V ∧
      Function.Bijective fun r : R.obj.obj (op V) => r • restrictSection M hV s.1) :
    IsIso (sectionHom U s) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ U
  · refine isIso_stalkAb_of_bijective _ x fun W hW => ?_
    obtain ⟨V, hV, hVW, hxV, hb⟩ := h x hx W hW
    refine ⟨V, hVW, hxV, ?_⟩
    have key : ∀ r : R.obj.obj (op V), ((sectionHom U s).val.app (op V)
        (r • restrictSection (freeOn R U) hV (freeOnSection R U))).1 =
          r • restrictSection M hV s.1 := fun r => by
      refine (congrArg Subtype.val (((sectionHom U s).val.app (op V)).hom.map_smul r _)).trans ?_
      refine congrArg (r • ·) ?_
      exact congrArg Subtype.val ((restrictSection_app (sectionHom U s) hV _).symm.trans
        (congrArg (restrictSection _ hV) (sectionHom_app U s)))
    have hf := bijective_smul_restrictSection (R := R) U hV
    refine ⟨fun a b hab => ?_, fun t => ?_⟩
    · obtain ⟨r, rfl⟩ := hf.2 a
      obtain ⟨r', rfl⟩ := hf.2 b
      rw [hb.1 ((key r).symm.trans ((congrArg Subtype.val hab).trans (key r')))]
    · obtain ⟨r, hr⟩ := hb.2 t.1
      exact ⟨_, Subtype.ext ((key r).trans hr)⟩
  · exact (isZero_stalkAb_freeOn hx).isIso (isZero_stalkAb_sectionsSupportedIn M hx) _

end LanglandsStatement

end
