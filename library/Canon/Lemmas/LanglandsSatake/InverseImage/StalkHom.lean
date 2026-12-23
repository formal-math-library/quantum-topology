import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact

/-!
# Maps of sheaves of modules from maps of stalks

A family of germs which near each point is that of a section glues to one section. So a family of
linear maps of stalks which near each point and each germ is given by a pair of sections is a map
of sheaves of modules, invertible if the maps of stalks are.

## Main results

* `SheafOfModules.exists_section_of_germs`
* `SheafOfModules.exists_hom_of_stalkMaps`
* `SheafOfModules.isIso_of_bijective_stalkMaps`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite ClassicalLanglands
open ClassicalLanglands.DerivedTensor (ringStalk ringGerm stalkObj moduleGerm)

namespace SheafOfModules

variable {Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {M N : SheafOfModules.{u} R}

/-- Sections with equal germs are equal. -/
theorem eq_of_moduleGerm_eq {U : Opens Y} {s t : N.val.obj (op U)}
    (h : ∀ y (hy : y ∈ U), moduleGerm N.val U y hy s = moduleGerm N.val U y hy t) : s = t :=
  TopCat.Presheaf.section_ext (⟨N.val.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} Y)
    U s t h

/-- **Germs which are locally those of sections are the germs of a section.** -/
theorem exists_section_of_germs {U : Opens Y} (g : ∀ y, y ∈ U → stalkObj N.val y)
    (h : ∀ y ∈ U, ∃ (V : Opens Y) (hV : V ≤ U), y ∈ V ∧ ∃ t : N.val.obj (op V),
      ∀ z (hz : z ∈ V), moduleGerm N.val V z hz t = g z (hV hz)) :
    ∃ s : N.val.obj (op U), ∀ y (hy : y ∈ U), moduleGerm N.val U y hy s = g y hy := by
  choose V hV hmem t ht using fun y : U => h y.1 y.2
  let F : TopCat.Sheaf AddCommGrpCat.{u} Y := ⟨N.val.presheaf, N.isSheaf⟩
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' V U (fun y => homOfLE (hV y))
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩) t fun a b => by
      refine eq_of_moduleGerm_eq fun z hz => ?_
      exact ((TopCat.Presheaf.germ_res_apply N.val.presheaf (Opens.infLELeft _ _) z hz _).trans
        (ht a z hz.1)).trans ((TopCat.Presheaf.germ_res_apply N.val.presheaf
          (Opens.infLERight _ _) z hz _).trans (ht b z hz.2)).symm
  refine ⟨s, fun y hy => ?_⟩
  refine Eq.trans ?_ ((congrArg (moduleGerm N.val _ y (hmem ⟨y, hy⟩)) (hs ⟨y, hy⟩)).trans
    (ht ⟨y, hy⟩ y _))
  exact (DerivedTensor.moduleGerm_res (hV ⟨y, hy⟩) _ s).symm

/-- **A map of sheaves of modules from maps of stalks.** -/
theorem exists_hom_of_stalkMaps (θ : ∀ y, stalkObj M.val y →+ stalkObj N.val y)
    (hlin : ∀ y (r : ringStalk R.obj y) (q : stalkObj M.val y), θ y (r • q) = r • θ y q)
    (hloc : ∀ y (q : stalkObj M.val y), ∃ (V : Opens Y) (hy : y ∈ V) (a : M.val.obj (op V))
      (b : N.val.obj (op V)), moduleGerm M.val V y hy a = q ∧
        ∀ z (hz : z ∈ V), moduleGerm N.val V z hz b = θ z (moduleGerm M.val V z hz a)) :
    ∃ f : M ⟶ N, ∀ (U : Opens Y) y (hy : y ∈ U) (s : M.val.obj (op U)),
      moduleGerm N.val U y hy (f.val.app (op U) s) = θ y (moduleGerm M.val U y hy s) := by
  have hex (U : Opens Y) (s : M.val.obj (op U)) :=
    exists_section_of_germs (N := N) (U := U)
      (fun y hy => θ y (moduleGerm M.val U y hy s)) fun y hy => by
      obtain ⟨V, hyV, a, b, ha, hb⟩ := hloc y (moduleGerm M.val U y hy s)
      obtain ⟨W, hyW, iV, iU, e⟩ := TopCat.Presheaf.germ_eq M.val.presheaf y hyV hy a s ha
      refine ⟨W, iU.le, hyW, N.val.map iV.op b, fun z hz => ?_⟩
      refine ((DerivedTensor.moduleGerm_res iV.le hz b).trans (hb z _)).trans
        (congrArg (θ z) ?_)
      exact ((DerivedTensor.moduleGerm_res iV.le hz a).symm.trans
        (congrArg (moduleGerm M.val W z hz) e)).trans (DerivedTensor.moduleGerm_res iU.le hz s)
  choose app happ using hex
  let φ (U : (Opens Y)ᵒᵖ) : M.val.obj U →+ N.val.obj U :=
    AddMonoidHom.mk' (app U.unop) fun s t => eq_of_moduleGerm_eq fun y hy => by
      rw [map_add, happ, happ, happ, map_add, map_add]
  let ψ : M.val.presheaf ⟶ N.val.presheaf :=
    { app := fun U => AddCommGrpCat.ofHom (φ U)
      naturality := fun U V i => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s =>
        eq_of_moduleGerm_eq fun y hy => by
          refine (happ V.unop (M.val.map i s) y hy).trans ?_
          refine Eq.trans ?_ (DerivedTensor.moduleGerm_res i.unop.le hy (app U.unop s)).symm
          exact (congrArg (θ y) (DerivedTensor.moduleGerm_res i.unop.le hy s)).trans
            (happ U.unop s y _).symm }
  refine ⟨⟨PresheafOfModules.homMk ψ fun U r s => eq_of_moduleGerm_eq fun y hy => ?_⟩,
    fun U y hy s => happ U s y hy⟩
  refine (happ U.unop (r • s) y hy).trans ?_
  rw [DerivedTensor.moduleGerm_smul, hlin]
  exact (congrArg (_ • ·) (happ U.unop s y hy).symm).trans
    (DerivedTensor.moduleGerm_smul hy r _).symm

/-- A map given on germs by bijections of stalks is invertible. -/
theorem isIso_of_bijective_stalkMaps (f : M ⟶ N) (θ : ∀ y, stalkObj M.val y →+ stalkObj N.val y)
    (hf : ∀ (U : Opens Y) y (hy : y ∈ U) (s : M.val.obj (op U)),
      moduleGerm N.val U y hy (f.val.app (op U) s) = θ y (moduleGerm M.val U y hy s))
    (hθ : ∀ y, Function.Bijective (θ y)) : IsIso f := by
  refine isIso_of_stalkAb f fun y => ?_
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  have e : ((stalkAb R y).map f : _ → _) = θ y := funext fun q => by
    obtain ⟨U, hy, s, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) q
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (F := M.val.presheaf) U y hy
      ((PresheafOfModules.toPresheaf R.obj).map f.val) s).trans (hf U y hy s)
  exact e ▸ hθ y

end SheafOfModules
