import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.WholeColours

/-!
# Modules with the labels of the Ran space

The non-empty finite sets of labels and their surjections index modules with these labels.  A Hecke
colour with the same labels acts on a module without labels, which can also be pulled back to them.

## Main definitions

* `FurtherNotions.LabelSet.toModule`: the modules with these labels.
* `FurtherNotions.LabelSet.act`, `FurtherNotions.LabelSet.forget`, `FurtherNotions.LabelSet.pullback`: the
  colour acts, the colour is forgotten, and the module without labels is pulled back.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace FurtherNotions.LabelSet

/-- **The modules with these labels**, with restriction to diagonals. -/
noncomputable def toModule : LabelSet.{u} ⥤ HeckeActionOperad.{u + 1} where
  obj J := moduleObject (J.last + 1)
  map φ := ofPoints (𝟙 _) φ.1
  map_id _ := Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl fun _ _ => Iff.rfl
  map_comp _ _ := Hom.ext_of (Category.id_comp _).symm (funext fun i => Fin.elim0 i)
    (fun a => Fin.elim0 a) rfl fun a => Fin.elim0 a

/-- The colour with these labels acts on the module without labels. -/
noncomputable def act : toColour.{u} ⋙ LanglandsTheory.withModule ⟶ toModule where
  app J := heckeMap J.last
  naturality I J φ := by
    refine SatakeTheory.action_hom_ext (SatakeTheory.factorisation_hom_ext (funext fun _ => rfl)
      (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i) (fun a => ?_)
      (funext fun i => Fin.elim0 i) fun a a' h h' hb => ?_
    · exact (compAct_of_index (ofPoints (toColour.map φ) id) (heckeMap J.last) (b := a) rfl).trans
        (compAct_of_none (heckeMap I.last) (toModule.map φ) (a := a) rfl).symm
    · exact absurd hb ((Subsingleton.elim (α := Fin 1) a a') ▸ Hom.before_irrefl _ a)

/-- The colour with these labels is forgotten. -/
noncomputable def forget :
    toColour.{u} ⋙ LanglandsTheory.withModule ⟶ (Functor.const _).obj (moduleObject 0) where
  app J := ofPoints (forgetColour J.last) id
  naturality I J φ := by
    refine SatakeTheory.action_hom_ext (SatakeTheory.factorisation_hom_ext (funext fun _ => rfl)
      (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i) (fun a => ?_)
      (funext fun i => Fin.elim0 i) fun a a' h h' hb => ?_
    · exact (compAct_of_index (ofPoints (toColour.map φ) id) (ofPoints (forgetColour J.last) id)
        (b := a) rfl).trans (compAct_of_none (ofPoints (forgetColour I.last) id)
          (𝟙 (moduleObject 0)) (a := a) rfl).symm
    · exact absurd hb ((Subsingleton.elim (α := Fin 1) a a') ▸ Hom.before_irrefl _ a)

/-- The module without labels is pulled back to these labels. -/
noncomputable def pullback : (Functor.const LabelSet.{u}).obj (moduleObject 0) ⟶ toModule where
  app _ := ofPoints (𝟙 _) Fin.elim0
  naturality _ _ _ := Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun a => Fin.elim0 a)
    (funext fun i => Fin.elim0 i) fun a => Fin.elim0 a

end FurtherNotions.LabelSet
