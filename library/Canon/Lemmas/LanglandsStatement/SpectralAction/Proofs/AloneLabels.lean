import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Operations
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.Labels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.LabelledSheaves
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour

/-!
# Labels of the Ran space as operators

The non-empty finite sets of labels are the operators with new labels over the module without
labels.  The transports along which these operators act, are forgotten and pull back are those of
the colours with one cluster.

## Main definitions and results

* `SatakeTheory.aloneLabels`: the sets of labels as operators.
* `SatakeTheory.IsTransportOf.act_of_aloneLabels`, `SatakeTheory.IsTransportOf.pullback_of_aloneLabels`,
  `SatakeTheory.IsTransportOf.forget_of_toColour`: the transports.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

open FurtherNotions (LabelSet)

noncomputable section

namespace SatakeTheory

/-- Transports do not see other names of functors and transformations. -/
theorem IsTransportOf.congr_app {O D : Type w} [Category.{0} O] [Category.{0} D]
    {K Y : SSet.{w}} {q : Y ⟶ nerve O} {F G F' G' : D ⥤ O} {α : F ⟶ G} {β : F' ⟶ G'}
    {t : K ⟶ nerve D} {s e : K ⟶ Y} (h : IsTransportOf q α t s e) (hF : F = F') (hG : G = G')
    (h' : ∀ j, α.app j ≍ β.app j) : IsTransportOf q β t s e := by
  obtain ⟨H, hH, hH'⟩ := h
  exact ⟨H, hH.trans (congrArg (_ ≫ ·) (nerveHomotopy_congr hF hG h')), hH'⟩

/-- The sets of labels as operators over the module without labels. -/
def aloneLabels : LabelSet.{u} ⥤ LabelledOperator.{u + 1} :=
  newLabels ⋙ NewLabels.over (PlainOperator.moduleObject 0)

/-- Their colours are the Hecke colours with one cluster. -/
theorem aloneLabels_colours : aloneLabels.{u} ⋙ LabelledOperator.colours = LabelSet.toColour :=
  congrArg (newLabels.{u} ⋙ ·)
    (NewLabels.over_comp_colours.trans NewLabels.toLabelSet_toColour.symm)

/-- Their modules are those with these labels. -/
theorem aloneLabels_relabel : aloneLabels.{u} ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke =
    LabelSet.toModule := by
  refine Functor.hext (fun _ => rfl) fun I J f => heq_of_eq ?_
  exact HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun a => Fin.elim0 a) rfl
    fun a => Fin.elim0 a

/-- An action of one colour with all its labels is the Hecke map. -/
private theorem heq_heckeMap {P : FactorisationOperad.{w}} {m : ℕ}
    (hP : P = (heckeObject.{w} m).points)
    (f : (⟨P, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{w}) ⟶ moduleObject (m + 1))
    (hf : ∀ a, ∃ l, f.act a = some l ∧ ∀ i, (l i).val = i.val) : f ≍ heckeMap.{w} m := by
  subst hP
  have e : f = heckeMap m := hom_moduleObject_ext rfl (fun a => by
      obtain ⟨l, hl, h⟩ := hf a
      exact hl.trans (congrArg some (funext fun i => Fin.ext (h i))))
    (funext fun i => Fin.elim0 i) fun a a' _ _ => Subsingleton.elim (α := Fin 1) _ _
  exact heq_of_eq e

variable {K Y : SSet.{u + 1}} {q : Y ⟶ nerve HeckeActionOperad.{u + 1}} {t : K ⟶ nerve LabelSet.{u}}
  {s e : K ⟶ Y}

/-- The new colour acts as the colour with these labels. -/
theorem IsTransportOf.act_of_aloneLabels
    (h : IsTransportOf q (Functor.whiskerRight LabelledOperator.act PlainOperator.toHecke)
      (t ≫ nerveMap aloneLabels) s e) : IsTransportOf q LabelSet.act t s e := by
  refine h.whiskerLeft.congr_app (congrArg (· ⋙ LanglandsTheory.withModule) aloneLabels_colours)
    aloneLabels_relabel fun J =>
      heq_heckeMap (Functor.congr_obj aloneLabels_colours J) _ fun a => ?_
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨fun i => i, rfl, fun _ => rfl⟩

/-- The module is pulled back to these labels. -/
theorem IsTransportOf.pullback_of_aloneLabels
    (h : IsTransportOf q (Functor.whiskerRight LabelledOperator.toRelabel PlainOperator.toHecke)
      (t ≫ nerveMap aloneLabels) s e) : IsTransportOf q LabelSet.pullback t s e := by
  refine h.whiskerLeft.congr_app rfl aloneLabels_relabel fun J => heq_of_eq ?_
  exact HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun a => Fin.elim0 a)
    (funext fun i => Fin.elim0 i) fun a => Fin.elim0 a

/-- The colour is forgotten. -/
theorem IsTransportOf.forget_of_toColour
    (h : IsTransportOf q (Functor.whiskerRight PlainOperator.forgetColours PlainOperator.toHecke)
      (t ≫ nerveMap LabelSet.toColour) s e) : IsTransportOf q LabelSet.forget t s e :=
  h.whiskerLeft.congr_app rfl rfl fun _ =>
    heq_of_eq (hom_moduleObject_ext rfl (fun _ => rfl) rfl fun _ _ ha => nomatch ha)

end SatakeTheory

end
