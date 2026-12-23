import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.HigherFusion.FusionTwo.SuperspaceHomotopy
import Canon.Lemmas.FurtherNotions.PositiveDelooping

/-!
# Maps to the Witt space given by functorial contexts

A braided fusion category with Müger centre `sVect` is represented in the Witt space by every
context on one object with the category as endomorphisms of its unit.  The one-object delooping
maps to all of them, naturally, so they all give the same map up to homotopy.

## Main definition

* `HigherFusion.contextClass F hF`: the map to `Witt(sVect)` given by functorial contexts.

## Main result

* `HigherFusion.homotopic_omega_contextClass`: functorial contexts with the categories as
  endomorphisms of their units give every context back.
-/

universe u

open CategoryTheory ShortProofs.HigherFusion.WittVertices

namespace HigherFusion

variable {k : Type u} [Field k] (F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0)
  (hF : ∀ A, F.map (SVectNondegenerate.parityAction.app A) =
    (WittContext.parityAction 0).app (F.obj A))

/-- The map to `Witt(sVect)` from strings of compatible braided equivalences that is given by
contexts `F A` on one object, functorial in `A` and compatible with the parity. -/
noncomputable def contextClass : (SVectNondegenerate.parityAction (k := k)).superspace ⟶ witt k :=
  IdInvolution.superspaceMap F hF ≫ wittClass k

/-- The delooping of the endomorphisms of the unit of a context maps to the context. -/
noncomputable def positiveCounit :
    WittContext.endUnitFunctor ⋙ positiveDelooping k ⟶ 𝟭 (WittContext.{u, u} k 0) where
  app X := positiveExtendHom (𝟙 _)
  naturality X Y Φ := by
    refine (positiveExtendHom_comp _ _).symm.trans ?_
    refine compPositive_injective ((compPositive_positiveExtendHom _).trans ?_)
    refine Eq.trans ?_ ((compPositive_comp _ _).trans
      (congrArg (· ≫ _) (compPositive_positiveExtendHom _))).symm
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {F}

/-- Functorial contexts with the categories as endomorphisms of their units give every context
back, up to homotopy, from the endomorphisms of its unit. -/
theorem homotopic_omega_contextClass
    (η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor) {W : Superspace.{u + 1}}
    [SSet.KanComplex W.X] (w : witt k ⟶ W) :
    Superspace.Homotopic (omega k ≫ contextClass F hF ≫ w) (wittClass k ≫ w) := by
  have h {G : SVectNondegenerate k ⥤ WittContext.{u, u} k 0}
      (hG : ∀ A, G.map (SVectNondegenerate.parityAction.app A) =
        (WittContext.parityAction 0).app (G.obj A)) (X : WittContext.{u, u} k 0) :
      (WittContext.endUnitFunctor ⋙ G).map ((WittContext.parityAction 0).app X) =
        (WittContext.parityAction 0).app ((WittContext.endUnitFunctor ⋙ G).obj X) :=
    (congrArg G.map (SVectNondegenerate.Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl)
      fun _ => HEq.rfl)).trans (hG _)
  have h₁ := IdInvolution.homotopic_superspaceMap
    (Functor.whiskerLeft WittContext.endUnitFunctor (fromPositive η))
    (h positiveDelooping_map_parity) (h hF) (wittClass k ≫ w)
  exact h₁.symm.trans (IdInvolution.homotopic_superspaceMap positiveCounit
    (h positiveDelooping_map_parity) (fun _ => rfl) (wittClass k ≫ w))

end HigherFusion
