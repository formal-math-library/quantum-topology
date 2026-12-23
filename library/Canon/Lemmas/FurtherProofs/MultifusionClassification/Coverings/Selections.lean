/-
The superspaces of a numbered covering and of the selections of its points.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.CoveringSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictMaps

/-!
# Maps from a numbered covering and from its selections

## Main definitions

* `selectionMap`: the inclusion of a numbered covering in its selections, as a map of superspaces.
* `numbersMap`: the map to the nerve of the groupoid of finite sets that classifies a covering.
* `strictLifts`: equivariant maps from a covering to `B` with equivariant maps from its selections
  to `W`.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion Limits

namespace FurtherProofs.MultifusionClassification

variable {Q : Type w} [Category.{v} Q] (τ : IdInvolution Q) (s : Q ⥤ Numbers)

/-- The involution of the selections of a covering. -/
def selectionInvolution : IdInvolution (Selection s) where
  app x := τ.app x.base
  naturality f := τ.naturality f
  square x := τ.square x.base

variable (hs : ∀ q, s.map (τ.app q) = 𝟙 (s.obj q))

/-- The inclusion of a covering in its selections, as a map of superspaces. -/
noncomputable def selectionMap :
    (coveringInvolution τ s hs).superspace ⟶ (selectionInvolution τ s).superspace :=
  IdInvolution.superspaceMap (Selection.ofElements s) fun _ => rfl

include hs in
theorem map_pow_eq_id (z : Parity.{max w v}) (q : Q) : s.map (τ.pow z q) = 𝟙 (s.obj q) := by
  unfold IdInvolution.pow
  split
  · exact s.map_id q
  · exact hs q

/-- The map to the nerve of the groupoid of finite sets that classifies a covering. -/
noncomputable def numbersMap : τ.superspace ⟶ numbersSpace.{max w v} where
  hom := { app := fun _ => ↾fun x => ⟨x ⋙ s⟩ }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ z x => ULift.ext _ _
    (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact (s.map_comp _ _).trans ((congrArg (s.map (x.map f) ≫ ·)
        (map_pow_eq_id τ s hs (z.map f) (x.obj j))).trans (Category.comp_id _)))

/-- Equivariant maps from a covering to `B`, and from its selections to `W`. -/
noncomputable abbrev strictLifts {B W : Superspace.{max w v}} (Br : B ⟶ W) : SSet.{max w v} :=
  pullback (strictMapsPost (coveringInvolution τ s hs).superspace Br)
    (strictMapsPre (selectionMap τ s hs) W)

end FurtherProofs.MultifusionClassification
