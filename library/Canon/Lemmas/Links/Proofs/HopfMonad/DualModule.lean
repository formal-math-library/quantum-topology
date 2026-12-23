import Canon.Lemmas.CategoryTheory.CentralMonad.Antipode
import Canon.Lemmas.Links.HopfMonad.CentralQuasitriangular
import Canon.Lemmas.Links.Proofs.HopfMonad.Centralizer
import Canon.Published.HopfMonad.CenterComparison
import Canon.Published.HopfMonad.DualModule

/-!
# The action of the central monad on a dual object

The objects of the Drinfeld centre of a rigid category are the modules of its central Hopf monad.
The right dual of an object of the centre is thus a module
(`CategoryTheory.CentralMonad.rightDualAction`), and it is the dual module
`Published.HopfMonad.dualModule`.

## Main results

* `Published.Links.DualModule.rightDualAction_eq`: the two actions are equal.
-/

universe v u

open CategoryTheory MonoidalCategory CentralMonad Published.HopfMonad

namespace Published.Links.DualModule

attribute [local instance] isHopfMonad_toMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The counit at an object of the centre is the action of its half-braiding. -/
theorem counit_f (K : ∀ V : C, ConjCoend V) (Y : Center C) :
    (counit K Y).f = actionOfBraiding K Y.2 := by
  refine (actionOfBraiding_eq K fun X => ?_).symm
  refine ((K Y.1).u_lift Y (𝟙 Y.1) X).trans ?_
  rw [id_whiskerRight, Category.id_comp]

/-- The action on the dual of an object of the centre, for the conjugation coends of a
centralizer. -/
theorem rightDualAction_conjCoend {Z : Centralizer C} (s : Z.Structure)
    (S : s.toMonad.LeftAntipode) (Y : Center C) :
    rightDualAction Z.conjCoend Y = (dualModule S ((centerToModules s).obj Y)).a := by
  have := (isHopfMonad_toMonad s).isIso_leftFusion (Y.1ᘁ : C) ((centerToModules s).obj Y).A
  refine Monad.eq_of_pairing (T := s.toMonad) ((centerToModules s).obj Y) ?_
  refine Eq.trans ?_ (S.dualAction_evaluation ((centerToModules s).obj Y)).symm
  have h := (rightDualAction_evaluation Z.conjCoend Y).symm
  rw [counit_f, ← Z.centerAction_eq, ← s.δ_eq, ← s.ε_eq, ← Z.map_eq] at h
  exact h

/-- **The action on a dual object.** For every family `K` of conjugation coends and every object `Y`
of the Drinfeld centre, `CategoryTheory.CentralMonad.rightDualAction K Y` is the action of the dual
module `Published.HopfMonad.dualModule` of the module of `Y`, for the structure maps `s` of the
central Hopf monad and its left antipode `S`. -/
theorem rightDualAction_eq (K : ∀ V : C, ConjCoend V) (s : (centralizerOfConjCoend K).Structure)
    (S : s.toMonad.LeftAntipode) (Y : Center C) :
    rightDualAction K Y = (dualModule S ((centerToModules s).obj Y)).a := by
  have h := CentralizerCoend.conjCoend_centralizerOfConjCoend K
  exact eq_of_heq ((congr_arg_heq (fun K => rightDualAction K Y) h).symm.trans
    (heq_of_eq (rightDualAction_conjCoend s S Y)))

end Published.Links.DualModule
