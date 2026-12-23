import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.CentreIso
import Canon.Published.HopfMonad.CenterComparison

/-!
# The Drinfeld centre and the modules of the central Hopf monad

The functors between the Drinfeld centre of a rigid category and the modules of its central Hopf
monad are written in two ways. The two versions are equal.

## Main results

* `Published.Links.CenterComparison.toModules_eq`: the functor from the centre to the modules.
* `Published.Links.CenterComparison.toCenter_eq`: the functor from the modules to the centre.
-/

universe v u

namespace Published.Links.CenterComparison

open CategoryTheory MonoidalCategory HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}
  (s : Z.Structure)

/-- **From the Drinfeld centre to the modules.** The functor
`CategoryTheory.Centralizer.Structure.toModules` from the Drinfeld centre to the modules of the
central Hopf monad is `Published.HopfMonad.centerToModules`. -/
theorem toModules_eq : s.toModules = centerToModules s := by
  have h : ∀ (a b : Center.forget C ⋙ s.toMonad.toFunctor ⟶ Center.forget C) (hu hu' ha ha'),
      a = b → s.toMonad.liftToAlgebra (Center.forget C) a hu ha =
        s.toMonad.liftToAlgebra (Center.forget C) b hu' ha' := by
    rintro a _ _ _ _ _ rfl
    rfl
  exact h _ _ _ _ _ _ (NatTrans.ext (funext fun M => (Z.centerAction_eq M).symm))

/-- **From the modules to the Drinfeld centre.** The functor
`CategoryTheory.Centralizer.Structure.toCenter` from the modules of the central Hopf monad to the
Drinfeld centre is `Published.HopfMonad.modulesToCenter`. -/
theorem toCenter_eq : s.toCenter = modulesToCenter s := by
  have h (M : s.toMonad.Algebra) : s.toCenter.obj M = (modulesToCenter s).obj M :=
    Sigma.ext rfl <| heq_of_eq <| CenterInduction.halfBraiding_ext fun Y =>
      congrArg (· ≫ Y ◁ M.a) (universalMap_eq Z M.A Y).symm
  refine CategoryTheory.Functor.ext h fun M N f => Center.Hom.ext ?_
  rw [Center.comp_f, Center.comp_f, CentralMonad.center_eqToHom_f, CentralMonad.center_eqToHom_f]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Published.Links.CenterComparison
