import Canon.Lemmas.CategoryTheory.CentralMonad.CentralizerOfConjCoend
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso
import Canon.Lemmas.Links.HopfMonad.CentralQuasitriangular
import Canon.Published.HopfMonad.ModuleBraiding

/-!
# The braiding of modules over the central Hopf monad

A family `K` of conjugation coends of the objects of a rigid category gives the central Hopf monad
of the category. Two morphisms `K M ⟶ M` and `K N ⟶ N` give the map
`CategoryTheory.CentralMonad.tauHom` from `M ⊗ N` to `N ⊗ M`. When the two morphisms are module
structures, it is the braiding `Published.HopfMonad.moduleBraiding` of the two modules for the
canonical R-matrix of the monad.

## Main results

* `Published.Links.ModuleBraiding.moduleBraiding_eq_tauHom`: the two maps agree.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published.Links.ModuleBraiding

open HopfMonad

attribute [local instance] isHopfMonad_toMonad Monad.Algebra.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- **The braiding of modules.** Let `K` be a family of conjugation coends of a rigid category. For
two modules over its central Hopf monad the map `CategoryTheory.CentralMonad.tauHom` is the braiding
`Published.HopfMonad.moduleBraiding` that the canonical R-matrix gives. -/
theorem moduleBraiding_eq_tauHom (K : ∀ V : C, ConjCoend V)
    (s : (CentralMonad.centralizerOfConjCoend K).Structure) (M N : s.toMonad.Algebra) :
    (moduleBraiding (isRMatrix_rMatrix s) M N).hom.f = CentralMonad.tauHom K M.a N.a := by
  have hl (V : C) : (CentralMonad.centralizerOfConjCoend K).leg V = CentralMonad.unbend (K V) :=
    funext fun Y => Iso.inv_hom_id_assoc (α_ (Yᘁ : C) V Y) _
  have hu (V Y : C) : ((CentralMonad.centralizerOfConjCoend K).conjCoend V).u Y = (K V).u Y :=
    (congrArg (CentralMonad.bend · Y) (hl V)).trans (CentralMonad.bend_unbend (K V) Y)
  change s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a) = _
  rw [s.rMatrix_eq, ConjCoend.ι, hu, hu]
  rfl

end Published.Links.ModuleBraiding
