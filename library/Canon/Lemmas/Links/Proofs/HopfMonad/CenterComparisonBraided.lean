import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.CentreIso
import Canon.Published.HopfMonad.CenterComparisonBraided

/-!
# The braided functor from the Drinfeld centre to the modules of the central Hopf monad

Let `C` be a rigid monoidal category with a centralizer, and let `s` be the structure maps of its
central Hopf monad. There are two versions of the functor from the Drinfeld centre of `C` to the
modules of the monad. In `CategoryTheory.Centralizer.Structure.toModules` the monad acts through the
universal families `V ⊗ Y ⟶ Y ⊗ Z V`, in `Published.HopfMonad.centerToModules` through the coends.
The functors, their strict monoidal structures, the braidings of the modules and the braided
structures are equal.

## Main results

* `Published.Links.CenterComparisonBraided.toModulesCoreMonoidal_eq`: the monoidal functors.
* `Published.Links.CenterComparisonBraided.toModulesBraided_eq`: the braided functors.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Published.HopfMonad

namespace Published.Links.CenterComparisonBraided

section General

variable {C : Type u} [Category.{v} C]

/-- Isomorphisms of modules with the same underlying morphism are equal. -/
theorem heq_of_hom_f {T : Monad C} {A A' B B' : T.Algebra} (hA : A = A') (hB : B = B')
    {e : A ≅ B} {e' : A' ≅ B'} (h : HEq e.hom.f e'.hom.f) : HEq e e' := by
  subst hA hB
  exact heq_of_eq (Iso.ext (Monad.Algebra.Hom.ext (eq_of_heq h)))

variable [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- Equal functors with the same comparison isomorphisms are equal monoidal functors. -/
theorem sigma_coreMonoidal_ext {F G : C ⥤ D} (h : F = G) {m : F.CoreMonoidal} {m' : G.CoreMonoidal}
    (hε : HEq m.εIso m'.εIso) (hμ : ∀ M N, HEq (m.μIso M N) (m'.μIso M N)) :
    (⟨F, m⟩ : Σ F : C ⥤ D, F.CoreMonoidal) = ⟨G, m'⟩ := by
  subst h
  cases m
  cases m'
  obtain rfl := eq_of_heq hε
  obtain rfl := funext fun M => funext fun N => eq_of_heq (hμ M N)
  rfl

/-- Equal monoidal functors between braided categories are equal braided functors. -/
theorem sigma_braided_ext [BraidedCategory C] [BraidedCategory D] {F G : C ⥤ D} {m : F.CoreMonoidal}
    {m' : G.CoreMonoidal} (h : (⟨F, m⟩ : Σ F : C ⥤ D, F.CoreMonoidal) = ⟨G, m'⟩) {b : F.Braided}
    {b' : G.Braided} (hb : b.toMonoidal = m.toMonoidal) (hb' : b'.toMonoidal = m'.toMonoidal) :
    (⟨F, b⟩ : Σ F : C ⥤ D, F.Braided) = ⟨G, b'⟩ := by
  cases h
  cases b
  cases b'
  cases hb
  cases hb'
  rfl

end General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {Z : Centralizer C} (s : Z.Structure)

attribute [local instance] isHopfMonad_toMonad Monad.Algebra.monoidalCategory

/-- The two functors from the centre to the modules are equal. -/
theorem toModules_eq : s.toModules = centerToModules s := by
  have h : s.centerActionNatTrans =
      { app := Z.centerAction, naturality := fun _ _ f => map_centerAction Z f } := by
    ext M
    exact (Z.centerAction_eq M).symm
  simp only [Centralizer.Structure.toModules, centerToModules, h]

/-- **The strict monoidal functor.** The functor from the centre to the modules with its monoidal
structure `CategoryTheory.Centralizer.Structure.toModulesCoreMonoidal` is the one with the monoidal
structure `Published.HopfMonad.centerToModulesCoreMonoidal`, which underlies the braided functor
`Published.HopfMonad.centerToModulesBraided`. -/
theorem toModulesCoreMonoidal_eq :
    (⟨s.toModules, s.toModulesCoreMonoidal⟩ :
      Σ F : Center C ⥤ s.toMonad.Algebra, F.CoreMonoidal) =
      ⟨centerToModules s, centerToModulesCoreMonoidal s⟩ :=
  have h : ∀ M, s.toModules.obj M = (centerToModules s).obj M :=
    Functor.congr_obj (toModules_eq s)
  sigma_coreMonoidal_ext (toModules_eq s) (heq_of_hom_f rfl (h _) HEq.rfl) fun M N =>
    heq_of_hom_f (congrArg₂ _ (h M) (h N)) (h _) HEq.rfl

/-- **The braided functor.** The braiding of the modules, the functor from the centre and its
braided structure `CategoryTheory.Centralizer.Structure.toModulesBraided` are those of
`Published.HopfMonad.centerToModulesBraided`. -/
theorem toModulesBraided_eq :
    (⟨s.modulesBraiding, s.toModules, s.toModulesBraided⟩ :
      Σ (_ : BraidedCategory s.toMonad.Algebra) (F : Center C ⥤ s.toMonad.Algebra), F.Braided) =
      ⟨modulesBraidedCategory (isRMatrix_rMatrix s), centerToModules s,
        centerToModulesBraided s⟩ :=
  letI := s.modulesBraiding
  congrArg (Sigma.mk s.modulesBraiding) (sigma_braided_ext (toModulesCoreMonoidal_eq s) rfl rfl)

end Published.Links.CenterComparisonBraided
