import Canon.Lemmas.CobordismProgram.SpectrumRealisation.Adjunction
import Canon.Lemmas.StableHomotopy.ActMap
import Mathlib.CategoryTheory.Action.Basic

/-!
# Naive equivariant spectra and spectra of simplicial sets with an action

For a discrete group `G` geometric realisation and the singular complex are an adjunction between
spectra of simplicial sets with an action of `G` and naive `G`-spectra.

## Main definitions

* `GSpectrum.singularAction G`: the singular complex of a naive `G`-spectrum, with its action.
* `GSpectrum.realisationAction G`: the realisation of a spectrum with an action.
* `GSpectrum.realisationActionAdjunction G`: the adjunction.
-/

open CategoryTheory CobordismProgram

noncomputable section

namespace GSpectrum

variable (G : Type) [Group G] [TopologicalSpace G]

/-- A naive `G`-spectrum as a spectrum with an action of the group `G`. -/
def toAction : GSpectrum.{0} G ⥤ Action SequentialSpectrum.{0} G where
  obj X :=
    { V := X.toSequentialSpectrum
      ρ :=
        { toFun := X.actMap
          map_one' := SequentialSpectrum.hom_ext fun n x => X.act_one n x
          map_mul' := fun g h => SequentialSpectrum.hom_ext fun n x => X.act_mul n g h x } }
  map f :=
    { hom := f.hom
      comm := fun g => SequentialSpectrum.hom_ext fun n x => f.hom_act n g x }

/-- The singular complex of a naive `G`-spectrum, with the action of `G`. -/
def singularAction : GSpectrum.{0} G ⥤ Action SSet.Spectrum.{0} G :=
  toAction G ⋙ singularSpectrum.mapAction G

variable [DiscreteTopology G]

/-- The realisation of a spectrum of simplicial sets with an action of a discrete group. -/
def realisationAction : Action SSet.Spectrum.{0} G ⥤ GSpectrum.{0} G where
  obj E :=
    { toSequentialSpectrum := spectrumRealisation.obj E.V
      act := fun n g => SequentialSpectrum.Hom.app (spectrumRealisation.map (E.ρ g)) n
      act_one := fun n x => congrArg (fun f => SequentialSpectrum.Hom.app f n x)
        ((congrArg spectrumRealisation.map E.ρ.map_one).trans (spectrumRealisation.map_id E.V))
      act_mul := fun n g h x => congrArg (fun f => SequentialSpectrum.Hom.app f n x)
        ((congrArg spectrumRealisation.map (E.ρ.map_mul g h)).trans
          (spectrumRealisation.map_comp (E.ρ h) (E.ρ g)))
      continuous_act := fun n => continuous_prod_of_discrete_left.2 fun g =>
        (SequentialSpectrum.Hom.app (spectrumRealisation.map (E.ρ g)) n).continuous
      act_base := fun n _ => SequentialSpectrum.Hom.app_base _ n
      act_structMap := fun n _ t x => SequentialSpectrum.Hom.app_structMap _ n t x }
  map f :=
    { hom := spectrumRealisation.map f.hom
      hom_act := fun n g x => congrArg (fun f => SequentialSpectrum.Hom.app f n x)
        ((spectrumRealisation.map_comp _ _).symm.trans ((congrArg spectrumRealisation.map
          (f.comm g)).trans (spectrumRealisation.map_comp _ _))) }
  map_id _ := hom_ext (spectrumRealisation.map_id _)
  map_comp _ _ := hom_ext (spectrumRealisation.map_comp _ _)

/-- **Realisation is left adjoint to the singular complex**, with the actions. -/
def realisationActionAdjunction : realisationAction G ⊣ singularAction G where
  unit :=
    { app := fun E =>
        { hom := realisationUnit.app E.V
          comm := fun g => realisationUnit.naturality (E.ρ g) }
      naturality := fun _ _ f => Action.hom_ext _ _ (realisationUnit.naturality f.hom) }
  counit :=
    { app := fun X =>
        { hom := realisationCounit.app X.toSequentialSpectrum
          hom_act := fun n g x => congrArg (fun f => SequentialSpectrum.Hom.app f n x)
            (realisationCounit.naturality (X.actMap g)) }
      naturality := fun _ _ f => hom_ext (realisationCounit.naturality f.hom) }
  left_triangle_components E := hom_ext (realisationAdjunction.left_triangle_components E.V)
  right_triangle_components X := Action.hom_ext _ _
    (realisationAdjunction.right_triangle_components X.toSequentialSpectrum)

/-- The counit consists of Borel weak equivalences. -/
theorem borelWeakEquivalences_counit (X : GSpectrum.{0} G) :
    borelWeakEquivalences G ((realisationActionAdjunction G).counit.app X) :=
  weakEquivalences_realisationCounit X.toSequentialSpectrum

end GSpectrum
