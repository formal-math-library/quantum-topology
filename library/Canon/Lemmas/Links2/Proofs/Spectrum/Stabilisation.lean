/-
The two stabilisations of a spectrum.
-/
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge

/-!
# The stabilisation of a spectrum

`CobordismProgram.stabilisation` has as its levels the infinite loop spaces of the shifts of a
spectrum. `CobordismProgram.simplicialStabilisation` is the Ω-spectrum of a spectrum: its levels are
the colimits of the iterated simplicial loop objects of the singular complexes. The two functors are
isomorphic, by an isomorphism that carries the structure maps, the maps of spectra and the units of
the one to those of the other.

## Main definitions

* `Published2.Links.Spectrum.stabilisationIso`: the isomorphism of the two functors.

## Main results

* `Published2.Links.Spectrum.structureMap_stabilisationIso`: the structure maps agree.
* `Published2.Links.Spectrum.map_eq`: the maps agree.
* `Published2.Links.Spectrum.unit_stabilisationIso`: the units agree.
-/

open CategoryTheory MonoidalCategory Simplicial CobordismProgram

namespace Published2.Links.Spectrum

/-- A map of spectra of simplicial sets that is an isomorphism at every level, as an isomorphism. -/
private noncomputable def isoOfApp {E F : SSet.Spectrum.{0}} (f : E ⟶ F)
    (h : ∀ n, IsIso (f.app n)) : E ≅ F where
  hom := f
  inv :=
    { app := fun n => inv (f.app n)
      base := fun n => (IsIso.comp_inv_eq _).2 (f.base n).symm
      σ := fun n => by
        refine (IsIso.comp_inv_eq _).2 ?_
        rw [Category.assoc, f.σ n, ← comp_whiskerRight_assoc, IsIso.inv_hom_id,
          id_whiskerRight, Category.id_comp] }
  hom_inv_id := SSet.Spectrum.Hom.ext (funext fun n => IsIso.hom_inv_id (f.app n))
  inv_hom_id := SSet.Spectrum.Hom.ext (funext fun n => IsIso.inv_hom_id (f.app n))

/-- The stabilisation by infinite loop spaces is isomorphic to the official Ω-spectrum of a
spectrum, naturally in the spectrum. -/
noncomputable def stabilisationIso : stabilisation ≅ simplicialStabilisation.{0} :=
  NatIso.ofComponents
    (fun E => isoOfApp (stabilisationBridge.app E) (isIso_stabilisationBridge_app E))
    fun f => stabilisationBridge.naturality f

/-- The isomorphism carries the structure maps of the one stabilisation to those of the other. -/
theorem structureMap_stabilisationIso (E : SequentialSpectrum.{0}) (n : ℕ) :
    stabilisation.structureMap E n ≫ (stabilisationIso.hom.app E).app (n + 1) =
      ((stabilisationIso.hom.app E).app n ▷ Δ[1]) ≫ (simplicialStabilisation.obj E).σ n :=
  (stabilisationIso.hom.app E).σ n

/-- The map of stabilisations of a map of spectra is the official one, by the isomorphism. -/
theorem map_eq {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    stabilisation.map f = stabilisationIso.hom.app E ≫ simplicialStabilisation.map f ≫
      stabilisationIso.inv.app E' :=
  (NatIso.naturality_2 stabilisationIso f).symm

/-- The isomorphism carries the map of a spectrum to its stabilisation to the official one. -/
theorem unit_stabilisationIso (E : SequentialSpectrum.{0}) :
    stabilisation.unit E ≫ stabilisationIso.hom.app E = simplicialStabilisationUnit.app E :=
  stabilisationUnit_bridge E

/-- The isomorphism carries the natural map to the stabilisation to the official one. -/
theorem stabilisationUnit_stabilisationIso :
    stabilisationUnit ≫ stabilisationIso.hom = simplicialStabilisationUnit :=
  NatTrans.ext (funext unit_stabilisationIso)

end Published2.Links.Spectrum
