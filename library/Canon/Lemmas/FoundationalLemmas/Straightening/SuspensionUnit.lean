import Canon.Lemmas.FoundationalLemmas.Straightening.SuspensionSimplicial
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# The value of the suspension spectrum functor at the point is the unit spectrum

In `ho S` the suspension prespectrum of a point corepresents `π_0`, and it is neither the point
spectrum nor has trivial `π_0`.

## Main results

* `suspensionPointClassesEquiv`: `[Σ^∞ pt, E] ≃ π_0 E`.
* `isEmpty_iso_suspensionPoint_pointSpectrum`: `Σ^∞ pt` is not the point spectrum in `ho S`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace FoundationalLemmas.Straightening

open SequentialSpectrum

/-- Morphisms in `ho S` out of the suspension prespectrum of a point are classes in `π_0`. -/
def suspensionPointClassesEquiv (E : SequentialSpectrum.{u}) :
    HomotopyClasses (toSequentialSpectrum.obj (Prespectrum.suspensionSpectrum PUnit.{u + 1})) E ≃
      E.homotopyGroup 0 :=
  (toHomotopyCategory.mapIso suspensionSpectrumPointIso).homFromEquiv.trans
    (sphereHomotopyClassesEquiv E)

/-- Morphisms out of the value at `Δ[0]` of the functor on homotopy categories are classes in
`π_0`. -/
def spacesSuspensionPointClassesEquiv (E : SequentialSpectrum.{u}) :
    (spacesSuspensionFunctor.obj (spaceWeakEquivalences.{u}.Q.obj Δ[0]) ⟶
        toHomotopyCategory.obj E) ≃ E.homotopyGroup 0 :=
  spacesSuspensionPointIso.homFromEquiv.trans (sphereHomotopyClassesEquiv E)

/-- The suspension prespectrum of a point is not the point spectrum in `ho S`. -/
theorem isEmpty_iso_suspensionPoint_pointSpectrum :
    IsEmpty (toHomotopyCategory.obj
        (toSequentialSpectrum.obj (Prespectrum.suspensionSpectrum PUnit.{u + 1})) ≅
      toHomotopyCategory.obj pointSpectrum.{u}) :=
  ⟨fun e => isEmpty_iso_sphereSpectrum_pointSpectrum.false
    ((toHomotopyCategory.mapIso suspensionSpectrumPointIso).symm ≪≫ e)⟩

end FoundationalLemmas.Straightening
