/-
The settings of one structure on the surface of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.WindingBound
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSystem

/-!
# Settings of one structure

On the surface of a diagram let families of circles be related to its lower and upper circles.  For
each `Spin^c` structure the families with guarded periodic domains are a class of settings of its
generators, and it has references.

## Main results

* `FurtherProofs.FloerNaturality.exists_isChernFunction_inclusion`: the pairing of the structure.
* `FurtherProofs.FloerNaturality.isSidedClass_spinTuples`: the class of settings.
* `FurtherProofs.FloerNaturality.hasReferences_spinTuples`: the references.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.SpinAdmissible

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {B : AnalyticDiagram X.orientation}
  {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ}

/-- The pairing with a structure is a function of maps from the surface to the circle. -/
theorem exists_isChernFunction_inclusion (B : AnalyticDiagram X.orientation) (s : X.SpinClass) :
    ∃ χ, IsChernFunction B.inclusion X.orientation s χ :=
  have hC := B.isDiagram.complexStructure
  exists_isChernFunction (liftsFromSurface_of_isHeegaardSplitting hC.isHeegaardSplitting
    hC.isEmbedding hC.range_eq) X.orientation s

variable (hd : 0 < B.genus + 1 - 1) (hχ : IsChernFunction B.inclusion X.orientation s χ)
include hχ

/-- **The guarded families are a class of settings** of the generators of one structure. -/
theorem isSidedClass_spinTuples :
    IsSidedClass (E := AnalyticBridge.pointed B hd) (0 : Fin 1) (spinTuples s B) fun {_} =>
      IsGuardedSetting χ (0 : Fin 1) B.lower B.upper :=
  isSidedClass_isGuardedSetting rfl hχ.eq_zero (isSystem_diagram hd).1 (isSystem_diagram hd).2
    (isPairedSystem_spinTuples hχ)

/-- **The settings have references.** -/
theorem hasReferences_spinTuples :
    HasReferences (E := AnalyticBridge.pointed B hd) (0 : Fin 1) (fun {_} =>
      IsGuardedSetting χ (0 : Fin 1) B.lower B.upper) B.lower B.upper :=
  hasReferences_isGuardedSetting rfl hχ.eq_zero (isSystem_diagram hd).1 (isSystem_diagram hd).2

end FurtherProofs.FloerNaturality
