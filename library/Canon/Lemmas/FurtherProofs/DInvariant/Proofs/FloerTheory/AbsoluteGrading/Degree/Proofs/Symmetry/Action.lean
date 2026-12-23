import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Circles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.FrameIndependence

/-!
# The action on the standard tether

Classes and numbers of the symmetries satisfy the laws of a tether action.  Where their readings
are planar, and those that fix every side move the tether by a framing, the change of the centred
value is that of the term at every frame.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.readingHom`: the
  reading, multiplicative.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.isTetherAction`: **the
  action**. -/

open Set Function HeegaardFloer FloerAnalysis FiniteTypeFoundations.MoritaCore Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n}

variable (M) in
/-- The reading of the symmetries. -/
def readingHom : Symmetry M →* wordStabilizer n where
  toFun s := M.reading s.map
  map_one' := reading_refl
  map_mul' s t := M.reading_trans s.map s.mem t.map t.mem

/-- The value of the reading. -/
@[simp]
theorem readingHom_apply (s : Symmetry M) : readingHom M s = M.reading s.map := rfl

/-- **The symmetries act on the tether**, if their readings are planar and those that fix every
side move it by a framing. -/
theorem isTetherAction (hplanar : ∀ s : Symmetry M, M.reading s.map ∈ planarStabilizer n)
    (hpure : ∀ (x : planarStabilizer n) (s : Symmetry M), M.reading s.map = x →
      planarPerm n x = 1 → ∃ U, IsFraming x U ∧ s.tetherVector = tetherClass U ∧
        s.symmetryNumber = (tetherNumber U : ℤ)) :
    IsTetherAction (readingHom M) tetherVector symmetryNumber where
  mem_planar := hplanar
  class_mul := tetherVector_mul
  number_mul := symmetryNumber_mul
  winding_mem s := s.winding_mem
  pure_eq := hpure

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
