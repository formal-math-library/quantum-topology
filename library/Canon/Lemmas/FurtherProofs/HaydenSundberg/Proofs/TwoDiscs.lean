/-
The discs of the two bands of `J` are topologically isotopic.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FrameModel
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.IsotopicDiscs

/-!
# The discs of the two bands of `J`

## Main results

* `FurtherProofs.HaydenSundberg.topologicallyIsotopicRelBoundary_of_isBandDisc`
-/

open Knot Knot.HaydenSundberg

namespace FurtherProofs.HaydenSundberg

/-- **The discs of the two bands** are topologically isotopic rel boundary. -/
theorem topologicallyIsotopicRelBoundary_of_isBandDisc {F : Frame knotCode}
    {D D' : Set (EuclideanSpace ℝ (Fin 4))} (hD : IsBandDisc 0 F D) (hD' : IsBandDisc 1 F D') :
    TopologicallyIsotopicRelBoundary D D' := by
  obtain ⟨F₀, hF₀, h, hK, h0, h1⟩ := Plumbing.exists_frame_model
  exact topologicallyIsotopicRelBoundary_of_model hF₀ h hK h0 h1 hD hD'

end FurtherProofs.HaydenSundberg
