/-
The sign of a monopole is an orientation transport.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.SegmentOperator
import Canon.FurtherNotions.Agreement.MonopoleSign

/-!
# The sign of a monopole as an orientation transport

## Main result

* `FurtherNotions.isMonopoleSign_iff`: on a closed three-manifold with a frame and for a smooth field
  without zeros the sign of a configuration is the orientation transport along its path of
  operators.
-/

open Set MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff

namespace FurtherNotions

open SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **The two signs agree**: on a closed three-manifold with a frame and for a smooth field without
zeros the sign of a configuration as an orientation transport is that given by the spectral flow. -/
theorem isMonopoleSign_iff (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) {ε : ℤ} : IsMonopoleSign he u c ε ↔ ε = monopoleSign he u c := by
  rw [← isOrientationTransport_segmentOperator_iff hE he hu c]
  refine ⟨?_, fun h => ⟨_, tripleGerm_segmentOperator hE he hu c, h⟩⟩
  rintro ⟨T, hT, h⟩
  rwa [← show T = segmentOperator hE he hu c from funext fun t => ContinuousLinearMap.ext fun J =>
    injective_tripleGerm _ ((hT t J).trans (tripleGerm_segmentOperator hE he hu c t J).symm)]

end FurtherNotions
