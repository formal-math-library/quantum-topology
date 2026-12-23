/-
Closedness of isotopic diagrams.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.Kirby.DottedConnected

/-!
# Closedness of isotopic diagrams

## Main results

* `HandleCalculus.KirbyDiagram.Presents.connectedSpace`
* `HandleCalculus.KirbyDiagram.isClosed_iff_of_isIsotopic`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace HandleCalculus.KirbyDiagram

variable {D D' : KirbyDiagram} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- Closedness depends on the diagram up to isotopy only. -/
theorem isClosed_iff_of_isIsotopic (h : D.IsIsotopic D') : D.IsClosed ↔ D'.IsClosed :=
  ⟨fun ⟨X, hX, hk⟩ => ⟨X, hX.of_isIsotopic h.symm, hk⟩,
    fun ⟨X, hX, hk⟩ => ⟨X, hX.of_isIsotopic h, hk⟩⟩

/-- A presented manifold is connected. -/
theorem Presents.connectedSpace (h : D.Presents W o) : ConnectedSpace W :=
  let ⟨_, _, hD⟩ := h
  hD.connectedSpace

end HandleCalculus.KirbyDiagram

end
