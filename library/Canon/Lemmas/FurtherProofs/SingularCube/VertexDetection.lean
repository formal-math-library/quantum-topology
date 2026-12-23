/-
The perturbations of a vertex of a cube of resolutions detect obstructions in a collar.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.CollarTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Detection
import Canon.Lemmas.FurtherProofs.SingularCube.VertexTerms

/-!
# Detection in a collar of a vertex

The perturbations in the space at a vertex of a cube of resolutions detect the obstructions to
transversality in a collar of an end over the slice.

## Main result

* `FurtherProofs.SingularCube.VertexSlice.HasTerms.detectsInCollar`
-/

open Set SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube.VertexSlice.HasTerms

open Orbifold

/-- **The perturbations of a vertex** detect obstructions in a collar. -/
theorem detectsInCollar {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
    {K : FloerSlice} {s : P.Crossing → Fin 2} {S : VertexSlice X K s} {V : TermSpace K.datum}
    {F : ℕ → Form → ℝ} {C : ℕ → ℝ} (h : S.HasTerms V F C) :
    SliceTerm.DetectsInCollar (range V.term) := by
  have := S.compactSpace
  have := K.connectedSpace
  obtain ⟨U, o, e, A₀, P, he, hd, hP⟩ := h.exists_areDense
  refine S.isTurn.detectsInCollar (hd.detectsInCollar he) ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨_, mem_range_self k, fun A _ => hP k A⟩

end FurtherProofs.SingularCube.VertexSlice.HasTerms
