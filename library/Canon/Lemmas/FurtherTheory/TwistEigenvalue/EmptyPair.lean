/-
The value of the 3-sphere.
-/
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.PointStateSpace.BandPair

/-!
# The value of the 3-sphere

The 3-sphere without a link has the value `η`.
-/

open scoped Manifold ContDiff
open BordismB Set Metric WRT

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- The 3-sphere without a link has the value `η`. -/
theorem isPairValue_empty (p : ℕ) (A : ℂˣ) :
    IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      ∅ (eta p A) := by
  let D : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 0⟩
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨-, K, P, comp, par, e, hK, hP, hm, hc, -⟩ :=
    Diagram.PD.isFramedDiagramOfSphere_unlink 0 0 o
  let T : Knot.Tube (Knot.unlink 0).toSphere := ⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have h := TorusCores.isPairValue_band (m := 0) p A T D o e fun fr =>
    ⟨e.bijective, K, P, comp, par, hK, hP, hm, hc, fun s => rfl⟩
  have : IsEmpty D.Component := e.isEmpty
  convert h using 1
  · refine Skein.FramedLink.ext (eq_empty_of_forall_notMem fun x hx => ?_).symm
    obtain ⟨i, -⟩ := hx
    exact i.elim0
  · rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D rfl]
    simp

end FurtherTheory.TwistEigenvalue
