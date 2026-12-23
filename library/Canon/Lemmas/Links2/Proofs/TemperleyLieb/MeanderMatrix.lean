import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixLeading
import Canon.Published2.TemperleyLieb.MeanderMatrix

/-!
# The Gram matrix of the matchings of a row

The proofs collect the powers of a loop value that two crossingless matchings of a row of points
give when they are closed up with each other. This is the official meander matrix.
-/

namespace Published2.Links.TemperleyLieb

open Canon

/-- A diagram without end points has a trace closure without circles. -/
theorem traceCircles_eq_zero (a : TemperleyLiebB.Diagram 0 0) :
    PlanarDiagram.traceCircles a = 0 := by
  obtain rfl : a = TemperleyLiebB.Diagram.id 0 :=
    Subtype.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)
  decide

/-- For every loop value in a field and every number of points, the Gram matrix of the planar
matchings of a row is the official meander matrix, each matching standing for the diagram with the
same arcs. -/
theorem reindex_gramMatrix {K : Type*} [Field K] (δ : K) (n : ℕ) :
    Matrix.reindex (matchingEquiv 0 n) (matchingEquiv 0 n) (TL.gramMatrix δ n) =
      Published2.TemperleyLieb.meanderMatrix δ n := by
  ext a b
  obtain ⟨D, rfl⟩ := (matchingEquiv 0 n).surjective a
  obtain ⟨E, rfl⟩ := (matchingEquiv 0 n).surjective b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change δ ^ _ = δ ^ _
  rw [PlanarDiagram.meanderCircles, traceCircles_eq_zero, add_zero,
    ← PlanarMatching.loopCount_reflect_eq_loops]
  exact congrArg (δ ^ ·) (loopCount_eq D E.reflect)

end Published2.Links.TemperleyLieb
