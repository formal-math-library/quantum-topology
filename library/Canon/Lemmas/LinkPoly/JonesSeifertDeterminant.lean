/-
The Jones polynomial of a link at `t = -1` and the determinant of a symmetrised Seifert matrix.
-/
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesNegOneClosure

/-!
# The Jones polynomial at `t = -1` and a Seifert matrix

By Alexander's theorem a link of `ℝ³` has a closure diagram of a braid word among its diagrams.
The absolute value at `t = -1` of the Jones polynomial is then that of the Alexander determinant
of the braid at `-1`, which is `|det (A + Aᵀ)|` for every Seifert matrix `A` of the link.

* `LinkPoly.norm_jonesAt_eq_natAbs_det_add_transpose`: this identity.
-/

open scoped Manifold ContDiff Topology

namespace LinkPoly

open Diagram Matrix

/-- **The Jones polynomial at `t = -1` and a Seifert matrix.**  Let `(P, o)` be an oriented
diagram of a link `L` of `ℝ³` with at least one component and `A` a Seifert matrix of `L`.  At a
square root `y` of `-1`, standing for `t ^ (1 / 2)`, the Jones state sum of `(P, o)` has absolute
value `|det (A + Aᵀ)|`. -/
theorem norm_jonesAt_eq_natAbs_det_add_transpose {n : ℕ} (hn : 0 < n)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOf o L) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : Knot.IsSeifertMatrix L A) (y : ℂˣ) (hy : (y : ℂ) ^ 2 = -1) :
    ‖jonesAt y P o‖ = ((A + Aᵀ).det.natAbs : ℝ) := by
  have hPS : P.IsDiagramOfSphere o L.toSphere := ⟨L, Knot.Link.IsotopicB.refl _, hP⟩
  obtain ⟨N, w, L₀, hw, ⟨f, hf⟩, hK, hPL, hQ⟩ :=
    Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram hn hPS
  rw [jonesAt_eq_of_isDiagramOf y hPL hQ, norm_jonesAt_closureDiagram_of_sq_eq_neg_one w y hy]
  obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hA
  have hiso : L.IsotopicB L₀ := Knot.Link.isotopic_toSphere_iff.1 hK
  have hA₀ : Knot.IsSeifertMatrix L₀ A :=
    Knot.exists_seifertSurface_of_isotopic hiso hF hint hedge hν h1 ho hon
  rw [hf.natAbs_det_add_transpose_eq_natAbs_alex hw hA₀]

end LinkPoly
