/-
Elementary properties of solutions.
-/
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.LagrangianPieces

/-!
# Elementary properties of solutions

A solution of one level is a solution of the level below, and a solution for a space is one for
every space homeomorphic to it.

## Main results

* `TopManifold.IsSolution.of_succ`, `Knot.IsSolvable.of_succ`: lowering the level.
* `TopManifold.IsSolution.comp_homeomorph`: change of the boundary space.
-/

open Supplements Metric
open scoped Manifold

noncomputable section

namespace TopManifold

/-- A solution of level `(m + 1)/2` is one of level `m/2`. -/
theorem IsSolution.of_succ {m : ℕ} {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} (h : IsSolution (m + 1) i) : IsSolution m i := by
  obtain ⟨⟨hW, _, ho, -⟩, _, -⟩ := h.isH1Bordism
  have := isTorsionFree_of_isSolution h
  exact ((hasDualClasses_of_isSolution h).of_piece hW hW ho (f := .id W)
    hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal rfl (by omega) (by omega)
    (by omega)).isSolution h.isH1Bordism

/-- A solution for a space is one for every space homeomorphic to it. -/
theorem IsSolution.comp_homeomorph {m : ℕ} {M M' W : Type} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace W] {i : C(M, W)} (h : IsSolution m i) (e : M' ≃ₜ M) :
    IsSolution m (i.comp (e : C(M', M))) :=
  ⟨h.isH1Bordism.comp_homeomorph e, h.2⟩

end TopManifold

namespace Knot

/-- A knot solvable at level `(m + 1)/2` is solvable at level `m/2`. -/
theorem IsSolvable.of_succ {m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSolvable (m + 1) K) : IsSolvable m K := by
  obtain ⟨T, M, tM, W, tW, i, hT, hM, hi⟩ := h
  exact ⟨T, M, tM, W, tW, i, hT, hM, hi.of_succ⟩

end Knot
