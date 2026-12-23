/-
The level set of a function on a surface as a closed oriented one-manifold with a flow bicollar.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# The bicollar of a level set swept out by two flows

Let `f` be a real function on an oriented surface `F` and `c` a level with compact level set.
Suppose `F` carries two smooth flows: `ΘY`, which raises `f` at unit speed near the level, and
`ΘT`, which preserves `f`, such that for every point `x` of the level set the flow box
`(s, t) ↦ ΘY s (ΘT t x)` is an orientation-preserving local diffeomorphism at the origin.  Then
the level set is a closed oriented one-manifold `L`, charted by the orbits of `ΘT`, and
`β (s, y) = ΘY s y` is a bicollar of it: `Manifold.exists_bicollar_of_level_flows`.

## Main results

* `Manifold.preservesAt_halfLineCoord`: the inclusion of the half line into the line preserves
  orientation.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

/-! ### The half line in the line -/

/-- The coordinate of the half line, its inclusion into the real line, preserves orientation;
boundary points are included. -/
theorem preservesAt_halfLineCoord (q : EuclideanHalfSpace 1) :
    BordismB.halfLine.PreservesAt lineOrientation halfLineCoord q := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  refine Orientation.preservesAt_of_basis_det_pos hn hn'
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) rfl rfl ?_
  rw [(hasMFDerivAt_halfLineCoord q).mfderiv]
  exact hdet.symm ▸ one_pos

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I 1 F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H' L] [IsManifold J 1 L]
  {o : Manifold.Orientation I F} {oL : Manifold.Orientation J L} {β : ℝ × L → F}

/-- A map of the tube `ℝ × L` which preserves orientation at `(s, y)`, `s ≥ 0`, restricts to a
map of the half collar `[0, ∞) × L` which preserves orientation at the corresponding point. -/
theorem Orientation.PreservesAt.halfCollar {p : EuclideanHalfSpace 1 × L}
    (h : (lineOrientation.prod oL).PreservesAt o β (halfLineCoord p.1, p.2))
    (hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I β (halfLineCoord p.1, p.2)) :
    (BordismB.halfLine.prod oL).PreservesAt o
      (fun q : EuclideanHalfSpace 1 × L => β (q.1.1 0, q.2)) p :=
  Orientation.PreservesAt.comp (g := β) (f := Prod.map halfLineCoord id) h
    (Orientation.PreservesAt.prodMap (preservesAt_halfLineCoord p.1)
      (Orientation.preservesAt_id oL p.2) (hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt
      mdifferentiableAt_id) hd
    ((hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt.prodMap mdifferentiableAt_id)

end Collar

end FurtherProofs.RationalSurgery.Manifold
