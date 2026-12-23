import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# The bicollar of a level set swept out by two flows

Let `f` be a real function on an oriented surface `F` and `c` a level with compact level set.
Suppose `F` carries two smooth flows: `ΘY`, which raises `f` at unit speed near the level, and `ΘT`,
which preserves `f`, such that for every point `x` of the level set the flow box `(s, t) ↦ ΘY s (ΘT
t x)` is an orientation-preserving local diffeomorphism at the origin. Then the level set is a
closed oriented one-manifold `L`, charted by the orbits of `ΘT`, and `β (s, y) = ΘY s y` is a
bicollar of it: `FurtherProofs.DInvariant.Manifold.exists_bicollar_of_level_flows`.

## Main results

* `FurtherProofs.DInvariant.Manifold.preservesAt_halfLineCoord`: the inclusion of the half line
  into the line preserves orientation. -/

open Set Filter Topology Function Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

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

/-- A map of the tube `ℝ × L` which preserves orientation at `(-s, y)`, `s ≥ 0`, gives by
reflection a map of the half collar `[0, ∞) × L` which reverses orientation at the corresponding
point. -/
theorem Orientation.PreservesAt.halfCollar_neg {p : EuclideanHalfSpace 1 × L}
    (h : (lineOrientation.prod oL).PreservesAt o β (-halfLineCoord p.1, p.2))
    (hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I β (-halfLineCoord p.1, p.2)) :
    (BordismB.halfLine.prod oL).PreservesAt (-o)
      (fun q : EuclideanHalfSpace 1 × L => β (-(q.1.1 0), q.2)) p := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) (halfLineCoord p.1) := (hasDerivAt_id _).neg
  have h1 : BordismB.halfLine.PreservesAt (-lineOrientation)
      ((fun t : ℝ => -t) ∘ halfLineCoord) p.1 :=
    Orientation.PreservesAt.comp
      (Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hneg (by norm_num) _)
      (preservesAt_halfLineCoord p.1) hneg.differentiableAt.mdifferentiableAt
      (hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt
  have h1d : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ halfLineCoord) p.1 :=
    hneg.differentiableAt.mdifferentiableAt.comp _
      (hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt
  have h2 : (BordismB.halfLine.prod oL).PreservesAt (-(lineOrientation.prod oL))
      (Prod.map ((fun t : ℝ => -t) ∘ halfLineCoord) id) p := by
    rw [← Orientation.neg_prod]
    exact Orientation.PreservesAt.prodMap h1 (Orientation.preservesAt_id oL p.2) h1d
      mdifferentiableAt_id
  exact Orientation.PreservesAt.comp (g := β)
    (f := Prod.map ((fun t : ℝ => -t) ∘ halfLineCoord) id) h.neg h2 hd
    (h1d.prodMap mdifferentiableAt_id)

end Collar

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [ChartedSpace H F]

/-! ### Flows -/

/-- A translation of the real line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sub_const (a : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t - a :=
  (Diffeomorph.mk ⟨fun t => t - a, fun t => t + a, fun t => sub_add_cancel t a,
    fun t => add_sub_cancel_right t a⟩ (contDiff_id.sub contDiff_const).contMDiff
    (contDiff_id.add contDiff_const).contMDiff).isLocalDiffeomorph

end FurtherProofs.DInvariant.Manifold
