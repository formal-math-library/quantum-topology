/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsPlaces

/-!
# The port of a boundary edge

Near the port of a boundary edge the half-plane chart of the face is a chart of the surface with
boundary.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceCharts.exists_boundaryChart`: this chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein

/-- **The inverse function theorem at a boundary point** for a map which is smooth on an open
set. -/
theorem isLocalDiffeomorphAt_of_contMDiffOn {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ f U) {x : M} (hx : x ∈ U)
    (hbij : Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hb : ∀ y ∈ U, y ∈ (𝓡∂ n).boundary M → f y ∈ (𝓡∂ n).boundary N) :
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ f x := by
  set V : TopologicalSpace.Opens M := ⟨U, hU⟩ with hV
  have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ n) (n := (∞ : WithTop ℕ∞)) V
  have hg : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (f ∘ ((↑) : V → M)) :=
    hf.comp_contMDiff contMDiff_subtype_val fun y => y.2
  have h1 : IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ (f ∘ ((↑) : V → M)) ⟨x, hx⟩ := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hg ?_
      (Eventually.of_forall fun y hy => hb y y.2 ?_)
    · rw [mfderiv_comp _ (((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := 1) (by simp))]
      exact hbij.comp ((hv ⟨x, hx⟩).bijective_mfderiv (by simp))
    · change (𝓡∂ n).IsBoundaryPoint (y : M)
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ n) (𝓡∂ n)
          V.isOpenEmbedding',
        ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
      exact hy
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (hv ⟨x, hx⟩) h1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {f : F}
  {k : Fin 3}

namespace IsFaceCharts

variable (hk : IsFaceCharts o lam κ)
include hk

/-- The chart is smooth on the half-plane over the window of a boundary port. -/
theorem contMDiffOn_window (hb : lam.IsBoundaryEdge (lam.side f k)) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1)
      {y | y.1 1 - portPlace k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)} := fun y hy => by
  rcases eq_or_lt_of_le y.2 with h0 | h0
  · exact (hk.boundary_port f k hb y h0.symm hy).1.contMDiffWithinAt
  · exact ((hk.contMDiffAt f y.1 h0).comp y ((𝓡∂ 2).contMDiff y)).contMDiffWithinAt

/-- **The chart at the port of a boundary edge.** -/
theorem exists_boundaryChart (hb : lam.IsBoundaryEdge (lam.side f k)) {x : EuclideanHalfSpace 2}
    (h0 : x.1 0 = 0) (h1 : x.1 1 - portPlace k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2),
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target ∧
        x ∈ ch.target ∧ ∀ q ∈ ch.target, ch.symm q = κ f q.1 := by
  have hU : IsOpen {y : EuclideanHalfSpace 2 | y.1 1 - portPlace k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)} :=
    isOpen_Ioo.preimage (by fun_prop)
  obtain ⟨Φ, hx, hΦ⟩ := isLocalDiffeomorphAt_of_contMDiffOn hU (hk.contMDiffOn_window hb) h1 (by
    obtain ⟨A, hA, -⟩ := (hk.boundary_port f k hb x h0 h1).2
    exact (funext hA : ⇑A = _) ▸ A.bijective) fun y hy hyb => by
      refine Surface.IdealTriangulation.edgeSet_subset_boundary hb
        (hk.apply_mem_edgeSet_of_eq_zero f ?_ (abs_lt.2 hy))
      exact (SurfaceDiagram.isBoundaryPoint_halfSpace_iff y).1 hyb
  exact ⟨Φ.toOpenPartialHomeomorph.symm, Φ.contMDiffOn_invFun, Φ.contMDiffOn_toFun, hx,
    fun q hq => (hΦ hq).symm⟩

/-- A closed set that does not meet the boundary line in the window of a boundary port keeps away
from it. -/
theorem exists_pos_forall_notMem (hb : lam.IsBoundaryEdge (lam.side f k)) {Q : Set S}
    (hQ : IsClosed Q) (h : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 = 0 → |q 1 - portPlace k| ≤ 3 / 8 →
      κ f q ∉ Q) :
    ∃ δ > 0, ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ q 0 → q 0 < δ → |q 1 - portPlace k| ≤ 3 / 8 →
      κ f q ∉ Q := by
  set R : Set (EuclideanSpace ℝ (Fin 2)) := {q | q 0 ∈ Icc (0 : ℝ) 1 ∧ |q 1 - portPlace k| ≤ 3 / 8}
    with hR
  have hRc : IsCompact R := by
    have h1 : R = (fun z : ℝ × ℝ => !₂[z.1, portPlace k + z.2]) ''
        (Icc 0 1 ×ˢ Icc (-(3 / 8)) (3 / 8)) := by
      ext q
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨(q 0, q 1 - portPlace k), ⟨h0, abs_le.1 h1⟩, ?_⟩
        ext i
        fin_cases i
        · rfl
        · show portPlace k + (q 1 - portPlace k) = q 1
          ring
      · rintro ⟨z, ⟨h0, h1⟩, rfl⟩
        refine ⟨h0, ?_⟩
        show |portPlace k + z.2 - portPlace k| ≤ 3 / 8
        rw [add_sub_cancel_left]
        exact abs_le.2 h1
    rw [h1]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hκ : ContinuousOn (κ f) R := by
    have hr : ∀ q ∈ R, ((𝓡∂ 2).symm q).1 = q := fun q hq => (𝓡∂ 2).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hq.1.1)
    refine ((hk.contMDiffOn_window hb).continuousOn.comp (𝓡∂ 2).continuous_symm.continuousOn
      fun q hq => ?_).congr fun q hq => (congrArg (κ f) (hr q hq)).symm
    obtain ⟨h1, h2⟩ := abs_le.1 hq.2
    rw [mem_ofPred_eq, hr q hq]
    constructor <;> linarith
  obtain ⟨δ, hδ, hle⟩ := (hRc.of_isClosed_subset
    (hκ.preimage_isClosed_of_isClosed hRc.isClosed hQ) inter_subset_left).exists_forall_le'
      (f := fun q => q 0) (by fun_prop) fun q hq =>
        lt_of_le_of_ne hq.1.1.1 fun h0 => h q h0.symm hq.1.2 hq.2
  refine ⟨min δ 1, lt_min hδ one_pos, fun q h0 h1 h2 hq => ?_⟩
  exact (hle q ⟨⟨⟨h0, (h1.trans_le (min_le_right _ _)).le⟩, h2⟩, hq⟩).not_gt
    (h1.trans_le (min_le_left _ _))

end IsFaceCharts

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinates near the port of a boundary edge keep the upward vectors. -/
theorem tangentMap_halfThickChart {κ : EuclideanSpace ℝ (Fin 2) → S} {ε : Fin 3 → ℝ}
    {p : EuclideanHalfSpace 2 × ℝ}
    (h : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart κ ε) p) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart κ ε)
      ⟨p, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ = upAt (halfThickChart κ ε p) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p.1, s)) p.2
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (halfThickChart κ ε ∘ fun s : ℝ => (p.1, s)) p.2
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const (κ p.1.1) p.2).prodMk
      ((hasFDerivAt_id p.2).add_const (heightTilt ε (p.1.1 1))).hasMFDerivAt
  have h3 := (h.hasMFDerivAt.comp p.2 h1).mfderiv.symm.trans h2.mfderiv
  exact congrArg (Bundle.TotalSpace.mk (halfThickChart κ ε p)) (congr($h3 (1 : ℝ)))

end FurtherTheorems.SLnInjective
