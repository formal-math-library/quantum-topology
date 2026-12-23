/-
The smooth structure of a complete hyperbolic 3-manifold.
-/
import Canon.Lemmas.Hyperbolic.BoundarylessModel
import Canon.Lemmas.Hyperbolic.IsometrySmoothCoords

/-!
# Complete hyperbolic 3-manifolds are smooth

The charts with values in the half-space that a complete hyperbolic structure gives differ by
isometries of hyperbolic space, which are smooth.

## Main results

* `Hyperbolic.CompleteStructure.isManifold_boundaryless`: these charts form a smooth atlas.
* `Hyperbolic.CompleteStructure.exists_smoothStructure`: a space with a complete hyperbolic
  structure has a smooth atlas with values in the half-space.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Hyperbolic.CompleteStructure

open UpperHalfSpace

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The coordinates `(t, re z, im z)` of a point given by `(z, t)`. -/
def toVector (w : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w.2, w.1.re, w.1.im]

/-- The coordinates `(z, t)` of a vector `(t, re z, im z)`. -/
def ofVector (v : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (Complex.equivRealProdCLM.symm (v 1, v 2), v 0)

/-- The change of coordinates is smooth. -/
theorem contDiff_toVector : ContDiff ℝ ∞ toVector := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_snd
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst

/-- The inverse change of coordinates is smooth. -/
theorem contDiff_ofVector : ContDiff ℝ ∞ ofVector := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((h 1).prodMk (h 2))).prodMk (h 0)

/-- The charts of a complete hyperbolic structure change smoothly. -/
theorem contDiffOn_chart_change (x y : X) :
    ContDiffOn ℝ ∞ ((𝓡∂ 3) ∘ ((S.halfSpaceChart x).symm.trans (S.halfSpaceChart y)) ∘ (𝓡∂ 3).symm)
      ((𝓡∂ 3).symm ⁻¹' ((S.halfSpaceChart x).symm.trans (S.halfSpaceChart y)).source ∩
        range (𝓡∂ 3)) := by
  rintro v ⟨hv, hvr⟩
  obtain ⟨u, rfl⟩ := hvr
  rw [mem_preimage, (𝓡∂ 3).left_inv] at hv
  set E := UpperHalfSpace.isOpenEmbedding_toClosedHalfSpace.toOpenPartialHomeomorph _ with hE
  set a := S.localSection x with ha
  set b := S.localSection y with hb
  have hEcoe : ∀ q, E q = toClosedHalfSpace q := fun q => rfl
  -- the point over `u`, and its translate in the second chart
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hv
  obtain ⟨hu, hu'⟩ := hv
  rw [halfSpaceChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target] at hu
  obtain ⟨p, hpu⟩ : ∃ p, toClosedHalfSpace p = u := by
    have := hu.1
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
    exact this
  subst hpu
  have hEp : E.symm (toClosedHalfSpace p) = p := E.left_inv (mem_univ p)
  have hpa : p ∈ a.source := by
    have := hu.2
    rwa [mem_preimage, hEp] at this
  have hchart : (S.halfSpaceChart x).symm (toClosedHalfSpace p) = S.proj p := by
    show a (E.symm (toClosedHalfSpace p)) = _
    rw [hEp, ha, S.coe_localSection]
  rw [mem_preimage, hchart] at hu'
  have hpy : S.proj p ∈ b.target := by
    rw [halfSpaceChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source] at hu'
    exact hu'.1
  obtain ⟨g, hg, hgp⟩ : ∃ g ∈ S.Γ, g p = b.symm (S.proj p) := by
    refine S.proj_eq_iff_exists_mem.1 ?_
    conv_lhs => rw [← b.right_inv hpy]
    rw [hb, S.coe_localSection]
  obtain ⟨G, hG, hGq⟩ := exists_contDiffAt_isometry g
  -- near `p` the change of charts is the isometry in coordinates
  have hev : ∀ᶠ q in 𝓝 p, q ∈ a.source ∧ g q ∈ b.source := by
    have h1 : g p ∈ b.source := hgp ▸ b.map_target hpy
    exact Filter.Eventually.and (a.open_source.mem_nhds hpa)
      (g.continuous.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds h1))
  refine ContDiffWithinAt.congr_of_eventuallyEq
    (f := toVector ∘ G ∘ ofVector) ?_ ?_ ?_
  · refine ContDiffAt.contDiffWithinAt ?_
    refine contDiff_toVector.contDiffAt.comp _ ((hG _ ?_).comp _ contDiff_ofVector.contDiffAt)
    show 0 < (toClosedHalfSpace p).1 0
    rw [toClosedHalfSpace_val_zero]
    exact p.2
  all_goals
    have key : ∀ q, q ∈ a.source ∧ g q ∈ b.source →
        ((𝓡∂ 3) ∘ ((S.halfSpaceChart x).symm.trans (S.halfSpaceChart y)) ∘ (𝓡∂ 3).symm)
            ((𝓡∂ 3) (toClosedHalfSpace q)) =
          (toVector ∘ G ∘ ofVector) ((𝓡∂ 3) (toClosedHalfSpace q)) := by
      intro q hq
      have h1 : b.symm (S.proj q) = g q := by
        conv_lhs => rw [← S.proj_apply_of_mem hg q, ← S.coe_localSection y]
        exact b.left_inv hq.2
      simp only [Function.comp_apply, (𝓡∂ 3).left_inv]
      show (𝓡∂ 3) (E (b.symm (a (E.symm (toClosedHalfSpace q))))) = _
      rw [show E.symm (toClosedHalfSpace q) = q from E.left_inv (mem_univ q), ha,
        S.coe_localSection, h1, hEcoe]
      have hof : ofVector ((𝓡∂ 3) (toClosedHalfSpace q)) = (q.z, q.t) := by
        simp [ofVector, toClosedHalfSpace, modelWithCornersEuclideanHalfSpace,
          Complex.equivRealProdCLM_symm_apply]
      rw [hof, ← hGq q]
      rfl
  · rw [Filter.EventuallyEq]
    have h2 : (fun q => (𝓡∂ 3) (toClosedHalfSpace q)) ''
        {q | q ∈ a.source ∧ g q ∈ b.source} ∈
          𝓝[range (𝓡∂ 3)] ((𝓡∂ 3) (toClosedHalfSpace p)) := by
      rw [← (𝓡∂ 3).map_nhds_eq,
        ← UpperHalfSpace.isOpenEmbedding_toClosedHalfSpace.map_nhds_eq, Filter.map_map]
      exact Filter.image_mem_map hev
    filter_upwards [nhdsWithin_mono _ inter_subset_right h2] with w hw
    obtain ⟨q, hq, rfl⟩ := hw
    exact key q hq
  · exact key p (hev.self_of_nhds)

/-- **The charts of a complete hyperbolic structure form a smooth atlas.** -/
theorem isManifold_boundaryless : IsManifold (𝓡∂ 3) ∞ S.Boundaryless := by
  refine @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ ⟨?_⟩
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact (mem_groupoid_of_pregroupoid (PG := contDiffPregroupoid ∞ (𝓡∂ 3))).2
    ⟨S.contDiffOn_chart_change x y, S.contDiffOn_chart_change y x⟩

include S in
/-- A space with a complete hyperbolic structure has a smooth atlas with values in the
half-space. -/
theorem exists_smoothStructure :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) X, IsManifold (𝓡∂ 3) ∞ X :=
  ⟨(inferInstance : ChartedSpace (EuclideanHalfSpace 3) S.Boundaryless),
    S.isManifold_boundaryless⟩

end Hyperbolic.CompleteStructure
