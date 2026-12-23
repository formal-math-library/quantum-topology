/-
Isometries of half cylinders which agree at late times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Half cylinders

Two isometries of one half of a cylinder to parts of a Riemannian manifold are equal if they agree
at late times.  For the lines of the time are integral curves of a vector field.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.End.eqOn_map_of_late`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ}

section Cylinder

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N] {T : MetricFrame I N n}

/-- An isometry between parts of a cylinder which fixes a point fixes the times near it. -/
private theorem eventually_eq {j : OpenPartialHomeomorph (ℝ × N) (ℝ × N)}
    (h : T.cylinder.IsIdentification T.cylinder j) {t : ℝ} {y : N} (hp : (t, y) ∈ j.source)
    (h0 : j (t, y) = (t, y)) : ∀ᶠ s in 𝓝 t, j (s, y) = (s, y) := by
  have hc : Continuous fun s : ℝ => (s, y) := by fun_prop
  have hs (s : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun s : ℝ => (s, y)) s
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) :=
    (hasMFDerivAt_id s).prodMk (hasMFDerivAt_const y s)
  have hv : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent 1
      (fun p : ℝ × N => (⟨p, T.cylinder.frame 0 p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × N)))
      (j (t, y)) := by
    obtain ⟨k, hk⟩ := T.cylinder.exists_mem_source (j (t, y))
    exact (((isLocalFrameOn_cylinderFrame (T.isLocalFrameOn_gauge k)).contMDiffOn 0).contMDiffAt
      ((T.cylinder.isOpen_source k).mem_nhds hk)).of_le (by simp)
  have h1 : IsMIntegralCurveAt (I := 𝓘(ℝ, ℝ).prod I) (fun s : ℝ => j (s, y))
      (T.cylinder.frame 0) t := by
    filter_upwards [(j.open_source.preimage hc).mem_nhds hp] with s hsj
    refine ((((h.contMDiffAt hsj).mdifferentiableAt (by simp)).hasMFDerivAt).comp s
      (hs s)).congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
    have h3 : ((r, 0) : ℝ × E) = r • (T.cylinder.frame 0 (s, y) : ℝ × E) :=
      Prod.ext (mul_one r).symm (smul_zero r).symm
    refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) j (s, y)) h3).trans ?_
    rw [map_smul]
    exact congrArg (r • ·) (h.mfderiv_frame 0 (s, y) hsj)
  have h2 : IsMIntegralCurveAt (I := 𝓘(ℝ, ℝ).prod I) (fun s : ℝ => (s, y))
      (T.cylinder.frame 0) t := .of_forall fun s => (hs s).congr_mfderiv
    (ContinuousLinearMap.ext fun (r : ℝ) => Prod.ext (mul_one r).symm (smul_zero r).symm)
  exact isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless hv h1 h2 h0

end Cylinder

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [T2Space M] {T : MetricFrame I' M (n + 1)}

/-- **An isometry of a half cylinder** which is that of an end at late times is that of the end. -/
theorem MetricFrame.End.eqOn_map_of_late (e : T.End I) [BoundarylessManifold I e.Slice]
    {j : OpenPartialHomeomorph (ℝ × e.Slice) M} (hj : e.frame.cylinder.IsIdentification T j)
    (hs : e.map.source ⊆ j.source) {R : ℝ} (hR : ∀ p, R < e.sign * p.1 → j p = e.map p) :
    EqOn j e.map e.map.source := by
  rintro ⟨t, y⟩ ht
  have hc : Continuous fun s : ℝ => (s, y) := by fun_prop
  have hI : IsPreconnected {s : ℝ | 0 < e.sign * s} :=
    (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul e.sign) 0).isPreconnected
  have hm {s : ℝ} (h : 0 < e.sign * s) : (s, y) ∈ e.map.source := (e.mem_source_map _).2 h
  let U : Set ℝ := {s | 0 < e.sign * s ∧ j (s, y) = e.map (s, y)}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun s ⟨h0, h1⟩ => by
    have hk : e.frame.cylinder.IsIdentification e.frame.cylinder (j.trans e.map.symm) :=
      ((hj.trivial (V := ℝ)).trans e.isIdentification.trivial.symm).toIsIdentification
    have h2 : (s, y) ∈ (j.trans e.map.symm).source := ⟨hs (hm h0), by
      show j (s, y) ∈ e.map.target
      exact h1 ▸ e.map.map_source (hm h0)⟩
    have h3 : (j.trans e.map.symm) (s, y) = (s, y) :=
      (congrArg e.map.symm h1).trans (e.map.left_inv (hm h0))
    filter_upwards [eventually_eq hk h2 h3,
      ((j.trans e.map.symm).open_source.preimage hc).mem_nhds h2,
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h0] with r h4 h5 h6
    exact ⟨h6, (e.map.right_inv h5.2).symm.trans (congrArg e.map h4)⟩
  have h0 (a : ℝ) : e.sign * (e.sign * a) = a := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have hl := le_max_left R 0
  have hr := le_max_right R 0
  refine (hI.subset_of_closure_inter_subset hU ⟨e.sign * (max R 0 + 1), ?_, ?_, hR _ ?_⟩
    (fun s ⟨h1, h2⟩ => ⟨h2, ?_⟩) ((e.mem_source_map _).1 ht) : t ∈ U).2
  iterate 3
    show _ < e.sign * (e.sign * (max R 0 + 1))
    rw [h0]
    linarith
  have h2' : 0 < e.sign * s := h2
  exact tendsto_nhds_unique_of_frequently_eq
    ((j.continuousAt (hs (hm h2'))).comp (f := fun r => (r, y)) hc.continuousAt).tendsto
    ((e.map.continuousAt (hm h2')).comp (f := fun r => (r, y)) hc.continuousAt).tendsto
    ((mem_closure_iff_frequently.1 h1).mono fun r h => h.2)

end FurtherProofs.InstantonKnot
