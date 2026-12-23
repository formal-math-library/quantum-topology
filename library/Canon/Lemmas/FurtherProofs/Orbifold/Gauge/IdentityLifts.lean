/-
Lifts of the identity of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove

/-!
# Lifts of the identity

An isomorphism of two bundles over the same orbifold is given near each point by a local
diffeomorphism of the manifold over it, which lies over the identity.  If its derivative at the
point is one, then it is the identity near it.  So the isomorphism is given over the identity of the
manifold, and it is determined by its values at the regular points.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift.eventuallyEq_id`: lifts of the identity.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isCoveredLift`: isomorphisms over
  the identity of the manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.ext_of_regular`: isomorphisms which agree
  at the regular points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {e : OpenPartialHomeomorph (Cover I X) (Cover I X)} {x : X}

/-- **A lift of the identity** with the derivative one at the chosen point is the identity near
it. -/
theorem OrbifoldSpace.IsLift.eventuallyEq_id (h : IsLift (.refl X) x e)
    (hT : T.cover.derivMatrix T.cover e (lift x) = 1) : e =ᶠ[𝓝 (lift x)] id := by
  have h1 (i : Fin n) :
      (mfderiv I I e (lift x) (T.cover.frame i (lift x)) : E) = T.cover.frame i (lift x) := by
    have h2 : ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T.cover.frame l (lift x) =
      T.cover.frame i (lift x) := by simp [Matrix.one_apply]
    refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T.cover e _ i).trans ?_
    rw [hT]
    exact (congrArg (fun z => (∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T.cover.frame l z : E))
      h.apply_lift).trans h2
  refine T.eventuallyEq_id ⟨h.contMDiffOn, h.contMDiffOn_symm, h.proj_apply⟩ h.lift_mem_source
    h.apply_lift (ContinuousLinearMap.ext fun v => ?_)
  have h3 := T.cover.sum_coeff_smul (lift x) v
  conv_lhs => rw [← h3]
  refine (map_sum (mfderiv I I e (lift x)) _ _).trans (Eq.trans ?_ h3)
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg (_ • ·) (h1 i))

omit [I.Boundaryless] in
/-- A lift of an isomorphism which is the identity near the chosen point. -/
theorem MetricBundle.IsCoveredLift.exists_ofSet {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F F' : MetricBundle T V} {j : OpenPartialHomeomorph X X}
    {U : X → V ≃ₗᵢ[ℝ] V} {W : Cover I X → V ≃ₗᵢ[ℝ] V} (h : F.IsCoveredLift F' j U x e W)
    (he : e =ᶠ[𝓝 (lift x)] id) : ∃ (s : Set (Cover I X)) (hs : IsOpen s),
      F.IsCoveredLift F' (.refl X) U x (.ofSet s hs) W := by
  obtain ⟨s, hs, hso, hxs⟩ :=
    eventually_nhds_iff.1 (he.and (e.open_source.mem_nhds h.lift_mem_source))
  refine ⟨s, hso, ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, hxs, rfl,
    fun _ => mem_univ _, fun _ => rfl, fun _ => Iff.rfl⟩, fun k l y hy hk hl => ?_,
    fun {y} hy hy' => h.apply_eq (hs y hy).2 hy'⟩
  have h1 : e y = y := (hs y hy).1
  refine (h.isCovered k l y (hs y hy).2 (by rwa [h1]) hl).congr_of_eventuallyEq ?_
  filter_upwards [hso.mem_nhds hy] with z hz
  have h2 : e z = z := (hs z hz).1
  rw [InstantonKnot.MetricBundle.readMap, InstantonKnot.MetricBundle.readMap, h2]
  rfl

variable {F F' : QuaternionBundle T} {U U' : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b b' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

namespace QuaternionBundle

/-- **Isomorphisms of two bundles** over an orbifold are given near each point over the identity of
the manifold. -/
theorem IsBundleMap.exists_isCoveredLift (h : F.IsBundleMap F' (.refl X) U (fun _ => 1) b) (x : X) :
    ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F.toMetricBundle.IsCoveredLift F'.toMetricBundle (.refl X) U x (.ofSet s hs) W := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift (mem_univ x)
  obtain ⟨s, hs, h1⟩ := MetricBundle.IsCoveredLift.exists_ofSet (F := F.toMetricBundle)
    (F' := F'.toMetricBundle) (U := U) ⟨he.toIsLift, he.isBundleMap.isCovered,
      fun hy hy' => (he.apply_eq hy hy').1⟩ (he.toIsLift.eventuallyEq_id he.derivMatrix_eq)
  exact ⟨s, hs, W, h1⟩

/-- **Isomorphisms of two bundles** which agree at the regular points are equal. -/
theorem IsBundleMap.ext_of_regular (h : F.IsBundleMap F' (.refl X) U (fun _ => 1) b)
    (h' : F.IsBundleMap F' (.refl X) U' (fun _ => 1) b')
    (hU : ∀ y ∈ (regular : Set (Cover I X)), U (proj y) = U' (proj y)) : U = U' := by
  funext x
  obtain ⟨s, hs, W, h1⟩ := h.exists_isCoveredLift x
  obtain ⟨s', hs', W', h2⟩ := h'.exists_isCoveredLift x
  have hx := h1.lift_mem_source
  have hx' := h2.lift_mem_source
  have h3 := h1.apply_eq hx (mem_insert _ _)
  have h4 := h2.apply_eq hx' (mem_insert _ _)
  rw [proj_lift] at h3 h4
  rw [← h3, ← h4]
  have hk := T.cover.mem_source_index (lift x)
  set k := T.cover.index (lift x)
  have h5 := tendsto_nhds_unique_of_frequently_eq
    (h1.isCovered k k _ hx hk hk).continuousAt (h2.isCovered k k _ hx' hk hk).continuousAt <| by
      refine (mem_closure_iff_frequently.1 (dense_regular (lift x))).mp ?_
      filter_upwards [hs.mem_nhds hx, hs'.mem_nhds hx'] with w hw hw' hr
      rw [InstantonKnot.MetricBundle.readMap, InstantonKnot.MetricBundle.readMap,
        h1.apply_eq hw (.inr hr), h2.apply_eq hw' (.inr hr), hU w hr]
      rfl
  refine LinearIsometryEquiv.ext fun v => (F'.cover.turn k (lift x)).injective ?_
  simpa [InstantonKnot.MetricBundle.readMap] using
    DFunLike.congr_fun h5 (F.cover.turn k (lift x) v)

end QuaternionBundle

end FurtherProofs.Orbifold
