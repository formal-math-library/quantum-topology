/-
The sign of the inverse of a boundary chart.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The sign of a chart at the interior points near its centre

An orientation is constant in the preferred chart at a point, which may be on the boundary.  So at
the nearby interior points the inverse of the chart has one local sign: it is one exactly when the
orientation at the centre is the standard one.

## Main results

* `FloerTheory.BorderedUniqueness.exists_sign_extChartAt_symm`: the sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- **The sign of the chart** at the interior points near its centre. -/
theorem exists_sign_extChartAt_symm (o : Manifold.Orientation (𝓡∂ n) M) (x₀ : M) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (s = 1 ↔ (Manifold.Orientation.euclidean n).toFun 0 = o.toFun x₀) ∧
      ∀ᶠ y in 𝓝 x₀, (𝓡∂ n).IsInteriorPoint y →
        o.HasLocalSign (extChartAt (𝓡∂ n) x₀).symm (extChartAt (𝓡∂ n) x₀ y) s := by
  classical
  set std : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
    (Manifold.Orientation.euclidean n).toFun (0 : EuclideanSpace ℝ (Fin n))
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin n)) := Fintype.card_fin _
  let ox : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := o.toFun x₀
  refine ⟨if std = ox then 1 else -1, by split_ifs <;> simp,
    ⟨fun h => by_contra fun h' => absurd ((if_neg h').symm.trans h) (by norm_num),
      fun h => if_pos h⟩, ?_⟩
  filter_upwards [o.locally_const x₀,
    (isOpen_extChartAt_source (I := 𝓡∂ n) x₀).mem_nhds (mem_extChartAt_source x₀)] with y hA hy hint
  obtain ⟨A, hA, hAo⟩ := hA
  let A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A
  set c := extChartAt (𝓡∂ n) x₀
  set d := extChartAt (𝓡∂ n) y
  have hyd : y ∈ d.source := mem_extChartAt_source y
  have hback : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A'.symm
      (o.toFun x₀) = o.toFun y := by
    rw [← _root_.Orientation.map_symm]
    exact (Equiv.symm_apply_eq _).2 hAo.symm
  refine ⟨A'.symm, ?_, ?_⟩
  · rw [c.left_inv hy, show (Manifold.Orientation.euclidean n).toFun (c y) = std from rfl]
    split_ifs with h
    · exact Or.inl ⟨rfl, by rw [h]; exact hback⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [show std = -ox from (_root_.Orientation.eq_or_eq_neg std ox hcard).resolve_left h,
        _root_.Orientation.map_neg]
      exact congrArg Neg.neg hback
  -- read in the chart at the point, the map has derivative the identity
  have hrange : range (𝓡∂ n) ∈ 𝓝 (c y) := by
    have hy' : y ∈ (chartAt (EuclideanHalfSpace n) x₀).source := by
      rwa [← extChartAt_source (I := 𝓡∂ n)]
    have hi := ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := (∞ : WithTop ℕ∞)) (by simp)
      (chart_mem_atlas _ x₀) hy').1 hint
    exact mem_interior_iff_mem_nhds.1
      (OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hi)
  have htgt : c.target ∈ 𝓝 (c y) := by
    have := extChartAt_target_mem_nhdsWithin' (I := 𝓡∂ n) hy
    rwa [nhdsWithin_eq_nhds.2 hrange] at this
  have hd : HasFDerivAt (fun v => A' (d (c.symm v))) (ContinuousLinearMap.id ℝ _) (c y) := by
    have h1 := (hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ n) (x := x₀) (y := y)
      ⟨hy, hyd⟩).hasFDerivAt hrange
    have h2 := (A'.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp _ h1
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show A' (tangentCoordChange (𝓡∂ n) x₀ y y v) = v
    refine (hA _).trans ?_
    rw [tangentCoordChange_comp ⟨⟨hy, hyd⟩, hy⟩, tangentCoordChange_self hy]
  have hcont : ∀ᶠ v in 𝓝 (c y), ContinuousAt (fun v => A' (d (c.symm v))) v := by
    have hs : ContinuousAt c.symm (c y) := continuousAt_extChartAt_symm' hy
    filter_upwards [eventually_mem_nhds_iff.2 htgt,
      hs.eventually ((isOpen_extChartAt_source y).mem_nhds (by rwa [c.left_inv hy]))] with v hv hvd
    exact A'.toContinuousLinearEquiv.continuous.continuousAt.comp
      ((continuousAt_extChartAt' hvd).comp
        ((continuousOn_extChartAt_symm x₀).continuousAt hv))
  refine (isOrientationPreservingAt_of_hasFDerivAt_id hd hcont).congr
    (Eventually.of_forall fun v => ?_)
  show A' (d (c.symm v)) = A'.symm.symm (extChartAt (𝓡∂ n) (c.symm (c y)) (c.symm v))
  rw [c.left_inv hy, LinearEquiv.symm_symm]

end FloerTheory.BorderedUniqueness

end
