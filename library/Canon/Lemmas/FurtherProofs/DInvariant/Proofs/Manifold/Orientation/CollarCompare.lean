import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.Orientation.Coorientation

/-!
# Comparing collars

A local diffeomorphism of `[0, ∞) × Y` at `(0, y)` that sends the point into the boundary takes
the unit vector of the half line inward and the vectors of `Y` along the boundary.  Two such maps
that agree near `y` on `{0} × Y` are joined by a segment of linear isomorphisms, so one preserves
orientation there as soon as the other does.

## Main results

* `FurtherProofs.DInvariant.Manifold.mfderiv_halfLine_prod_apply`: the differential at a point of
  the bottom.
* `FurtherProofs.DInvariant.Manifold.Orientation.PreservesAt.of_eventuallyEq_bottom`: the
  comparison. -/

open scoped Manifold ContDiff Topology

open Set Module Filter

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- At a point of the bottom sent into the boundary, a local diffeomorphism of `[0, ∞) × Y` has
on the vectors of `Y` the differential of its restriction, without normal component, and takes
the unit vector of the half line inward. -/
theorem mfderiv_halfLine_prod_apply [IsManifold (𝓡∂ (m + 1)) ∞ W] [IsManifold (𝓡 m) ∞ Y]
    {c : EuclideanHalfSpace 1 × Y → W} {y : Y}
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c (halfLineMk 0, y))
    (hb : (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, y)))
    {D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1))}
    (hD : D = mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, y)) :
    (∀ w, D (0, w) = mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun x => c (halfLineMk 0, x)) y w) ∧
      (∀ w, D (0, w) 0 = 0) ∧ 0 < D (EuclideanSpace.single 0 1, 0) 0 := by
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, y) :=
    hc.mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun x : Y => (halfLineMk 0, x)) y :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hDj : ∀ w, D (0, w) = mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun x => c (halfLineMk 0, x)) y w := by
    intro w
    have h := mfderiv_comp (I := 𝓡 m) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := 𝓡∂ (m + 1)) y hd hι
    rw [mfderiv_prod_right] at h
    rw [hD]
    exact (congrArg (fun L => L w) h).symm
  have hj0 : ∀ w, D (0, w) 0 = 0 := fun w => by
    rw [hDj]
    exact mfderiv_apply_zero_eq_zero (j := fun x => c (halfLineMk 0, x)) (hd.comp y hι)
      BoundarylessManifold.isInteriorPoint hb w
  refine ⟨hDj, hj0, lt_of_le_of_ne ?_ fun h0 => ?_⟩
  · rw [hD]
    refine mfderiv_apply_zero_nonneg hd hb (v := (EuclideanSpace.single 0 1, 0)) ?_
    rw [extChartAt_prod, ModelWithCorners.range_prod]
    refine ⟨?_, by simp⟩
    show extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) +
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∈ range (𝓡∂ 1)
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ ((extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) : EuclideanSpace ℝ (Fin 1)) +
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0
    have h := (chartAt (EuclideanHalfSpace 1) (halfLineMk 0) (halfLineMk 0)).2
    simp [extChartAt]
    linarith
  · have hall : ∀ v, D v 0 = 0 := by
      intro v
      have hv : v = v.1 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          (0 : EuclideanSpace ℝ (Fin m))) + (0, v.2) := by
        refine Prod.ext ?_ (by simp)
        ext i
        rw [Subsingleton.elim i 0]
        simp
      rw [hv, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hj0, ← h0]
      simp
    obtain ⟨v, hv⟩ := (hc.mfderivToContinuousLinearEquiv (by simp)).surjective
      (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
    have hv' : D v = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
      rw [hD]
      exact hv
    have h1 := hall v
    rw [hv'] at h1
    simp at h1

/-- Two local diffeomorphisms of `[0, ∞) × Y` at a point of the bottom sent into the boundary
that agree near it on the bottom: if one preserves orientation there, so does the other. -/
theorem Orientation.PreservesAt.of_eventuallyEq_bottom [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [IsManifold (𝓡 m) ∞ Y] {oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 m))
        (EuclideanHalfSpace 1 × Y)}
    {o : Manifold.Orientation (𝓡∂ (m + 1)) W} {c c' : EuclideanHalfSpace 1 × Y → W} {y : Y}
    (h : oP.PreservesAt o c' (halfLineMk 0, y))
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c (halfLineMk 0, y))
    (hc' : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c' (halfLineMk 0, y))
    (h0 : (fun x => c (halfLineMk 0, x)) =ᶠ[𝓝 y] fun x => c' (halfLineMk 0, x))
    (hb : (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, y))) :
    oP.PreservesAt o c (halfLineMk 0, y) := by
  have hp : c (halfLineMk 0, y) = c' (halfLineMk 0, y) := h0.self_of_nhds
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, y)
  let D' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c' (halfLineMk 0, y)
  obtain ⟨hj, hz, hpos⟩ := mfderiv_halfLine_prod_apply hc hb (D := D) rfl
  obtain ⟨hj', -, hpos'⟩ := mfderiv_halfLine_prod_apply hc' (hp ▸ hb) (D := D') rfl
  have hDD : ∀ w, D' (0, w) = D (0, w) := fun w => by
    rw [hj, hj', h0.mfderiv_eq]
    rfl
  have hinj : Function.Injective D := (hc.mfderivToContinuousLinearEquiv (by simp)).injective
  let L : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) := fun t => (1 - t) • D' + t • D
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (L t) := by
    rintro t ⟨ht0, ht1⟩
    have hi : Function.Injective (L t) := by
      refine (injective_iff_map_eq_zero (L t)).2 fun v hv => ?_
      have hv' : v = v.1 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          (0 : EuclideanSpace ℝ (Fin m))) + (0, v.2) := by
        refine Prod.ext ?_ (by simp)
        ext i
        rw [Subsingleton.elim i 0]
        simp
      have hLw : L t (0, v.2) = D (0, v.2) := by
        show (1 - t) • D' (0, v.2) + t • D (0, v.2) = _
        rw [hDD, ← add_smul, sub_add_cancel, one_smul]
      have hcomb : L t v =
          v.1 0 • L t (EuclideanSpace.single 0 1, 0) + D (0, v.2) := by
        conv_lhs => rw [hv', map_add, map_smul, hLw]
      have h1 : v.1 0 * ((1 - t) * D' (EuclideanSpace.single 0 1, 0) 0 +
          t * D (EuclideanSpace.single 0 1, 0) 0) = 0 := by
        have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin (m + 1)) => u 0) (hcomb.symm.trans hv)
        simp [L, hz] at h2
        linear_combination h2
      have hne : 0 < (1 - t) * D' (EuclideanSpace.single 0 1, 0) 0 +
          t * D (EuclideanSpace.single 0 1, 0) 0 := by
        rcases ht0.eq_or_lt with rfl | ht
        · simpa using hpos'
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hpos'.le) (mul_pos ht hpos)
      have ha : v.1 0 = 0 := (mul_eq_zero.1 h1).resolve_right hne.ne'
      rw [hcomb, ha, zero_smul, zero_add] at hv
      rw [hv', ha, zero_smul, zero_add]
      exact hinj (hv.trans (map_zero D).symm)
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L t).toLinearMap) ?_).1 hi⟩
    simp [Nat.add_comm]
  let w₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)))) :=
    oP.toFun (halfLineMk 0, y)
  have hL0 : L 0 = D' := ContinuousLinearMap.ext fun v => by
    show (1 - (0 : ℝ)) • D' v + (0 : ℝ) • D v = D' v
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have hL1 : L 1 = D := ContinuousLinearMap.ext fun v => by
    show (1 - (1 : ℝ)) • D' v + (1 : ℝ) • D v = D v
    rw [sub_self, one_smul, zero_smul, zero_add]
  have key : ∀ w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))),
      CarriesOrientation w₀ w D' → CarriesOrientation w₀ w D := fun w hw => by
    rw [← hL1]
    exact CarriesOrientation.of_isPreconnected (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      (L := L) (Continuous.continuousOn (by fun_prop)) hL (left_mem_Icc.2 zero_le_one)
      (w := w₀) (w' := w) (hL0.symm ▸ hw) (right_mem_Icc.2 zero_le_one)
  have h' := key _ (Orientation.preservesAt_iff_carriesOrientation.1 h)
  refine Orientation.preservesAt_iff_carriesOrientation.2 ?_
  rw [hp]
  exact h'

end FurtherProofs.DInvariant.Manifold

end
