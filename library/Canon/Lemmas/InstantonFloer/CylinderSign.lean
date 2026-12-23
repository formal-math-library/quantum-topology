/-
The orientation of the cylinder over a closed manifold by chart signs, and its two ends.
-/
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.InstantonFloer.CylinderChart
import Canon.Lemmas.Manifold.Orientation.Sign

/-!
# The chart signs of the cylinder

For a closed manifold `Y` of dimension `m` with an orientation `o` by chart signs
(`HQFT.ManifoldOrientation`), the cylinder `[0, 1] × Y`, charted over the half-space of dimension
`m + 1`, carries the orientation whose chart signs are those of `o` at the points `(t, y)` with
`t < 1` and the opposite signs at the points `(1, y)`: the preferred chart of the segment at its
top end point runs backwards.  For it the incoming end of the cylinder reverses the orientation
and the outgoing end preserves it, the boundary being oriented outward normal first.

## Main definitions

* `InstantonFloer.OrientedCylinder.sign o`: the chart signs of the cylinder.
* `InstantonFloer.OrientedCylinder.orientation o`: the orientation of the cylinder.

## Main results

* `InstantonFloer.OrientedCylinder.inEnd_cylinder`,
  `InstantonFloer.OrientedCylinder.outEnd_cylinder`: the two ends of the cylinder bordism are
  the slices at the levels `0` and `1`.
* `InstantonFloer.OrientedCylinder.mfderiv_ends_inl`,
  `InstantonFloer.OrientedCylinder.mfderiv_ends_inr`: the differentials of the two ends.
* `InstantonFloer.OrientedCylinder.sign_mul_boundaryOrientationDet_inl_neg`,
  `InstantonFloer.OrientedCylinder.sign_mul_boundaryOrientationDet_inr_pos`: the incoming end
  reverses the orientation and the outgoing end preserves it.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer

namespace OrientedCylinder

/-- The determinant of the change of coordinates between the preferred charts of the segment at
two points other than the top end point is `1`. -/
theorem det_tangentCoordChange_Icc_of_lt {a b : Icc (0 : ℝ) 1} (ha : (a : ℝ) < 1)
    (hb : (b : ℝ) < 1) : (tangentCoordChange (𝓡∂ 1) a b b).det = 1 := by
  have h1 : tangentCoordChange (𝓡∂ 1) b a b = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_Icc_of_lt 0 1 hb ha v
  have h2 := det_tangentCoordChange_mul_det (I := 𝓡∂ 1) (x := b) (x₀ := a) (y := b)
    (mem_chart_source _ b)
    (by rw [Icc_chartedSpaceChartAt_of_le_top ha]; exact hb)
  rw [h1] at h2
  simpa [ContinuousLinearMap.det] using h2

/-- The determinant of the change of coordinates from the preferred chart of the segment at its
top end point to the preferred chart at an interior point is `-1`. -/
theorem det_tangentCoordChange_Icc_of_top {a b : Icc (0 : ℝ) 1} (ha : 1 ≤ (a : ℝ))
    (hb : (b : ℝ) < 1) (hb' : 0 < (b : ℝ)) : (tangentCoordChange (𝓡∂ 1) a b b).det = -1 := by
  have h1 : tangentCoordChange (𝓡∂ 1) b a b = -ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_Icc_of_lt_of_top 0 1 hb hb' ha v
  have h2 := det_tangentCoordChange_mul_det (I := 𝓡∂ 1) (x := b) (x₀ := a) (y := b)
    (mem_chart_source _ b)
    (by rw [Icc_chartedSpaceChartAt_of_top_le ha]; exact hb')
  rw [h1] at h2
  have h3 : (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).det = -1 := by
    change LinearMap.det (-LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) = -1
    rw [show (-LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id by
      simp, LinearMap.det_smul]
    simp
  rw [h3] at h2
  linarith

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y]

/-- The cylinder `[0, 1] × Y`, charted over the half-space of dimension `m + 1`. -/
abbrev Space (m : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] : Type _ :=
  ProdOverHalfSpace m (Icc (0 : ℝ) 1 × Y)

/-- The determinant of a change of coordinates of the cylinder is the product of the
determinants of the changes of coordinates of the segment and of `Y`. -/
theorem det_tangentCoordChange (p q : Space m Y)
    (hq : q ∈ (extChartAt (𝓡∂ (m + 1)) p).source) :
    (tangentCoordChange (𝓡∂ (m + 1)) p q q).det =
      (tangentCoordChange (𝓡∂ 1) (toProd p).1 (toProd q).1 (toProd q).1).det *
        (tangentCoordChange (𝓡 m) (toProd p).2 (toProd q).2 (toProd q).2).det := by
  have hq' := (mem_extChartAt_source_iff p q).1 hq
  rw [extChartAt_prod] at hq'
  rw [tangentCoordChange_eq p q q ⟨(mem_extChartAt_source_iff p q).1 hq, mem_extChartAt_source _⟩,
    tangentCoordChange_prod ⟨hq'.1, mem_extChartAt_source _⟩ ⟨hq'.2, mem_extChartAt_source _⟩]
  change LinearMap.det ((modelEquiv m).toLinearEquiv.toLinearMap ∘ₗ
    ((tangentCoordChange (𝓡∂ 1) (toProd p).1 (toProd q).1 (toProd q).1 :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _).prodMap
      (tangentCoordChange (𝓡 m) (toProd p).2 (toProd q).2 (toProd q).2 :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)) ∘ₗ
    (modelEquiv m).toLinearEquiv.symm.toLinearMap) = _
  rw [LinearMap.det_conj, LinearMap.det_prodMap]

/-- The chart signs of the cylinder over `Y` for the chart signs `o` of `Y`: those of `o` at
the points `(t, y)` with `t < 1`, the opposite ones at the points `(1, y)`. -/
def sign (o : HQFT.ManifoldOrientation (𝓡 m) Y) (p : Space m Y) : ℤˣ :=
  if ((toProd p).1 : ℝ) < 1 then o.sign (toProd p).2 else -o.sign (toProd p).2

/-- The chart sign of the cylinder at a point `(t, y)` with `t < 1`. -/
theorem sign_of_lt (o : HQFT.ManifoldOrientation (𝓡 m) Y) {p : Space m Y}
    (hp : ((toProd p).1 : ℝ) < 1) : sign o p = o.sign (toProd p).2 :=
  if_pos hp

/-- The chart sign of the cylinder at a point `(1, y)`. -/
theorem sign_of_not_lt (o : HQFT.ManifoldOrientation (𝓡 m) Y) {p : Space m Y}
    (hp : ¬ ((toProd p).1 : ℝ) < 1) : sign o p = -o.sign (toProd p).2 :=
  if_neg hp

/-- The chart signs of the cylinder are coherent: they form an orientation. -/
theorem eventually_sign_mul_det_pos (o : HQFT.ManifoldOrientation (𝓡 m) Y) (p : Space m Y) :
    ∀ᶠ q in 𝓝 p, 0 < (((sign o p * sign o q : ℤˣ) : ℤ) : ℝ) *
      LinearMap.det (tangentCoordChange (𝓡∂ (m + 1)) p q q :
        EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) := by
  have hc : Continuous (toProd : Space m Y → Icc (0 : ℝ) 1 × Y) :=
    (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × Y) _).symm.continuous
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ (extChartAt (𝓡∂ (m + 1)) p).source :=
    extChartAt_source_mem_nhds p
  have h2 := (continuous_snd.comp hc).continuousAt.eventually
    (o.eventually_coherent (toProd p).2)
  have key : ∀ q : Space m Y, q ∈ (extChartAt (𝓡∂ (m + 1)) p).source →
      LinearMap.det (tangentCoordChange (𝓡∂ (m + 1)) p q q :
        EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) =
      (tangentCoordChange (𝓡∂ 1) (toProd p).1 (toProd q).1 (toProd q).1).det *
        LinearMap.det (tangentCoordChange (𝓡 m) (toProd p).2 (toProd q).2 (toProd q).2 :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun q hq => det_tangentCoordChange p q hq
  by_cases hp : ((toProd p).1 : ℝ) < 1
  · have h3 : ∀ᶠ q in 𝓝 p, ((toProd q).1 : ℝ) < 1 :=
      (isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp hc))
        continuous_const).mem_nhds hp
    filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
    rw [key q hq1, det_tangentCoordChange_Icc_of_lt hp hq3, one_mul, sign_of_lt o hp,
      sign_of_lt o hq3]
    exact hq2
  · filter_upwards [h1, h2] with q hq1 hq2
    have hq' := (mem_extChartAt_source_iff p q).1 hq1
    rw [extChartAt_prod] at hq'
    have hb' : 0 < ((toProd q).1 : ℝ) := by
      have := hq'.1
      rw [extChartAt_source, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hp)] at this
      exact this
    rw [key q hq1, sign_of_not_lt o hp]
    by_cases hb : ((toProd q).1 : ℝ) < 1
    · rw [det_tangentCoordChange_Icc_of_top (not_lt.1 hp) hb hb', sign_of_lt o hb]
      simpa using hq2
    · have hab : (toProd p).1 = (toProd q).1 :=
        Subtype.ext (le_antisymm ((toProd p).1.2.2.trans (not_lt.1 hb))
          ((toProd q).1.2.2.trans (not_lt.1 hp)))
      have hid : tangentCoordChange (𝓡∂ 1) (toProd q).1 (toProd q).1 (toProd q).1 =
          ContinuousLinearMap.id ℝ _ :=
        ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source _)
      rw [hab, hid, sign_of_not_lt o hb]
      simpa [ContinuousLinearMap.det] using hq2

/-- The orientation of the cylinder over `(Y, o)` by the chart signs `sign o`. -/
def orientation (o : HQFT.ManifoldOrientation (𝓡 m) Y) :
    HQFT.ManifoldOrientation (𝓡∂ (m + 1)) (Space m Y) where
  sign := sign o
  eventually_coherent := eventually_sign_mul_det_pos o

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The differential of the slice `y ↦ (a, y)` of the cylinder at the level `a` of the segment
is `v ↦ (0, v 0, …, v (m - 1))`. -/
theorem hasMFDerivAt_slice (a : Icc (0 : ℝ) 1) (y : Y) :
    HasMFDerivAt (𝓡 m) (𝓡∂ (m + 1)) (fun y : Y => (ofProd (a, y) : Space m Y)) y
      ((modelEquiv m).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m)))) := by
  have hd : MDifferentiableAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : Y => (a, y)) y :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := hd.hasMFDerivAt
  rw [mfderiv_prod_right] at h
  exact (hasMFDerivAt_ofProd (a, y)).comp y h

/-- The boundary determinant of `v ↦ (0, v 0, …, v (m - 1))` is `-1`: the outward normal
`(-1, 0, …, 0)` followed by the standard basis of the boundary hyperplane. -/
theorem boundaryOrientationDet_slice (m : ℕ) :
    HQFT.boundaryOrientationDet ((modelEquiv m).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m)))) = -1 := by
  unfold HQFT.boundaryOrientationDet
  have h : (Matrix.of fun i : Fin (m + 1) => Fin.cons
      (-(EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) i : ℝ) fun k =>
        ((modelEquiv m).toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))))
          (EuclideanSpace.single k 1) i) =
      Matrix.diagonal (Fin.cons (-1) fun _ => 1) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) i
    · simp
    · simp [Matrix.diagonal]
    · simpa [Matrix.diagonal, modelEquiv] using (Fin.succ_ne_zero k).symm
    · simp [Matrix.diagonal, modelEquiv, Pi.single_apply]
  rw [h, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

variable (M : BordismB.ClosedOrientedManifold m)

/-- The incoming end of the cylinder over `M` is its slice at the level `0`. -/
theorem inEnd_cylinder (y : M.carrier) :
    (BordismB.cylinder M).inEnd y = (ofProd (⊥, y) : Space m M.carrier) := by
  change BordismB.cylinderInCollar M.carrier (Manifold.halfLineMk 0, y) = (⊥, y)
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [BordismB.cylinderInCollar, BordismB.collarProfile]

/-- The outgoing end of the cylinder over `M` is its slice at the level `1`. -/
theorem outEnd_cylinder (y : M.carrier) :
    (BordismB.cylinder M).outEnd y = (ofProd (⊤, y) : Space m M.carrier) := by
  change BordismB.cylinderOutCollar M.carrier (Manifold.halfLineMk 0, y) = (⊤, y)
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [BordismB.cylinderOutCollar, BordismB.collarProfile]

/-- The differential of the two ends of the cylinder over `M` at a point of the incoming end is
`v ↦ (0, v 0, …, v (m - 1))`. -/
theorem mfderiv_ends_inl (y : M.carrier) :
    mfderiv (𝓡 m) (𝓡∂ (m + 1))
        (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd) (Sum.inl y) =
      (modelEquiv m).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))) := by
  rw [← Manifold.mfderiv_comp_inl]
  have hf : Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd ∘ Sum.inl =
      fun y : M.carrier => (ofProd (⊥, y) : Space m M.carrier) :=
    funext (inEnd_cylinder M)
  rw [hf]
  exact (hasMFDerivAt_slice (m := m) ⊥ y).mfderiv

/-- The differential of the two ends of the cylinder over `M` at a point of the outgoing end is
`v ↦ (0, v 0, …, v (m - 1))`. -/
theorem mfderiv_ends_inr (y : M.carrier) :
    mfderiv (𝓡 m) (𝓡∂ (m + 1))
        (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd) (Sum.inr y) =
      (modelEquiv m).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))) := by
  rw [← Manifold.mfderiv_comp_inr]
  have hf : Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd ∘ Sum.inr =
      fun y : M.carrier => (ofProd (⊤, y) : Space m M.carrier) :=
    funext (outEnd_cylinder M)
  rw [hf]
  exact (hasMFDerivAt_slice (m := m) ⊤ y).mfderiv

/-- The incoming end of the cylinder over `M` reverses the orientation: the chart sign of the
cylinder at `(0, y)`, times that of `M` at `y`, times the boundary determinant of the
differential of the end is negative. -/
theorem sign_mul_boundaryOrientationDet_inl_neg (o : HQFT.ManifoldOrientation (𝓡 m) M.carrier)
    (y : M.carrier) :
    (((sign o (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inl y)) *
        o.sign y : ℤˣ) : ℤ) : ℝ) * HQFT.boundaryOrientationDet (mfderiv (𝓡 m) (𝓡∂ (m + 1))
          (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd) (Sum.inl y)) < 0 := by
  have h2 : sign o (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd
      (Sum.inl y)) = o.sign y :=
    (congrArg (sign o) (inEnd_cylinder M y)).trans (sign_of_lt o (by simp))
  rw [mfderiv_ends_inl, h2, boundaryOrientationDet_slice]
  simp

/-- The outgoing end of the cylinder over `M` preserves the orientation: the chart sign of the
cylinder at `(1, y)`, times that of `M` at `y`, times the boundary determinant of the
differential of the end is positive. -/
theorem sign_mul_boundaryOrientationDet_inr_pos (o : HQFT.ManifoldOrientation (𝓡 m) M.carrier)
    (y : M.carrier) :
    0 < (((sign o (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd
        (Sum.inr y)) * o.sign y : ℤˣ) : ℤ) : ℝ) * HQFT.boundaryOrientationDet
          (mfderiv (𝓡 m) (𝓡∂ (m + 1))
            (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd) (Sum.inr y)) := by
  have h2 : sign o (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd
      (Sum.inr y)) = -o.sign y :=
    (congrArg (sign o) (outEnd_cylinder M y)).trans (sign_of_not_lt o (by simp))
  rw [mfderiv_ends_inr, h2, boundaryOrientationDet_slice]
  simp

end OrientedCylinder

end InstantonFloer
