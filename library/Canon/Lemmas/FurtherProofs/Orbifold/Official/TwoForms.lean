/-
Two-forms over a bifold of dimension four from two-forms over the manifold over it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SelfDual

/-!
# Two-forms over a bifold

A two-form with values in the adjoint bundle of a bifold bundle of dimension four is a two-form over
the manifold over the bifold which the moves keep.

## Main definition

* `FurtherProofs.Orbifold.Official.moveMatrix`: the derivative of the chosen move to a point.

## Main results

* `FurtherProofs.Orbifold.Official.moveMatrix_mul_frameMatrix`: the chosen moves and the frames.
* `FurtherProofs.Orbifold.Official.exists_isTwoForm`: two-forms over the manifold over the bifold.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb GaugeAnalysis
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (coordinates)
open FurtherProofs.PropertyP (rotated rotated_one rotated_rotated)
open InstantonWeb.FlatModel (star_zero_end)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  [LindelofSpace M] [T2Space M] {A : BifoldAtlas 4 I M S}

/-- The derivative of the chosen move to a point, in the coordinates of the charts. -/
def moveMatrix (y : Over A) : Matrix (Fin 4) (Fin 4) ℝ :=
  jacobian (fun x => Over.coord (move (base y) (Over.mk (Over.index (lift (proj y))) x)))
    (Over.coord (lift (proj y)))

theorem jacobian_eq_moveMatrix {c y : Over A} (hc : lift (proj y) = c) {j : charts A}
    (hj : y.index = j) {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4} (hl : A.IsLift c.index j U ψ)
    (hU : c.coord ∈ U) (hm : ∀ x ∈ U, move (base y) (Over.mk c.index x) = Over.mk j (ψ x)) :
    jacobian ψ c.coord = moveMatrix y := by
  subst hc hj
  refine jacobian_congr_of_eventuallyEq ?_
  filter_upwards [hl.1.mem_nhds hU] with x hx
  rw [hm x hx, Over.coord_mk (hl.2.2.1 hx)]

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- The coordinates of the vectors of the frame. -/
private theorem coordinates_frame (y : Over A) (i : Fin 4) :
    coordinates (overAtlas A) y.index y ((overFrame g hA).frame i y) =
      InstantonKnot.Official.column (overMetric g) y.index i y.coord := by
  have h1 := InstantonKnot.Official.coordinates_chartFrame (I := 𝓘(ℝ, Coord 4)) (overMetric g)
    (hA y.index.1) (mem_image_chart y) i
  rw [inv_index] at h1
  refine Eq.trans ?_ h1
  show coordinates (overAtlas A) y.index y (InstantonKnot.Official.chartFrame (overMetric g)
    (InstantonKnot.Official.baseChart (I := 𝓘(ℝ, Coord 4)) (overMetric g) (isOriented_overAtlas A)
      (fun i => hA i.1) y) i y) = _
  rw [baseChart_over g hA]

/-- **The chosen moves and the frames.** -/
theorem moveMatrix_mul_frameMatrix (y : Over A) :
    moveMatrix y * frameMatrix g (lift (proj y)) =
      frameMatrix g y * (InvariantMetric.spin (isIsometry_move g ho hA) (base y) y)ᵀ := by
  obtain ⟨U, ψ, hl, hU, hm⟩ := exists_isLift_move (lift_mem_source y)
  rw [move_base] at hl hm
  ext ν i
  set c : Over A := lift (proj y)
  set Q := InvariantMetric.spin (isIsometry_move g ho hA) (base y) y
  have h1 := coordinates_mfderiv_move (lift_mem_source y) (move_base y) hl hU
    (fun x hx => (hm x hx).2) ((overFrame g hA).frame i c)
  have h2 : (mfderiv 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (move (base y)) c ((overFrame g hA).frame i c) :
      Coord 4) = ∑ l, Q i l • ((overFrame g hA).frame l y : Coord 4) :=
    (InvariantMetric.mfderiv_move_frame (isIsometry_move g ho hA) (lift_mem_source y) i).trans
      (congrArg (fun z : Over A => (∑ k, InvariantMetric.spin (isIsometry_move g ho hA) (base y) z i
        k • (overFrame g hA).frame k z : Coord 4)) (move_base y))
  have h3 : coordinates (overAtlas A) y.index y (∑ l, Q i l • (overFrame g hA).frame l y) =
      ∑ l, Q i l • InstantonKnot.Official.column (overMetric g) y.index l y.coord :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
      (congrArg (Q i l • ·) (coordinates_frame g hA y l)))
  have h4 := (congrArg (coordinates (overAtlas A) y.index y) h2).symm.trans h1
  rw [coordinates_frame g hA] at h4
  have h5 (w : Coord 4) : fderiv ℝ ψ c.coord w ν = ∑ μ, jacobian ψ c.coord ν μ * w μ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w]
    simp [map_sum, jacobian, mul_comm]
  have h6 := congrArg (fun v : Coord 4 => v ν) (h3.symm.trans h4)
  rw [← jacobian_eq_moveMatrix rfl rfl hl hU fun x hx => (hm x hx).2, Matrix.mul_apply,
    Matrix.mul_apply]
  refine (h5 _).symm.trans (h6.symm.trans ?_)
  simp [mul_comm, frameMatrix, InstantonKnot.Official.column]

variable {P : BifoldBundle A}

/-- **The law of a two-form along the chosen moves.** -/
theorem rotated_moveMatrix_mul {β : FrameTwoForm A} (hβ : P.IsTwoForm β) (y : Over A)
    (μ ν : Fin 4) : rotated (moveMatrix y)ᵀ (β y.index y.coord) μ ν *
      rotation P (base y) (lift (proj y)) = rotation P (base y) (lift (proj y)) *
        β (Over.index (lift (proj y))) (Over.coord (lift (proj y))) μ ν := by
  obtain ⟨U, ψ, h, H, hU, hψ, hr, hm⟩ :=
    exists_isFrameChange_move P (lift_mem_source y) (move_base y)
  have h1 : rotated (jacobian ψ _)ᵀ (β y.index (ψ _)) μ ν * h _ = h _ * β _ _ μ ν :=
    H.mul_twoForm hβ hU μ ν
  rwa [hψ, hr, jacobian_eq_moveMatrix rfl rfl H.isLift hU hm] at h1

/-- A two-form in another chart and another frame. -/
private def pull (J : Matrix (Fin 4) (Fin 4) ℝ) (h : End3) (w : Fin 4 → Fin 4 → End3)
    (μ ν : Fin 4) : End3 :=
  star h * rotated Jᵀ w μ ν * h

private theorem pull_pull (J J' : Matrix (Fin 4) (Fin 4) ℝ) (h h' : End3)
    (w : Fin 4 → Fin 4 → End3) : pull J h (pull J' h' w) = pull (J' * J) (h' * h) w := by
  unfold pull
  rw [rotated_mul, rotated_mul_left, rotated_rotated, ← Matrix.transpose_mul]
  simp only [star_mul, mul_assoc]

variable {f : Over A → Fin 4 → Fin 4 → End3}

open scoped Classical in
/-- A two-form over the manifold over the bifold in all charts. -/
private def ofOver (P : BifoldBundle A) (f : Over A → Fin 4 → Fin 4 → End3) : FrameTwoForm A :=
  fun i x => if x ∈ A.domain i then
    pull (jacobian (toChosen i x) x) (turnChosen P i x) (f (chosen i x)) else 0

section Law

variable {i : A.Index} {j : charts A} {U : Set (Coord 4)} {φ : Coord 4 → Coord 4}
  {h : Coord 4 → End3} {x : Coord 4}
  (hm : ∀ y μ ν, rotated (moveMatrix y)ᵀ (f y) μ ν * rotation P (base y) (lift (proj y)) =
    rotation P (base y) (lift (proj y)) * f (lift (proj y)) μ ν)
  (hf : ∀ (j : charts A) μ ν, ContDiffOn ℝ ∞ (fun x => f (Over.mk j x) μ ν) (A.domain j))

include hm in
private theorem ofOver_eq_of_isFree (H : IsFrameChange P i j U φ h) (hx : x ∈ U)
    (hfx : IsFree (A.axes i) x) :
    ofOver P f i x = pull (jacobian φ x) (h x) (f (Over.mk j (φ x))) := by
  obtain ⟨W, ψ, k, hk, hW, hkx, hm', h1, h2⟩ := exists_factor H hx hfx
  have hc : lift (proj (Over.mk j (φ x))) = chosen i x :=
    congrArg lift (proj_mk_of_isLift H.isLift hx)
  have h3 : f (chosen i x) = pull (jacobian ψ (chosen i x).coord) (k (chosen i x).coord)
      (f (Over.mk j (φ x))) := by
    funext μ ν
    have h4 := hm (Over.mk j (φ x)) μ ν
    rw [hc, ← hkx, ← jacobian_eq_moveMatrix hc (Over.index_mk j _) hk.isLift hW hm'] at h4
    rw [pull, mul_assoc, h4, ← mul_assoc, (hk.isRotation hW).1, one_mul]
  rw [ofOver, if_pos (H.isLift.2.1 hx), h1, h2, ← pull_pull, ← h3]

include hf in
private theorem contDiffOn_pull (H : IsFrameChange P i j U φ h) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => pull (jacobian φ x) (h x) (f (Over.mk j (φ x))) μ ν) U := by
  have h1 (α μ : Fin 4) : ContDiffOn ℝ ∞ (fun x => jacobian φ x α μ) U := fun x hx =>
    (contDiffAt_jacobian (H.contDiffAt hx) α μ).contDiffWithinAt
  refine ((contDiff_star.comp_contDiffOn H.contDiffOn).clm_comp (ContDiffOn.sum fun α _ =>
    ContDiffOn.sum fun γ _ => ((h1 α μ).mul (h1 γ ν)).smul ((hf j α γ).comp H.isLift.2.2.2.1
      H.isLift.2.2.1))).clm_comp H.contDiffOn

include hm hf in
/-- The form in a chart, by any change of charts. -/
private theorem ofOver_eq (H : IsFrameChange P i j U φ h) (hx : x ∈ U) :
    ofOver P f i x = pull (jacobian φ x) (h x) (f (Over.mk j (φ x))) := by
  obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P (H.isLift.2.1 hx)
  funext μ ν
  have h1 := eqOn_of_isFree (T := A.axes i) (H.isLift.1.inter ht.isLift.1)
    ((contDiffOn_pull hf H μ ν).continuousOn.mono inter_subset_left)
    ((contDiffOn_pull hf ht μ ν).continuousOn.mono inter_subset_right)
    (fun r hr hfr => congrFun₂ ((ofOver_eq_of_isFree hm H hr.1 hfr).symm.trans
      (ofOver_eq_of_isFree hm ht hr.2 hfr)) μ ν) ⟨hx, hV⟩
  refine Eq.trans ?_ h1.symm
  beta_reduce
  rw [ofOver, if_pos (H.isLift.2.1 hx), htx, htc, Over.mk_coord]

end Law

/-- **A two-form over the manifold over the bifold** which the chosen moves keep is one over the
bifold. -/
theorem exists_isTwoForm
    (hf : ∀ (j : charts A) μ ν, ContDiffOn ℝ ∞ (fun x => f (Over.mk j x) μ ν) (A.domain j))
    (hs : ∀ y μ ν, star (f y μ ν) = -f y μ ν) (hn : ∀ y μ ν, f y ν μ = -f y μ ν)
    (hm : ∀ y μ ν, rotated (moveMatrix y)ᵀ (f y) μ ν * rotation P (base y) (lift (proj y)) =
      rotation P (base y) (lift (proj y)) * f (lift (proj y)) μ ν) :
    ∃ β : FrameTwoForm A, P.IsTwoForm β ∧ ∀ p : Bifold A,
      β (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) = f (lift p) := by
  refine ⟨ofOver P f, ⟨fun i μ ν x hx => ?_, fun i x hx => if_neg hx, fun i x μ ν => ?_,
    fun i x μ ν => ?_, fun i j U ψ hl r hr hfr μ ν => ?_⟩, fun p => ?_⟩
  · obtain ⟨V, t, ht, hV, -⟩ := exists_isFrameChange_toChosen P hx
    refine (((contDiffOn_pull hf ht μ ν).contDiffAt
      (ht.isLift.1.mem_nhds hV)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ht.isLift.1.mem_nhds hV] with y hy
      using congrFun₂ (ofOver_eq hm hf ht hy) μ ν
  · unfold ofOver
    split_ifs
    · have h1 : star (rotated (jacobian (toChosen i x) x)ᵀ (f (chosen i x)) μ ν) =
          -rotated (jacobian (toChosen i x) x)ᵀ (f (chosen i x)) μ ν := by
        simp only [rotated, star_sum_end3, star_smul_end3, hs, smul_neg, Finset.sum_neg_distrib]
      rw [pull, star_mul, star_mul, star_star, h1, mul_assoc]
      exact (congrArg (star (turnChosen P i x) * ·) (neg_mul_end3 _ _)).trans (mul_neg_end3 _ _)
    · exact star_zero_end.trans neg_zero.symm
  · unfold ofOver
    split_ifs
    · rw [pull, pull, rotated_swap _ (hn _) μ ν, mul_neg_end3, neg_mul_end3]
    · exact neg_zero.symm
  · obtain ⟨h, H⟩ := exists_isFrameChange P hl
    obtain ⟨V, t, ht, hV, -⟩ := exists_isFrameChange_toChosen P (hl.2.2.1 hr)
    have h1 := ofOver_eq hm hf (H.trans ht) ⟨hr, hV⟩
    rw [jacobian_comp ((ht.contDiffAt hV).differentiableAt (by simp))
      ((H.contDiffAt hr).differentiableAt (by simp)), ← pull_pull, Function.comp_apply,
      ← ofOver_eq hm hf ht hV] at h1
    rw [← H.apply_eq hr hfr, h1, pull, mul_assoc, ← mul_assoc,
      FarTopology.Excision.FrameHolonomy.mul_star_of_isRotation (H.isRotation hr), one_mul]
    rfl
  · rw [ofOver, if_pos (Over.coord_mem _), toChosen_index_coord, turnChosen_index_coord,
      GaugeAnalysis.jacobian_id, chosen_index_coord]
    funext μ ν
    rw [pull, Matrix.transpose_one, rotated_one, star_one, one_mul, mul_one]

end FurtherProofs.Orbifold.Official
