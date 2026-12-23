/-
Examples and non-examples of the data of cylinder functions.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Trace
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.Winding

/-!
# Examples of cylinder data

On space, marked by all of it with the first axis as `w`, the real part of the lifted holonomy
around a solid torus linking the axis gives a cylinder function.  Its value is `-1` at the product
connection, the monodromy of the marking, and `-cos (π c)` at the connection with winding `c`.
Adding the trace of the rotation of the same, unmarked, torus adds `1 + 2 cos (2π c)`.  A torus
that meets the axis, or leaves the marked region, cannot be marked; two tori through the base disc
in opposite directions are no data, and the function must be conjugation invariant.

## Main results

* `GaugeAnalysis.CylinderExamples.eval_eq_of_value`: only the values over the disc count.
* `GaugeAnalysis.CylinderExamples.eval_linkingDatum`, `GaugeAnalysis.CylinderExamples.eval_pairDatum`: the
  two cylinder functions at the winding connections.
* `GaugeAnalysis.CylinderExamples.eq_false_of_crossing`,
  `GaugeAnalysis.CylinderExamples.eq_false_of_leaving`,
  `GaugeAnalysis.CylinderExamples.not_reversed`, `GaugeAnalysis.CylinderExamples.h_ne_imI`: the
  non-examples.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision.CircleModel

/-! ### Cylinder functions in general -/

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- The cylinder function is `v` when all values over the closed disc are `v`: the density has
integral one and vanishes outside the disc. -/
theorem eval_eq_of_value (D : CylinderDatum A U w) {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) (v : ℝ)
    (h : ∀ y, ‖y‖ ≤ 1 → D.value L B y = v) : D.eval L B = v := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  have e : (fun y => D.value L B y * D.μ y) = fun y => v * D.μ y := funext fun y => by
    by_cases hy : ‖y‖ ≤ 1
    · rw [h y hy]
    · rw [hμ y (hr.le.trans (not_le.1 hy).le), mul_zero, mul_zero]
  rw [CylinderDatum.eval, e, integral_const_mul, D.integral_μ, mul_one]

/-- A point of a marked torus is a point of the marked region. -/
theorem eq_false_of_exists_notMem (D : CylinderDatum A U w) (k : Fin D.l)
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) (h : D.q k t y ∉ U \ w) :
    D.marked k = false :=
  Bool.eq_false_iff.2 fun hm => h (D.marked_q k t y hm hy)

end General

/-! ### Two examples -/

/-- The bump of the density. -/
def densityBump : ContDiffBump (0 : Disc) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The density vanishes from radius `1 / 2` on. -/
theorem density_eq_zero {y : Disc} (hy : 1 / 2 ≤ ‖y‖) : densityBump.normed volume y = 0 := by
  refine Function.notMem_support.1 fun h => ?_
  rw [densityBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
  exact absurd h (not_lt.2 hy)

/-- A point of the disc has first coordinate at least `-1`. -/
theorem neg_one_le {y : Disc} (hy : ‖y‖ ≤ 1) : -1 ≤ y 0 := by
  have h := PiLp.norm_apply_le y 0
  rw [Real.norm_eq_abs] at h
  exact (abs_le.1 (h.trans hy)).1

/-- The derivative of the solid torus. -/
theorem fderiv_linkingTorus (t : ℝ) (y : Disc) (v : ℝ × Disc) :
    fderiv ℝ (fun p : ℝ × Disc => linkingTorus p.1 p.2) (t, y) v =
      pt (v.2 1) (v.2 0 * Real.cos t - (2 + y 0) * Real.sin t * v.1)
        (v.2 0 * Real.sin t + (2 + y 0) * Real.cos t * v.1) := by
  have hd := ((contDiff_linkingTorus.differentiable (by simp)) (t, y)).hasFDerivAt
  have key : ∀ k, fderiv ℝ (fun p : ℝ × Disc => linkingTorus p.1 p.2 k) (t, y) v =
      fderiv ℝ (fun p : ℝ × Disc => linkingTorus p.1 p.2) (t, y) v k := fun k =>
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (t, y) hd).fderiv) v
  have c : ∀ k : Fin 2, HasFDerivAt (fun p : ℝ × Disc => p.2 k)
      ((EuclideanSpace.proj k : Disc →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Disc)) (t, y) :=
    fun k => ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ ℝ Disc)).hasFDerivAt
  have hf : HasFDerivAt (fun p : ℝ × Disc => p.1) (ContinuousLinearMap.fst ℝ ℝ Disc) (t, y) :=
    (ContinuousLinearMap.fst ℝ ℝ Disc).hasFDerivAt
  refine coord_ext fun k => ?_
  rw [← key k]
  fin_cases k
  · have e : HasFDerivAt (fun p : ℝ × Disc => linkingTorus p.1 p.2 0) _ (t, y) := c 1
    simp [e.fderiv]
  · have e : HasFDerivAt (fun p : ℝ × Disc => linkingTorus p.1 p.2 1) _ (t, y) :=
      ((c 0).const_add 2).mul hf.cos
    simp [e.fderiv]
    ring
  · have e : HasFDerivAt (fun p : ℝ × Disc => linkingTorus p.1 p.2 2) _ (t, y) :=
      ((c 0).const_add 2).mul hf.sin
    simp [e.fderiv]
    ring

/-- The solid torus is immersed. -/
theorem injective_mfderiv_linkingTorus (t : ℝ) {y : Disc} (hy : -1 ≤ y 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × Disc) 𝓘(ℝ, Coord 3)
      (fun p : ℝ × Disc => linkingTorus p.1 p.2) (t, y)) := by
  rw [mfderiv_eq_fderiv]
  refine (injective_iff_map_eq_zero
    (fderiv ℝ (fun p : ℝ × Disc => linkingTorus p.1 p.2) (t, y))).2 fun v hv => ?_
  have hr : 0 < 2 + y 0 := by linarith
  rw [fderiv_linkingTorus] at hv
  have e0 := congrArg (fun z : Coord 3 => z 0) hv
  have e1 := congrArg (fun z : Coord 3 => z 1) hv
  have e2 := congrArg (fun z : Coord 3 => z 2) hv
  simp at e0 e1 e2
  have a : v.2 0 = 0 := by
    linear_combination Real.cos t * e1 + Real.sin t * e2 -
      v.2 0 * Real.sin_sq_add_cos_sq t
  have b : (2 + y 0) * v.1 = 0 := by
    linear_combination Real.cos t * e2 - Real.sin t * e1 -
      (2 + y 0) * v.1 * Real.sin_sq_add_cos_sq t
  refine Prod.ext ((mul_eq_zero.1 b).resolve_left hr.ne') ?_
  ext k
  fin_cases k
  · simpa using a
  · simpa using e0

/-- The solid torus avoids the axis. -/
theorem linkingTorus_notMem_axis (t : ℝ) {y : Disc} (hy : -1 ≤ y 0) :
    linkingTorus t y ∉ FlatModel.axis := by
  rintro ⟨h1, h2⟩
  have hr : 2 + y 0 ≠ 0 := by linarith
  simp only [linkingTorus, pt_one, pt_two, mul_eq_zero, hr, false_or] at h1 h2
  have := Real.sin_sq_add_cos_sq t
  rw [h1, h2] at this
  norm_num at this

/-- The real part of a quaternion is smooth. -/
theorem contDiff_re : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.re := by
  have e : (fun q : ℍ[ℝ] => q.re) = fun q => ⟪q, (1 : ℍ[ℝ])⟫ :=
    funext fun q => by simp [Quaternion.inner_def]
  rw [e]
  exact contDiff_id.inner ℝ contDiff_const

/-- The real part is invariant under conjugation by a unit. -/
theorem re_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (u : ℍ[ℝ]) : (g * u * star g).re = u.re := by
  have hn : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self g
    rw [hg, Quaternion.normSq_def'] at h
    linarith
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  linear_combination u.re * hn

/-- The real part of the lifted holonomy around the solid torus that links the axis. -/
def linkingDatum : CylinderDatum (smoothAtlas 3) univ FlatModel.axis where
  l := 1
  q _ := linkingTorus
  marked _ := true
  h p := (p.1 0).re
  μ := densityBump.normed volume
  contMDiff_q _ := contDiff_linkingTorus.contMDiff
  periodic_q _ y t := by simp [linkingTorus]
  immersion_q _ t _ hy := injective_mfderiv_linkingTorus t (neg_one_le hy)
  regular_q _ _ _ _ := id
  marked_q _ t _ _ hy := ⟨mem_univ _, linkingTorus_notMem_axis t (neg_one_le hy)⟩
  base_q _ _ _ _ := rfl
  contDiff_h := contDiff_re.comp ((contDiff_apply ℝ ℍ[ℝ] (0 : Fin 1)).comp contDiff_fst)
  invariant_h g R hg u v := re_conj hg.1 (u 0)
  contDiff_μ := densityBump.contDiff_normed
  nonneg_μ _ := densityBump.nonneg_normed _
  support_μ := ⟨1 / 2, by norm_num, fun _ => density_eq_zero⟩
  integral_μ := densityBump.integral_normed

/-- The trace of an endomorphism of `ℝ³`. -/
def traceFun (a : End3) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)

/-- The trace is the sum of the diagonal. -/
theorem traceFun_eq (a : End3) :
    traceFun a = ∑ k, a (EuclideanSpace.single k 1) k := by
  rw [traceFun, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [EuclideanSpace.inner_single_left]

/-- The trace is invariant under conjugation by a map with a quaternion over it. -/
theorem traceFun_conj {g : ℍ[ℝ]} {R : End3} (hR : LiftsRotation g R) (a : End3) :
    traceFun (R * a * star R) = traceFun a := by
  have h : (star R : End3).toLinearMap * R.toLinearMap = 1 := congrArg
    ContinuousLinearMap.toLinearMap (FarTopology.Excision.ParallelFrame.star_mul_self_of_lifts hR)
  show LinearMap.trace ℝ _ ((R.toLinearMap * a.toLinearMap) * (star R : End3).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, ← mul_assoc, h, one_mul]
  rfl

/-- The torus counted twice, marked and unmarked: the real part of the lifted holonomy plus the
trace of the rotation. -/
def pairDatum : CylinderDatum (smoothAtlas 3) univ FlatModel.axis where
  l := 2
  q _ := linkingTorus
  marked k := decide (k = 0)
  h p := (p.1 0).re + traceFun (p.2 1)
  μ := densityBump.normed volume
  contMDiff_q _ := contDiff_linkingTorus.contMDiff
  periodic_q _ y t := by simp [linkingTorus]
  immersion_q _ t _ hy := injective_mfderiv_linkingTorus t (neg_one_le hy)
  regular_q _ _ _ _ := id
  marked_q _ t _ _ hy := ⟨mem_univ _, linkingTorus_notMem_axis t (neg_one_le hy)⟩
  base_q _ _ _ _ := rfl
  contDiff_h := by
    refine (contDiff_re.comp ((contDiff_apply ℝ ℍ[ℝ] (0 : Fin 2)).comp contDiff_fst)).add ?_
    simp only [traceFun_eq]
    refine ContDiff.sum fun k _ => ?_
    exact (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)).comp
      (((contDiff_apply ℝ End3 (1 : Fin 2)).comp contDiff_snd).clm_apply contDiff_const)
  invariant_h g R hg u v := congrArg₂ (· + ·) (re_conj hg.1 (u 0)) (traceFun_conj hg (v 1))
  contDiff_μ := densityBump.contDiff_normed
  nonneg_μ _ := densityBump.nonneg_normed _
  support_μ := ⟨1 / 2, by norm_num, fun _ => density_eq_zero⟩
  integral_μ := densityBump.integral_normed

/-- The trace of a rotation about the first axis. -/
theorem traceFun_rotation (t : ℝ) : traceFun (rotation t) = 1 + 2 * Real.cos t := by
  rw [traceFun_eq]
  simp [Fin.sum_univ_three, rotation, ofMatrix_apply]
  ring

/-- The real part of the lifted holonomy. -/
theorem re_holonomy (c : ℝ) :
    (-halfAngle (-(c * (2 * Real.pi)))).re = -Real.cos (Real.pi * c) := by
  rw [Quaternion.re_neg, halfAngle_re,
    show -(c * (2 * Real.pi)) / 2 = -(Real.pi * c) by ring, Real.cos_neg]

/-- The piece at the base point is the one that contains the positive half plane. -/
theorem eq_piece_one {p : (smoothAtlas 3).Index × Set (Coord 3)} {y : Disc} (hy : -1 ≤ y 0)
    (hp : p ∈ twistedLift.pieces) (hx : linkingTorus 0 y ∈ p.2) : p = piece 1 := by
  rcases hp with rfl | rfl
  · rfl
  · rcases hx with h | h <;> simp [linkingTorus] at h
    linarith

/-- The base point lies in the first piece. -/
theorem base_mem {y : Disc} (hy : -1 ≤ y 0) : linkingTorus 0 y ∈ (piece 1).2 :=
  linkingTorus_mem_slit hy (Or.inr (by simp))

/-- At the connection with winding `c` the lifted holonomy of the linking torus has real part
`-cos (π c)`, and that is the only value. -/
theorem value_linkingDatum (c : ℝ) {y : Disc} (hy : ‖y‖ ≤ 1) :
    linkingDatum.value twistedLift (windingConnection c) y = -Real.cos (Real.pi * c) := by
  have hy' := neg_one_le hy
  have e : ∀ v, linkingDatum.IsValue twistedLift (windingConnection c) y v ↔
      v = -Real.cos (Real.pi * c) := by
    intro v
    constructor
    · rintro ⟨p, x, g, R, -, hm, hk, rfl⟩
      obtain ⟨hp, hxp⟩ := hm ⟨(0 : Fin 1), rfl⟩
      obtain ⟨hx, -, hs, -⟩ := hk (0 : Fin 1)
      obtain rfl : x = linkingTorus 0 y := hx
      obtain rfl := eq_piece_one hy' hp hxp
      show (g (0 : Fin 1)).re = _
      rw [(isSpinHolonomy_windingConnection_iff c hy' _).1 (hs rfl), re_holonomy]
    · rintro rfl
      exact ⟨piece 1, linkingTorus 0 y, fun _ => -halfAngle (-(c * (2 * Real.pi))),
        fun _ => rotation (-(c * (2 * Real.pi))), ⟨mem_univ _, isFree_empty _⟩,
        fun _ => ⟨Or.inl rfl, base_mem hy'⟩, fun k => ⟨rfl,
          (isHolonomy_windingConnection_iff c hy' _).2 rfl,
          fun _ => (isSpinHolonomy_windingConnection_iff c hy' _).2 rfl,
          fun h => Bool.noConfusion h⟩, (re_holonomy c).symm⟩
  have hu : ∃! v, linkingDatum.IsValue twistedLift (windingConnection c) y v :=
    ⟨_, (e _).2 rfl, fun v hv => (e v).1 hv⟩
  rw [CylinderDatum.value, dif_pos hu]
  exact (e _).1 hu.choose_spec.1

/-- The cylinder function of the linking torus at the connection with winding `c`. -/
theorem eval_linkingDatum (c : ℝ) :
    linkingDatum.eval twistedLift (windingConnection c) = -Real.cos (Real.pi * c) :=
  eval_eq_of_value _ _ _ _ fun _ hy => value_linkingDatum c hy

/-- At the product connection it is `-1`, the monodromy of the marking around `w`. -/
theorem eval_linkingDatum_product :
    linkingDatum.eval twistedLift (fun _ _ _ => 0) = -1 := by
  have h := eval_linkingDatum 0
  rwa [windingConnection_zero, mul_zero, Real.cos_zero] at h

/-- At the connection with winding `c` the marked loop gives its quaternion and the unmarked one
its rotation. -/
theorem value_pairDatum (c : ℝ) {y : Disc} (hy : ‖y‖ ≤ 1) :
    pairDatum.value twistedLift (windingConnection c) y =
      1 + 2 * Real.cos (2 * Real.pi * c) - Real.cos (Real.pi * c) := by
  have hy' := neg_one_le hy
  have val : (-halfAngle (-(c * (2 * Real.pi)))).re + traceFun (rotation (-(c * (2 * Real.pi)))) =
      1 + 2 * Real.cos (2 * Real.pi * c) - Real.cos (Real.pi * c) := by
    rw [re_holonomy, traceFun_rotation, Real.cos_neg, show c * (2 * Real.pi) = 2 * Real.pi * c by
      ring]
    ring
  have e : ∀ v, pairDatum.IsValue twistedLift (windingConnection c) y v ↔
      v = 1 + 2 * Real.cos (2 * Real.pi * c) - Real.cos (Real.pi * c) := by
    intro v
    constructor
    · rintro ⟨p, x, g, R, -, hm, hk, rfl⟩
      obtain ⟨hp, hxp⟩ := hm ⟨(0 : Fin 2), rfl⟩
      obtain ⟨hx, -, hs, -⟩ := hk (0 : Fin 2)
      obtain rfl : x = linkingTorus 0 y := hx
      obtain rfl := eq_piece_one hy' hp hxp
      obtain ⟨-, hR, -, -⟩ := hk (1 : Fin 2)
      show (g (0 : Fin 2)).re + traceFun (R (1 : Fin 2)) = _
      rw [(isSpinHolonomy_windingConnection_iff c hy' _).1 (hs rfl),
        (isHolonomy_windingConnection_iff c hy' _).1 hR, val]
    · rintro rfl
      refine ⟨piece 1, linkingTorus 0 y,
        fun k : Fin pairDatum.l => if (k : ℕ) = 0 then -halfAngle (-(c * (2 * Real.pi))) else 1,
        fun _ => rotation (-(c * (2 * Real.pi))), ⟨mem_univ _, isFree_empty _⟩,
        fun _ => ⟨Or.inl rfl, base_mem hy'⟩, fun (k : Fin 2) => ⟨rfl,
          (isHolonomy_windingConnection_iff c hy' _).2 rfl, fun h => ?_, fun h => ?_⟩, ?_⟩
      · exact (isSpinHolonomy_windingConnection_iff c hy' _).2
          (if_pos (congrArg Fin.val (of_decide_eq_true (p := k = 0) h)))
      · exact if_neg fun h0 => of_decide_eq_false (p := k = 0) h (Fin.ext h0)
      · exact val.symm
  have hu : ∃! v, pairDatum.IsValue twistedLift (windingConnection c) y v :=
    ⟨_, (e _).2 rfl, fun v hv => (e v).1 hv⟩
  rw [CylinderDatum.value, dif_pos hu]
  exact (e _).1 hu.choose_spec.1

/-- The cylinder function of the pair at the connection with winding `c`. -/
theorem eval_pairDatum (c : ℝ) : pairDatum.eval twistedLift (windingConnection c) =
    1 + 2 * Real.cos (2 * Real.pi * c) - Real.cos (Real.pi * c) :=
  eval_eq_of_value _ _ _ _ fun _ hy => value_pairDatum c hy

/-- A whole turn leaves the rotation alone and undoes the sign of the lift. -/
theorem eval_whole_turn :
    linkingDatum.eval twistedLift (windingConnection 1) = 1 ∧
      pairDatum.eval twistedLift (windingConnection 1) = 4 ∧
      pairDatum.eval twistedLift (windingConnection 0) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [eval_linkingDatum, eval_pairDatum]
  norm_num

/-! ### Non-examples -/

/-- A solid torus around the third axis. -/
def crossingTorus (t : ℝ) (y : Disc) : Coord 3 :=
  pt ((2 + y 0) * Real.cos t) ((2 + y 0) * Real.sin t) (y 1)

/-- A torus that meets `w` is not marked. -/
theorem eq_false_of_crossing (D : CylinderDatum (smoothAtlas 3) univ FlatModel.axis) (k : Fin D.l)
    (h : D.q k = crossingTorus) : D.marked k = false :=
  eq_false_of_exists_notMem D k (t := 0) (y := 0) (by simp) fun hm => hm.2 <| by
    rw [h]
    simp [crossingTorus, FlatModel.axis]

/-- A torus that leaves `U` is not marked, although it avoids `w`. -/
theorem eq_false_of_leaving (D : CylinderDatum (smoothAtlas 3) {p | 0 < p 1} FlatModel.axis)
    (k : Fin D.l) (h : D.q k = linkingTorus) : D.marked k = false :=
  eq_false_of_exists_notMem D k (t := Real.pi) (y := 0) (by simp) fun hm => by
    have := hm.1
    rw [h] at this
    simp [linkingTorus] at this
    linarith

/-- No data hold a torus and the same torus run backwards. -/
theorem not_reversed (D : CylinderDatum (smoothAtlas 3) univ FlatModel.axis) (k k' : Fin D.l)
    (h : D.q k = linkingTorus) : D.q k' ≠ fun t y => linkingTorus (-t) y := by
  intro h'
  have hg : ∀ᶠ p in 𝓝[{p : ℝ × Disc | ‖p.2‖ ≤ 1}] ((0 : ℝ), (0 : Disc)),
      D.q k p.1 p.2 = D.q k' p.1 p.2 := Quotient.exact (D.base_q k k' 0 (by simp))
  have ht : Tendsto (fun t : ℝ => (t, (0 : Disc))) (𝓝 0)
      (𝓝[{p : ℝ × Disc | ‖p.2‖ ≤ 1}] ((0 : ℝ), (0 : Disc))) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_id.prodMk continuous_const).tendsto 0,
      Eventually.of_forall fun t => by simp⟩
  have hs : Real.sin =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [ht.eventually hg] with t e
    rw [h, h'] at e
    have := congrArg (fun z : Coord 3 => z 2) e
    simp [linkingTorus] at this
    linarith
  have := hs.deriv_eq
  simp at this

/-- The second imaginary unit. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- Its real part. -/
@[simp] theorem unitJ_re : unitJ.re = 0 := rfl
/-- Its first imaginary part. -/
@[simp] theorem unitJ_imI : unitJ.imI = 0 := rfl
/-- Its second imaginary part. -/
@[simp] theorem unitJ_imJ : unitJ.imJ = 1 := rfl
/-- Its third imaginary part. -/
@[simp] theorem unitJ_imK : unitJ.imK = 0 := rfl

/-- The quaternion `j` lies over the half turn about the second axis. -/
theorem liftsRotation_unitJ :
    LiftsRotation unitJ (ofMatrix (Matrix.diagonal ![-1, 1, -1])) := by
  refine ⟨?_, fun v => ?_⟩
  · have h := Quaternion.normSq_eq_norm_mul_self unitJ
    rw [Quaternion.normSq_def'] at h
    simp at h
    nlinarith [norm_nonneg unitJ]
  · ext <;> simp [ofMatrix_apply, Matrix.diagonal_apply, im_re, im_imI,
      im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]

/-- The first imaginary part, which conjugation changes, is no function of a cylinder datum. -/
theorem h_ne_imI {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (k : Fin D.l) :
    D.h ≠ fun p => (p.1 k).imI := by
  intro e
  have := D.invariant_h _ _ liftsRotation_unitJ (fun _ => unitI) (fun _ => 1)
  rw [e] at this
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, unitI_re,
    unitI_imI, unitI_imJ, unitI_imK] at this
  linarith

end GaugeAnalysis.CylinderExamples

end
