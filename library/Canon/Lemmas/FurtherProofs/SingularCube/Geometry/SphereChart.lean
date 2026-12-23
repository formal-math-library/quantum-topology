/-
A chart of the 3-sphere of unit quaternions off a small ball around the pole, and a frame of the
sphere that extends the frame of the chart over this ball.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.InstantonFloer.TangentField

/-!
# Stereographic coordinates of the unit quaternions

The stereographic coordinates of a unit quaternion are a chart of the 3-sphere without the pole `k`.
Functions of the coordinates that are constant outside a ball are smooth on the sphere.  The
coordinate frame of `ℝ³` does not extend over the pole, but outside a ball it can be changed so that
it does.

## Main definitions and results

* `sphereChart R`: the stereographic coordinates up to the distance `R` from the origin.
* `sphereFrame R`: a smooth field of matrices with positive determinant, which is the differential
  of the chart in the left-invariant frame up to this distance.
* `contDiffOn_comp_sphereChart`: functions of the coordinates are smooth.
* `surfaceDeriv_comp_sphereChart`: their derivatives along the frame.
-/

open Set Filter Topology SingularInstanton Matrix Metric
open scoped Quaternion ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.SingularCube

/-- The last coordinate of the unit quaternions with stereographic coordinates of norm `R`. -/
def capHeight (R : ℝ) : ℝ := (R ^ 2 - 1) / (R ^ 2 + 1)

/-- The stereographic coordinates of a unit quaternion, if their norm is at most `R`, and otherwise
a point of norm `R`. -/
def sphereChart (R : ℝ) (x : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  if x.imK ≤ capHeight R then (1 - x.imK)⁻¹ • !₂[x.re, x.imI, x.imJ]
  else EuclideanSpace.single 0 R

/-- The four functions that give the frame of the chart and its extension over the pole. -/
def framePart (R : ℝ) (x : ℍ[ℝ]) : Fin 4 → ℝ :=
  let η := Real.smoothTransition ((x.imK - capHeight R) / (1 - capHeight R))
  ![1 - x.imK + η * (1 + x.imK), (1 - η) * x.imJ, -((1 - η) * x.imI), -((1 - η) * x.re)]

/-- A frame of the 3-sphere, which is up to the distance `R` from the origin the differential of the
stereographic coordinates in the left-invariant frame. -/
def sphereFrame (R : ℝ) (x : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := framePart R x
  (2 * p 0 ^ 2)⁻¹ • !![2 * (p 1 * p 3 + p 0 * p 2), 2 * (p 2 * p 3 - p 0 * p 1),
      p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 + p 3 ^ 2;
    2 * (p 1 * p 2 - p 0 * p 3), p 0 ^ 2 - p 1 ^ 2 + p 2 ^ 2 - p 3 ^ 2,
      2 * (p 2 * p 3 + p 0 * p 1);
    -(p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2), -(2 * (p 1 * p 2 + p 0 * p 3)),
      -(2 * (p 1 * p 3 - p 0 * p 2))]

variable {R : ℝ}

/-- The height is less than `1`. -/
theorem capHeight_lt_one (R : ℝ) : capHeight R < 1 := by
  rw [capHeight, div_lt_one (by positivity)]
  linarith

/-- The height is not less than `-1`. -/
theorem neg_one_le_capHeight (R : ℝ) : -1 ≤ capHeight R := by
  rw [capHeight, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg R]

/-- The height grows with the norm. -/
theorem capHeight_lt_capHeight {r : ℝ} (hr : 0 ≤ r) (h : r < R) : capHeight r < capHeight R := by
  have h1 : r ^ 2 < R ^ 2 := by nlinarith
  rw [capHeight, capHeight, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The first of the four functions is positive. -/
theorem framePart_zero_pos (R : ℝ) (x : ℍ[ℝ]) : 0 < framePart R x 0 := by
  have h1 := capHeight_lt_one R
  have h2 := neg_one_le_capHeight R
  show 0 < 1 - x.imK + Real.smoothTransition _ * (1 + x.imK)
  rcases lt_or_ge x.imK 1 with h | h
  · rcases le_or_gt x.imK (capHeight R) with h3 | h3
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      linarith
    · have := mul_nonneg (Real.smoothTransition.nonneg
        ((x.imK - capHeight R) / (1 - capHeight R))) (show 0 ≤ 1 + x.imK by linarith)
      linarith
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    linarith

/-- The determinant of the frame is positive. -/
theorem det_sphereFrame_pos (R : ℝ) (x : ℍ[ℝ]) : 0 < (sphereFrame R x).det := by
  have h0 := framePart_zero_pos R x
  have e : (sphereFrame R x).det = (2 * framePart R x 0 ^ 2)⁻¹ ^ 3 * (framePart R x 0 ^ 2 +
      framePart R x 1 ^ 2 + framePart R x 2 ^ 2 + framePart R x 3 ^ 2) ^ 3 := by
    rw [sphereFrame, det_smul, Fintype.card_fin, det_fin_three]
    congr 1
    simp
    ring
  rw [e]
  positivity

/-- The frame is smooth. -/
theorem contDiff_sphereFrame (R : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ fun x => sphereFrame R x i j := by
  have hc (k : Fin 4) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => Quaternion.linearIsometryEquivTuple x k :=
    (contDiff_euclidean.1 contDiff_id k).comp
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff
  have h0 : ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.re := hc 0
  have h1 : ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.imI := hc 1
  have h2 : ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.imJ := hc 2
  have h3 : ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.imK := hc 3
  have hη : ContDiff ℝ ∞ fun x : ℍ[ℝ] =>
      Real.smoothTransition ((x.imK - capHeight R) / (1 - capHeight R)) :=
    Real.smoothTransition.contDiff.comp ((h3.sub contDiff_const).div_const _)
  have hp (k : Fin 4) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => framePart R x k := by
    fin_cases k
    · exact (contDiff_const.sub h3).add (hη.mul (contDiff_const.add h3))
    · exact (contDiff_const.sub hη).mul h2
    · exact ((contDiff_const.sub hη).mul h1).neg
    · exact ((contDiff_const.sub hη).mul h0).neg
  have hi : ContDiff ℝ ∞ fun x : ℍ[ℝ] => (2 * framePart R x 0 ^ 2)⁻¹ :=
    (contDiff_const.mul ((hp 0).pow 2)).inv fun x => by
      have := framePart_zero_pos R x
      positivity
  have q0 := (hp 0).pow 2
  have q1 := (hp 1).pow 2
  have q2 := (hp 2).pow 2
  have q3 := (hp 3).pow 2
  have m01 := (hp 0).mul (hp 1)
  have m02 := (hp 0).mul (hp 2)
  have m03 := (hp 0).mul (hp 3)
  have m12 := (hp 1).mul (hp 2)
  have m13 := (hp 1).mul (hp 3)
  have m23 := (hp 2).mul (hp 3)
  refine hi.mul ?_
  fin_cases i <;> fin_cases j
  · exact contDiff_const.mul (m13.add m02)
  · exact contDiff_const.mul (m23.sub m01)
  · exact ((q0.sub q1).sub q2).add q3
  · exact contDiff_const.mul (m12.sub m03)
  · exact ((q0.sub q1).add q2).sub q3
  · exact contDiff_const.mul (m23.add m01)
  · exact (((q0.add q1).sub q2).sub q3).neg
  · exact (contDiff_const.mul (m12.add m03)).neg
  · exact (contDiff_const.mul (m13.sub m02)).neg

/-- The last coordinate of a point in stereographic coordinates. -/
theorem imK_stereoInv (y : EuclideanSpace ℝ (Fin 3)) :
    (toQuaternion (Knot.stereoInv y)).imK = capHeight ‖y‖ := by
  rw [toQuaternion, Knot.stereoInv_apply]
  rfl

/-- The chart is the inverse of the stereographic projection. -/
theorem sphereChart_stereoInv {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ R) :
    sphereChart R (toQuaternion (Knot.stereoInv y)) = y := by
  have h : capHeight ‖y‖ ≤ capHeight R := by
    rcases hy.eq_or_lt with h | h
    · rw [h]
    · exact (capHeight_lt_capHeight (norm_nonneg y) h).le
  rw [sphereChart, imK_stereoInv, if_pos h]
  have e := Knot.stereoProj_stereoInv y
  rw [Knot.stereoProj] at e
  conv_rhs => rw [← e]
  have e1 : (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4)) 3 = capHeight ‖y‖ := imK_stereoInv y
  rw [e1]
  rfl

/-- A unit quaternion below the height of the norm `R` has its coordinates. -/
theorem stereoInv_sphereChart {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : x.imK ≤ capHeight R) :
    toQuaternion (Knot.stereoInv (sphereChart R x)) = x := by
  have h1 : ‖Quaternion.linearIsometryEquivTuple x‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hx]
  have h2 := Knot.stereoInv_stereoProj h1 (h.trans_lt (capHeight_lt_one R)).ne
  have e : sphereChart R x = Knot.stereoProj (Quaternion.linearIsometryEquivTuple x) := if_pos h
  rw [e, h2]
  rfl

/-- A unit quaternion whose coordinates have a norm less than `R` is the point with them. -/
theorem stereoInv_sphereChart_of_lt {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : ‖sphereChart R x‖ < R) :
    toQuaternion (Knot.stereoInv (sphereChart R x)) = x := by
  refine stereoInv_sphereChart hx ?_
  by_contra h1
  rw [sphereChart, if_neg h1, PiLp.norm_single, Real.norm_eq_abs] at h
  exact h.not_ge (le_abs_self R)

/-- A unit quaternion above the height of the norm `r` has coordinates of at least this norm. -/
theorem le_norm_sphereChart {r : ℝ} (hR : r ≤ R) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h : capHeight r ≤ x.imK) : r ≤ ‖sphereChart R x‖ := by
  by_cases h1 : x.imK ≤ capHeight R
  · by_contra h2
    have h3 := capHeight_lt_capHeight (norm_nonneg _) (not_le.1 h2)
    rw [← imK_stereoInv, stereoInv_sphereChart hx h1] at h3
    linarith
  · rw [sphereChart, if_neg h1, PiLp.norm_single, Real.norm_eq_abs]
    exact hR.trans (le_abs_self R)

/-- The coordinates of a quaternion. -/
private theorem contDiff_coords :
    ContDiff ℝ ∞ (fun x : ℍ[ℝ] => (!₂[x.re, x.imI, x.imJ] : EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.imK := by
  have hc (k : Fin 4) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => Quaternion.linearIsometryEquivTuple x k :=
    (contDiff_euclidean.1 contDiff_id k).comp
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff
  refine ⟨contDiff_euclidean.2 fun i => ?_, hc 3⟩
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hc 2

/-- The stereographic coordinates are smooth below the height. -/
theorem contDiffAt_sphereChart {x : ℍ[ℝ]} (h : x.imK < capHeight R) :
    ContDiffAt ℝ ∞ (sphereChart R) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ℍ[ℝ] =>
      (1 - x.imK)⁻¹ • (!₂[x.re, x.imI, x.imJ] : EuclideanSpace ℝ (Fin 3))) x :=
    ((contDiffAt_const.sub contDiff_coords.2.contDiffAt).inv
      (sub_ne_zero.2 (h.trans (capHeight_lt_one R)).ne')).smul contDiff_coords.1.contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [contDiff_coords.2.continuous.continuousAt.eventually_lt continuousAt_const h]
    with y hy
  exact if_pos hy.le

/-- **Functions of the coordinates that are constant outside a ball** are smooth on the sphere. -/
theorem contDiffOn_comp_sphereChart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × EuclideanSpace ℝ (Fin 3) → F}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 ≤ r) (hR : r < R) {c : F}
    (hc : ∀ t y, r ≤ ‖y‖ → f (t, y) = c) :
    ContDiffOn ℝ ∞ (fun p : E × ℍ[ℝ] => f (p.1, sphereChart R (‖p.2‖⁻¹ • p.2))) {p | p.2 ≠ 0} := by
  intro p hp
  have h1 : ContDiffAt ℝ ∞ (fun p : E × ℍ[ℝ] => ‖p.2‖⁻¹ • p.2) p :=
    ((contDiffAt_snd.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd
  have h2 : ContinuousAt (fun p : E × ℍ[ℝ] => (‖p.2‖⁻¹ • p.2).imK) p :=
    contDiff_coords.2.continuous.continuousAt.comp h1.continuousAt
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge (‖p.2‖⁻¹ • p.2).imK (capHeight R) with h | h
  · have h3 : ContDiffAt ℝ ∞ (fun p : E × ℍ[ℝ] => sphereChart R (‖p.2‖⁻¹ • p.2)) p :=
      ContDiffAt.comp (g := sphereChart R) p (contDiffAt_sphereChart h) h1
    exact hf.contDiffAt.comp p (contDiffAt_fst.prodMk h3)
  · refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt h2
      ((capHeight_lt_capHeight hr hR).trans_le h), (isOpen_ne.preimage continuous_snd).mem_nhds hp]
      with q hq hq0
    exact hc _ _ (le_norm_sphereChart hR.le (norm_smul_inv_norm hq0) hq.le)

/-- The differential of the chart in the left-invariant frame. -/
theorem fderiv_sphereChart {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : x.imK < capHeight R) (j k : Fin 3) :
    fderiv ℝ (sphereChart R) x (x * imUnit k) j = sphereFrame R x j k := by
  have h1 : 1 - x.imK ≠ 0 := sub_ne_zero.2 (h.trans (capHeight_lt_one R)).ne'
  have hn : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, one_mul]
  have hη : Real.smoothTransition ((x.imK - capHeight R) / (1 - capHeight R)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith [capHeight_lt_one R]))
  -- the derivative along a line
  have key (v : ℍ[ℝ]) : fderiv ℝ (sphereChart R) x v j = (1 - x.imK)⁻¹ * ![v.re, v.imI, v.imJ] j +
      v.imK / (1 - x.imK) ^ 2 * ![x.re, x.imI, x.imJ] j := by
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((contDiffAt_sphereChart h).differentiableAt (by simp)).hasFDerivAt hl (by simp))
    have h3 (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have h4 := (((h3 x.imK v.imK).const_sub 1).inv (by simpa using h1)).mul
      (h3 (![x.re, x.imI, x.imJ] j) (![v.re, v.imI, v.imJ] j))
    refine (h2.congr_of_eventuallyEq ?_).unique (h4.congr_deriv ?_)
    · filter_upwards [(contDiff_coords.2.continuous.continuousAt.comp
        hl.continuousAt).eventually_lt continuousAt_const (by simpa using h)] with s hs
      have e : sphereChart R (x + s • v) = _ := if_pos hs.le
      simp only [Function.comp_apply, e]
      fin_cases j <;> simp
    · simp
      ring
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e2 : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [key, sphereFrame]
  simp only [framePart, hη, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  fin_cases j <;> fin_cases k <;> simp [e0, e1, e2] <;> field_simp <;>
    first | ring1 | linear_combination hn | linear_combination -hn

/-- **The derivative of a function of time and coordinates** along the frame. -/
theorem surfaceDeriv_comp_sphereChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → F} {t : ℝ} {x : ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f (t, sphereChart R x)) (hx : ‖x‖ = 1) (h : x.imK < capHeight R)
    (c : Fin 4 → ℝ) : surfaceDeriv (fun t x => f (t, sphereChart R x)) (t, x) c =
      fderiv ℝ f (t, sphereChart R x)
        (c 0, WithLp.toLp 2 ((sphereFrame R x).mulVec fun k => c k.succ)) := by
  have hd : HasFDerivAt (sphereChart R) (fderiv ℝ (sphereChart R) x) x :=
    ((contDiffAt_sphereChart h).differentiableAt (by simp)).hasFDerivAt
  have h1 : deriv (fun s => f (s, sphereChart R x)) t =
      fderiv ℝ f (t, sphereChart R x) (1, 0) :=
    (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))).deriv
  have h2 (k : Fin 3) : frameDeriv k (fun x => f (t, sphereChart R x)) x =
      fderiv ℝ f (t, sphereChart R x) (0, fderiv ℝ (sphereChart R) x (x * imUnit k)) :=
    frameDeriv_eq_of_hasFDerivAt k (hf.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk hd))
  have h3 : (WithLp.toLp 2 ((sphereFrame R x).mulVec fun k => c k.succ) :
      EuclideanSpace ℝ (Fin 3)) =
        ∑ k : Fin 3, c k.succ • fderiv ℝ (sphereChart R) x (x * imUnit k) := by
    ext j
    simp [mulVec, dotProduct, fderiv_sphereChart hx h, mul_comm]
  have h4 : (c 0, ∑ k : Fin 3, c k.succ • fderiv ℝ (sphereChart R) x (x * imUnit k)) =
      c 0 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) +
        ∑ k : Fin 3, c k.succ • ((0 : ℝ), fderiv ℝ (sphereChart R) x (x * imUnit k)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [surfaceDeriv, h1, h3, h4, map_add, map_smul, map_sum]
  simp_rw [h2, map_smul]

/-- **The differential of the inverse of the chart** in the left-invariant frame. -/
theorem fderiv_stereoInv {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < R)
    (w : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (fun y => toQuaternion (Knot.stereoInv y)) y w =
      ∑ k, ((sphereFrame R (toQuaternion (Knot.stereoInv y)))⁻¹.mulVec w) k •
        (toQuaternion (Knot.stereoInv y) * imUnit k) := by
  set x := toQuaternion (Knot.stereoInv y)
  have hn (z : EuclideanSpace ℝ (Fin 3)) : ‖toQuaternion (Knot.stereoInv z)‖ = 1 :=
    (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans
      (mem_sphere_zero_iff_norm.1 (Knot.stereoInv z).2)
  have hx : x.imK < capHeight R :=
    (imK_stereoInv y).trans_lt (capHeight_lt_capHeight (norm_nonneg y) hy)
  have hd : DifferentiableAt ℝ (fun y => toQuaternion (Knot.stereoInv y)) y :=
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.differentiable _).comp y
      (Knot.contDiff_coe_stereoInv.differentiable (by simp) y)
  set v := fderiv ℝ (fun y => toQuaternion (Knot.stereoInv y)) y w
  -- the image is tangent to the sphere
  have hv : ⟪x, v⟫ = 0 := by
    have h1 := hd.hasFDerivAt.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq
      (.of_forall fun z => by simp only [hn, one_pow]))
    simpa using congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A w) h1
  have hx1 : ‖x‖ = 1 := hn y
  have e := sum_inner_smul_mul_imUnit hx1 hv
  -- the chart carries it back
  have hw : fderiv ℝ (sphereChart R) x v = w := by
    have h1 := ((contDiffAt_sphereChart hx).differentiableAt (by simp)).hasFDerivAt.comp y
      hd.hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id y).congr_of_eventuallyEq (by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hy] with z hz
      exact sphereChart_stereoInv hz.le))
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A w) h2
  have hM : (sphereFrame R x).mulVec (fun k => ⟪v, x * imUnit k⟫) = w := by
    ext j
    rw [← hw]
    conv_rhs => rw [← e, map_sum]
    simp [mulVec, dotProduct, fderiv_sphereChart hx1 hx, mul_comm]
  have hu : IsUnit (sphereFrame R x).det := isUnit_iff_ne_zero.2 (det_sphereFrame_pos R x).ne'
  rw [← e, ← hM, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

end FurtherProofs.SingularCube
