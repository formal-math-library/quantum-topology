import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A solid torus in space as a ball with one handle

The maps below describe a solid torus around the circle of radius 2 in the horizontal plane of
`ℝ³`, cut into a ball and a solid cylinder.

## Main definitions and results

* `Published2.SolidTorusModel.bend`: bends `ℝ³` so that the first coordinate axis becomes the circle
  of radius 2.
* `Published2.SolidTorusModel.stretch`: stretches the solid cylinder `B¹ × B²` so that its end discs
  lie on the unit ball and on its translate by `2π`.
* `Published2.SolidTorusModel.preservesAt_of_det_pos`: a map of `ℝ³` whose Jacobian matrix has
  positive determinant preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Real

noncomputable section

namespace Published2.SolidTorusModel

/-- A map of `ℝ³` whose Jacobian matrix has positive determinant preserves orientation. -/
theorem preservesAt_of_det_pos {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i, HasFDerivAt (fun y => f y i)
      (∑ j, A i j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x)
    (hdet : 0 < A.det) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f x := by
  have h1 : HasFDerivAt f (Matrix.toLpLin 2 2 A).toContinuousLinearMap x := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    refine (hA i).congr_fderiv ?_
    ext y
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [h1.fderiv]
  have h2 : LinearMap.det (Matrix.toLpLin 2 2 A) = A.det := by
    rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact hdet.trans_eq h2.symm

/-- A map of `ℝ³` that is smooth near a point and preserves orientation there is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_preservesAt
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f x)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x :=
  h.isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' x)
    (hf.mono fun _ hy => contMDiffAt_iff_contDiffAt.2 hy)

/-- The closed unit disc of the plane in coordinates. -/
theorem mem_closedBall_plane {a b : ℝ} :
    !₂[a, b] ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ a ^ 2 + b ^ 2 ≤ 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The open unit disc of the plane in coordinates. -/
theorem mem_ball_plane {a b : ℝ} :
    !₂[a, b] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ a ^ 2 + b ^ 2 < 1 := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, sqrt_lt' one_pos]
  simp [Fin.sum_univ_two]

/-- Bends space so that the first coordinate axis becomes the circle of radius 2 around the third
axis, covered infinitely often. -/
def bend (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 - x 1) * cos (x 0), (2 - x 1) * sin (x 0), x 2]

/-- Stretches the solid cylinder `B¹ × B²` to a cylinder of radius `1 / 2` around the interval
`[1, 2π - 1]` of the first axis whose ends are curved, so that they fit on the unit spheres around
`0` and `2π`. -/
def stretch (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[π + p 0 * (π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4)), p 1 / 2, p 2 / 2]

/-- A point of the unit ball has second coordinate below 2. -/
theorem coord_lt_two {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) : x 1 < 2 := by
  linarith [(abs_le.1 ((PiLp.norm_apply_le x 1).trans hx)).2]

/-- Bending is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [bend] <;> fun_prop

/-- Bending preserves orientation near the first coordinate axis. -/
theorem preservesAt_bend {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 < 2) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) bend x := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  refine preservesAt_of_det_pos !![-((2 - x 1) * sin (x 0)), -cos (x 0), 0;
    (2 - x 1) * cos (x 0), -sin (x 0), 0; 0, 0, 1] ?_ ?_
  · intro i
    fin_cases i
    · refine (((hp 1).const_sub 2).mul (hp 0).cos).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
      ring
    · refine (((hp 1).const_sub 2).mul (hp 0).sin).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
      ring
    · refine (hp 2).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
  · have h1 := sin_sq_add_cos_sq (x 0)
    rw [Matrix.det_fin_three]
    simp
    nlinarith

/-- The stretching map is smooth inside the cylinder of radius 2. -/
theorem contDiffAt_stretch {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 ^ 2 + p 2 ^ 2 < 4) :
    ContDiffAt ℝ ∞ stretch p := by
  have h0 : 1 - (p 1 ^ 2 + p 2 ^ 2) / 4 ≠ 0 := by linarith
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) =>
      π + p 0 * (π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4))) p
    fun_prop (disch := exact h0)
  · change ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 1 / 2) p
    fun_prop
  · change ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 2 / 2) p
    fun_prop

/-- The stretching map preserves orientation inside the cylinder of radius 2. -/
theorem preservesAt_stretch {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 ^ 2 + x 2 ^ 2 < 4) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      stretch x := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h0 : 1 - (x 1 ^ 2 + x 2 ^ 2) / 4 ≠ 0 := by linarith
  have hs : √(1 - (x 1 ^ 2 + x 2 ^ 2) / 4) ≤ 1 := by
    rw [sqrt_le_one]
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hπ := pi_gt_three
  refine preservesAt_of_det_pos !![π - √(1 - (x 1 ^ 2 + x 2 ^ 2) / 4),
    x 0 * (x 1 / 4 / √(1 - (x 1 ^ 2 + x 2 ^ 2) / 4)),
    x 0 * (x 2 / 4 / √(1 - (x 1 ^ 2 + x 2 ^ 2) / 4)); 0, 1 / 2, 0; 0, 0, 1 / 2] ?_ ?_
  · intro i
    fin_cases i
    · refine (((hp 0).mul ((((((hp 1).pow 2).add ((hp 2).pow 2)).mul_const (1 / 4)).const_sub
        1).sqrt ?_ |>.const_sub π)).const_add π).congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
      · simpa [div_eq_mul_inv] using h0
      · exact .of_forall fun y => by simp [stretch, div_eq_mul_inv]
      · ext y
        simp [Fin.sum_univ_three, div_eq_mul_inv]
        ring
    · refine ((hp 1).mul_const (1 / 2)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
      · ext y
        simp [Fin.sum_univ_three]
      · exact .of_forall fun y => by simp [stretch, div_eq_mul_inv]
    · refine ((hp 2).mul_const (1 / 2)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
      · ext y
        simp [Fin.sum_univ_three]
      · exact .of_forall fun y => by simp [stretch, div_eq_mul_inv]
  · rw [Matrix.det_fin_three]
    simp
    nlinarith

/-- The bent cylinder is smooth inside the cylinder of radius 2. -/
theorem contDiffAt_bend_stretch {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 ^ 2 + p 2 ^ 2 < 4) :
    ContDiffAt ℝ ∞ (bend ∘ stretch) p :=
  contDiff_bend.contDiffAt.comp p (contDiffAt_stretch hp)

/-- The bent cylinder preserves orientation. -/
theorem preservesAt_bend_stretch {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 ^ 2 + p 2 ^ 2 < 4) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (bend ∘ stretch) p := by
  refine (preservesAt_bend ?_).comp (preservesAt_stretch hp) ?_ ?_
  · change p 1 / 2 < 2
    nlinarith [sq_nonneg (p 2), sq_nonneg (p 1 - 2)]
  · exact mdifferentiableAt_iff_differentiableAt.2
      (contDiff_bend.contDiffAt.differentiableAt (by simp))
  · exact mdifferentiableAt_iff_differentiableAt.2
      ((contDiffAt_stretch hp).differentiableAt (by simp))

/-- The bent ball is a local diffeomorphism up to its boundary. -/
theorem isLocalDiffeomorphAt_bend {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 < 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ bend x :=
  isLocalDiffeomorphAt_of_preservesAt (preservesAt_bend hx)
    (.of_forall fun _ => contDiff_bend.contDiffAt)

/-- The bent cylinder is a local diffeomorphism up to its boundary. -/
theorem isLocalDiffeomorphAt_bend_stretch {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 1 ^ 2 + p 2 ^ 2 < 4) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (bend ∘ stretch) p := by
  refine isLocalDiffeomorphAt_of_preservesAt (preservesAt_bend_stretch hp) ?_
  have h1 : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 1 ^ 2 + q 2 ^ 2 < 4} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [h1.mem_nhds hp] with q hq
  exact contDiffAt_bend_stretch hq

/-- Two points near the first axis that become equal after bending differ by a full turn. -/
theorem eq_of_bend_eq {x y : EuclideanSpace ℝ (Fin 3)} (hx : x 1 < 2) (hy : y 1 < 2)
    (h : bend x = bend y) : x 1 = y 1 ∧ x 2 = y 2 ∧ ∃ k : ℤ, x 0 - y 0 = 2 * π * k := by
  have h0 : (2 - x 1) * cos (x 0) = (2 - y 1) * cos (y 0) := congrArg (fun z => z 0) h
  have h1 : (2 - x 1) * sin (x 0) = (2 - y 1) * sin (y 0) := congrArg (fun z => z 1) h
  have h2 : x 2 = y 2 := congrArg (fun z => z 2) h
  have h3 : (2 - x 1) ^ 2 = (2 - y 1) ^ 2 := by
    have h4 := sin_sq_add_cos_sq (x 0)
    have h5 := sin_sq_add_cos_sq (y 0)
    calc (2 - x 1) ^ 2 = ((2 - x 1) * cos (x 0)) ^ 2 + ((2 - x 1) * sin (x 0)) ^ 2 := by
          linear_combination -(2 - x 1) ^ 2 * h4
      _ = (2 - y 1) ^ 2 := by rw [h0, h1]; linear_combination (2 - y 1) ^ 2 * h5
  have h4 : 2 - x 1 = 2 - y 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h <;> linarith
  have h5 : (2 - y 1) ≠ 0 := by linarith
  rw [h4] at h0 h1
  refine ⟨by linarith, h2, Angle.angle_eq_iff_two_pi_dvd_sub.1 ?_⟩
  exact Angle.cos_sin_inj (mul_left_cancel₀ h5 h0) (mul_left_cancel₀ h5 h1)

/-- Bending is periodic. -/
theorem bend_sub_two_pi (t a b : ℝ) : bend !₂[2 * π - t, a, b] = bend !₂[-t, a, b] := by
  simp [bend, cos_two_pi_sub, sin_two_pi_sub]

/-- The bent ball is embedded. -/
theorem bend_injOn {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : bend x = bend y) : x = y := by
  have hc : ∀ {z : EuclideanSpace ℝ (Fin 3)} (i : Fin 3), ‖z‖ ≤ 1 → |z i| ≤ 1 := fun i hz =>
    (PiLp.norm_apply_le _ i).trans hz
  obtain ⟨h1, h2, k, hk⟩ := eq_of_bend_eq (by linarith [(abs_le.1 (hc 1 hx)).2])
    (by linarith [(abs_le.1 (hc 1 hy)).2]) h
  have h3 := abs_le.1 (hc 0 hx)
  have h4 := abs_le.1 (hc 0 hy)
  have hπ := pi_gt_three
  have hk0 : k = 0 := by
    have h5 : (k : ℝ) < 1 := by nlinarith
    have h6 : (-1 : ℝ) < k := by nlinarith
    have h7 : k < 1 := by exact_mod_cast h5
    have h8 : -1 < k := by exact_mod_cast h6
    omega
  ext i
  fin_cases i
  · have : x 0 - y 0 = 0 := by rw [hk, hk0]; simp
    exact sub_eq_zero.1 this
  · exact h1
  · exact h2

/-- The half-width of the gap between the curved ends of the stretched cylinder. -/
theorem sqrt_bounds {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1) :
    0 < √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4) ∧ √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4) ≤ 1 := by
  refine ⟨sqrt_pos.2 (by linarith), ?_⟩
  rw [sqrt_le_one]
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-- The bent cylinder is embedded. -/
theorem bend_stretch_injOn {p q : EuclideanSpace ℝ (Fin 3)} (hp0 : |p 0| ≤ 1)
    (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1) (hq0 : |q 0| ≤ 1) (hq : q 1 ^ 2 + q 2 ^ 2 ≤ 1)
    (h : bend (stretch p) = bend (stretch q)) : p = q := by
  have hb : ∀ {z : EuclideanSpace ℝ (Fin 3)}, z 1 ^ 2 + z 2 ^ 2 ≤ 1 → stretch z 1 < 2 := by
    intro z hz
    change z 1 / 2 < 2
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 1 - 1)]
  obtain ⟨h1, h2, k, hk⟩ := eq_of_bend_eq (hb hp) (hb hq) h
  have h1' : p 1 = q 1 := by
    have : p 1 / 2 = q 1 / 2 := h1
    linarith
  have h2' : p 2 = q 2 := by
    have : p 2 / 2 = q 2 / 2 := h2
    linarith
  have hk' : (π + p 0 * (π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4))) -
      (π + q 0 * (π - √(1 - (q 1 ^ 2 + q 2 ^ 2) / 4))) = 2 * π * k := hk
  obtain ⟨h3, h4⟩ := sqrt_bounds hp
  rw [← h1', ← h2'] at hk'
  have hπ := pi_gt_three
  have h5 := abs_le.1 hp0
  have h6 := abs_le.1 hq0
  have hk0 : k = 0 := by
    have h9 : (p 0 - q 0) * (π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4)) = 2 * π * k := by
      linear_combination hk'
    have h5 : (k : ℝ) < 1 := by nlinarith
    have h6 : (-1 : ℝ) < k := by nlinarith
    have h7 : k < 1 := by exact_mod_cast h5
    have h8 : -1 < k := by exact_mod_cast h6
    omega
  have h7 : (p 0 - q 0) * (π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4)) = 0 := by
    rw [hk0] at hk'
    linear_combination hk'
  ext i
  fin_cases i
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right (by linarith))
  · exact h1'
  · exact h2'

/-- The end discs of the bent cylinder lie on the bent sphere. -/
theorem bend_stretch_end {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1)
    (hp0 : p 0 = 1 ∨ p 0 = -1) : ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 ∧
      bend x = bend (stretch p) := by
  have hs : √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4) ^ 2 = 1 - (p 1 ^ 2 + p 2 ^ 2) / 4 :=
    sq_sqrt (by linarith)
  refine ⟨!₂[-p 0 * √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4), p 1 / 2, p 2 / 2], ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    have h1 : p 0 ^ 2 = 1 := by rcases hp0 with h | h <;> rw [h] <;> norm_num
    simp only [Fin.sum_univ_three, norm_eq_abs, sq_abs]
    change (-p 0 * √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4)) ^ 2 + (p 1 / 2) ^ 2 + (p 2 / 2) ^ 2 = 1
    rw [mul_pow, neg_sq, h1, hs]
    ring
  · rcases hp0 with h | h
    · have h1 : stretch p = !₂[2 * π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4), p 1 / 2, p 2 / 2] := by
        rw [stretch, h]
        congr 2
        ring
      rw [h1, bend_sub_two_pi, h, neg_mul, one_mul]
    · have h1 : stretch p = !₂[√(1 - (p 1 ^ 2 + p 2 ^ 2) / 4), p 1 / 2, p 2 / 2] := by
        rw [stretch, h]
        congr 2
        ring
      rw [h1, h, neg_neg, one_mul]

/-- The bent cylinder meets the bent ball in its end discs only. -/
theorem abs_eq_one_of_bend_stretch_eq {p x : EuclideanSpace ℝ (Fin 3)} (hp0 : |p 0| ≤ 1)
    (hp : p 1 ^ 2 + p 2 ^ 2 ≤ 1) (hx : ‖x‖ ≤ 1) (h : bend (stretch p) = bend x) : |p 0| = 1 := by
  obtain ⟨h1, h2, k, hk⟩ := eq_of_bend_eq (by
    change p 1 / 2 < 2
    nlinarith [sq_nonneg (p 2), sq_nonneg (p 1 - 1)])
    (by linarith [(abs_le.1 ((PiLp.norm_apply_le x 1).trans hx)).2]) h
  have h1' : p 1 / 2 = x 1 := h1
  have h2' : p 2 / 2 = x 2 := h2
  have hk' : π + p 0 * (π - √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4)) - x 0 = 2 * π * k := hk
  obtain ⟨h3, h4⟩ := sqrt_bounds hp
  have h5 : |x 0| ≤ √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4) := by
    refine abs_le_sqrt ?_
    rw [EuclideanSpace.norm_eq, sqrt_le_one] at hx
    simp only [Fin.sum_univ_three, norm_eq_abs, sq_abs] at hx
    rw [← h1', ← h2'] at hx
    linarith
  have h6 := abs_le.1 h5
  have h7 := abs_le.1 hp0
  have hπ := pi_gt_three
  set s := √(1 - (p 1 ^ 2 + p 2 ^ 2) / 4)
  have hk0 : k = 0 ∨ k = 1 := by
    have h5 : (k : ℝ) < 2 := by nlinarith
    have h6 : (-1 : ℝ) < k := by nlinarith
    have h7 : k < 2 := by exact_mod_cast h5
    have h8 : -1 < k := by exact_mod_cast h6
    omega
  rcases hk0 with rfl | rfl
  · have h8 : p 0 = -1 := by
      refine le_antisymm ?_ h7.1
      by_contra hcon
      have : 0 < (p 0 + 1) * (π - s) := mul_pos (by linarith) (by linarith)
      simp at hk'
      nlinarith
    rw [h8]
    simp
  · have h8 : p 0 = 1 := by
      refine le_antisymm h7.2 ?_
      by_contra hcon
      have : 0 < (1 - p 0) * (π - s) := mul_pos (by linarith) (by linarith)
      simp at hk'
      nlinarith
    rw [h8]
    simp

end Published2.SolidTorusModel
