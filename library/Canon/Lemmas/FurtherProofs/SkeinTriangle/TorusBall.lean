/-
A ball in the product of a circle and a sphere which shows the picture of a crossing.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusOrientation

/-!
# The straight ball

The two arcs of the picture of a crossing are straightened, and the lines become pieces of the
fibres over the first two corners of the sphere.  The ball is turned so that the sphere over the
point `1` of the circle separates the two arcs of the picture `0`.

## Main definition and result

* `FurtherProofs.SkeinTriangle.IsTorusBall`: the balls which show the picture of a crossing.
* `FurtherProofs.SkeinTriangle.exists_isTorusBall`: there is such a ball.
-/

open InstantonFloer.CubeExample (turnEquation)
open FurtherProofs.SingularCube (longArcs mem_longArcs_iff pictureHeight pictureHeight_pos
  pictureHeight_neg contDiff_pictureHeight one_le_four_mul_sq_pictureHeight pictureHeight_eq_abs
  abs_sq_pictureHeight_sub_le)
open scoped Manifold ContDiff
open Function Manifold Metric

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold

/-- The ball `B` shows the picture of a crossing.  Its upper arc lies on the fibre over the first
corner and the lower one on the fibre over the second corner.  The ball does not meet the other two
fibres and the sphere over the point `-1` of the circle.  A circle between the two pairs of fibres
bounds a disc which does not meet the link that shows the picture `0` in the ball. -/
structure IsTorusBall (B : EuclideanSpace ℝ (Fin 3) → CircleSphere) : Prop where
  isOrientedBall : Skein.IsOrientedBall torusOrientation B
  injective : Injective B
  eq_corner_zero_iff (q : EuclideanSpace ℝ (Fin 3)) : (B q).2 = corner 0 ↔ q ∈ longArcs ∧ 0 < q 0
  eq_corner_one_iff (q : EuclideanSpace ℝ (Fin 3)) : (B q).2 = corner 1 ↔ q ∈ longArcs ∧ q 0 < 0
  fst_ne (q : EuclideanSpace ℝ (Fin 3)) : (B q).1 ≠ -1
  pos (q : EuclideanSpace ℝ (Fin 3)) : 0 < (B q).2.1 1
  exists_disc : ∃ δ : ℂ → CircleSphere, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ δ ∧
    (∀ t : ℝ, δ (Circle.exp (2 * Real.pi * t)) = torusFold (FlatTorus.proj !₂[0, t, 1 / 4])) ∧
    ∀ w, (∀ q ∈ closedBall 0 1, B q = δ w → turnEquation 0 (0, q) ≠ 0) ∧
      (δ w ∉ B '' closedBall 0 1 → torusEquation (δ w) ≠ 0)

/-- A smooth function which is `-1` below `-1 / 2` and `1` above `1 / 2`. -/
private def level (s : ℝ) : ℝ := 2 * Real.smoothTransition (s + 1 / 2) - 1

/-- The function is smooth. -/
private theorem contDiff_level : ContDiff ℝ ∞ level :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const))).sub contDiff_const

/-- The values of the function from one half on, with a sign. -/
private theorem level_mul {e s : ℝ} (he : e = 1 ∨ e = -1) (hs : 1 ≤ 4 * s ^ 2) (h0 : 0 < s) :
    level (e * s) = e := by
  have h1 : 1 / 2 ≤ s := by nlinarith
  rcases he with rfl | rfl
  · rw [level, Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · rw [level, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

/-- The function has the sign of its argument. -/
private theorem level_mul_self_nonneg (s : ℝ) : 0 ≤ level s * s := by
  have h : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have h1 := expNegInvGlue.pos_of_pos (x := 1 / 2) (by norm_num)
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul,
      div_mul_cancel_right₀ h1.ne', one_div]
  rcases le_total 0 s with hs | hs
  · have h1 := Real.smoothTransition.monotone (show 1 / 2 ≤ s + 1 / 2 by linarith)
    exact mul_nonneg (by rw [level]; linarith) hs
  · have h1 := Real.smoothTransition.monotone (show s + 1 / 2 ≤ 1 / 2 by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (by rw [level]; linarith) hs

/-- Coordinates in which the two arcs are parallel lines. -/
private def straight (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / pictureHeight ((p 1 + level (p 0) * p 2) / 2), p 2 - level (p 0) * p 1,
    p 1 + level (p 0) * p 2]

/-- The way back from the coordinates `straight`. -/
private def bent (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 * pictureHeight (q 2 / 2),
    (q 2 - level (q 0 * pictureHeight (q 2 / 2)) * q 1) /
      (1 + level (q 0 * pictureHeight (q 2 / 2)) ^ 2),
    (q 1 + level (q 0 * pictureHeight (q 2 / 2)) * q 2) /
      (1 + level (q 0 * pictureHeight (q 2 / 2)) ^ 2)]

/-- The map `bent` is a left inverse of `straight`. -/
private theorem bent_straight (p : EuclideanSpace ℝ (Fin 3)) : bent (straight p) = p := by
  have h1 := (pictureHeight_pos ((p 1 + level (p 0) * p 2) / 2)).ne'
  have h2 : (1 : ℝ) + level (p 0) ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · simp [bent, straight, h1]
  · simp [bent, straight, h1]
    field_simp
    ring
  · simp [bent, straight, h1]
    field_simp
    ring

/-- The points with the first two coordinates `±1` and `0`. -/
private theorem straight_eq_iff {e : ℝ} (he : e = 1 ∨ e = -1) (p : EuclideanSpace ℝ (Fin 3)) :
    straight p 0 = e ∧ straight p 1 = 0 ↔ p 1 = e * p 2 ∧ p 0 = e * pictureHeight (p 2) := by
  have h1 (u : ℝ) : level (e * pictureHeight u) = e :=
    level_mul he (one_le_four_mul_sq_pictureHeight u) (pictureHeight_pos u)
  have h2 : e * (e * p 2) = p 2 ∧ pictureHeight (e * p 2) = pictureHeight (p 2) := by
    rcases he with rfl | rfl
    · simp
    · simp [pictureHeight_neg]
  change p 0 / pictureHeight ((p 1 + level (p 0) * p 2) / 2) = e ∧ p 2 - level (p 0) * p 1 = 0 ↔ _
  rw [div_eq_iff (pictureHeight_pos _).ne', sub_eq_zero]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : level (p 0) = e := by
      rw [h3]
      exact h1 _
    rw [h5] at h3 h4
    have h6 : p 1 = e * p 2 := by rcases he with rfl | rfl <;> linarith
    exact ⟨h6, by rw [h3, h6, add_self_div_two, h2.2]⟩
  · rintro ⟨h3, h4⟩
    have h5 : level (p 0) = e := by
      rw [h4]
      exact h1 _
    rw [h5, h4, h3, add_self_div_two, h2.2, h2.1]
    exact ⟨rfl, rfl⟩

/-- The upper arc is a line in the coordinates `straight`. -/
private theorem mem_longArcs_and_pos_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ longArcs ∧ 0 < p 0 ↔ straight p 0 = 1 ∧ straight p 1 = 0 := by
  have h1 := pictureHeight_pos (p 2)
  rw [straight_eq_iff (.inl rfl), mem_longArcs_iff, one_mul, one_mul]
  constructor
  · rintro ⟨h2 | h2, h3⟩
    · exact h2
    · linarith [h2.2]
  · exact fun h2 => ⟨.inl h2, by rwa [h2.2]⟩

/-- The lower arc is a line in the coordinates `straight`. -/
private theorem mem_longArcs_and_neg_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ longArcs ∧ p 0 < 0 ↔ straight p 0 = -1 ∧ straight p 1 = 0 := by
  have h1 := pictureHeight_pos (p 2)
  rw [straight_eq_iff (.inr rfl), mem_longArcs_iff, neg_one_mul, neg_one_mul]
  constructor
  · rintro ⟨h2 | h2, h3⟩
    · linarith [h2.2]
    · exact h2
  · exact fun h2 => ⟨.inr h2, by rw [h2.2]; linarith⟩

/-- The coordinates are smooth. -/
private theorem contDiff_straight : ContDiff ℝ ∞ straight := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h1 := (contDiff_level.comp (h 0))
  have h2 := (h 1).add (h1.mul (h 2))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (h 0).div (contDiff_pictureHeight.comp (h2.div_const 2))
      fun p => (pictureHeight_pos _).ne'
  · exact (h 2).sub (h1.mul (h 1))
  · exact h2

/-- The way back is smooth. -/
private theorem contDiff_bent : ContDiff ℝ ∞ bent := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h1 := (h 0).mul (contDiff_pictureHeight.comp ((h 2).div_const 2))
  have h2 := contDiff_level.comp h1
  have h3 (p : EuclideanSpace ℝ (Fin 3)) :
      (1 : ℝ) + level (p 0 * pictureHeight (p 2 / 2)) ^ 2 ≠ 0 := by positivity
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact h1
  · exact ((h 2).sub (h2.mul (h 1))).div (contDiff_const.add (h2.pow 2)) h3
  · exact ((h 1).add (h2.mul (h 2))).div (contDiff_const.add (h2.pow 2)) h3

/-- The ball, up to its orientation, which depends on the sign `e`. -/
private def ball (e : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : CircleSphere :=
  (Circle.exp (2 * Real.arctan (straight p 2)), direction !₂[straight p 0, 1, e * straight p 1])

/-- A left inverse of `ball`. -/
private def unball (e : ℝ) (y : ℂ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  bent !₂[y.2 0 / y.2 1, e * (y.2 2 / y.2 1), y.1.im / (1 + y.1.re)]

/-- A vector with second coordinate `1` is not zero. -/
private theorem ne_zero (a b : ℝ) : (!₂[a, 1, b] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h =>
  one_ne_zero (congrFun (congrArg WithLp.ofLp h) 1)

/-- The direction of such a vector has a positive second coordinate. -/
private theorem direction_pos (a b : ℝ) : 0 < (direction !₂[a, 1, b]).1 1 := by
  rw [coe_direction (ne_zero a b)]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (ne_zero a b))) one_pos

/-- The vector is determined by the quotients of the coordinates of its direction. -/
private theorem direction_div (a b : ℝ) :
    (direction !₂[a, 1, b]).1 0 / (direction !₂[a, 1, b]).1 1 = a ∧
      (direction !₂[a, 1, b]).1 2 / (direction !₂[a, 1, b]).1 1 = b := by
  have h := inv_ne_zero (norm_ne_zero_iff.2 (ne_zero a b))
  rw [coe_direction (ne_zero a b)]
  constructor
  · exact (mul_div_mul_left _ _ h).trans (div_one a)
  · exact (mul_div_mul_left _ _ h).trans (div_one b)

/-- Such vectors with the same direction are equal. -/
private theorem direction_eq_iff {a b e : ℝ} :
    direction !₂[a, 1, b] = direction !₂[e, 1, 0] ↔ a = e ∧ b = 0 := by
  constructor
  · intro h
    have h1 := direction_div a b
    rw [h, (direction_div e 0).1, (direction_div e 0).2] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The points of the circle with angles in the open interval from `-π` to `π` are not `-1`. -/
private theorem re_exp_arctan_pos (c : ℝ) :
    0 < 1 + (Circle.exp (2 * Real.arctan c) : ℂ).re := by
  have h := Real.cos_arctan_pos c
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  linarith [sq_pos_of_pos h]

/-- The tangent of half the angle. -/
private theorem im_div_re (c : ℝ) : (Circle.exp (2 * Real.arctan c) : ℂ).im /
    (1 + (Circle.exp (2 * Real.arctan c) : ℂ).re) = c := by
  have h := (Real.cos_arctan_pos c).ne'
  have h1 := Real.tan_arctan c
  rw [Real.tan_eq_sin_div_cos, div_eq_iff h] at h1
  rw [div_eq_iff (re_exp_arctan_pos c).ne', Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_two_mul, Real.sin_two_mul, h1]
  ring

variable {e : ℝ} (he : e * e = 1)

include he in
/-- The map `unball` is a left inverse. -/
private theorem unball_ball (p : EuclideanSpace ℝ (Fin 3)) :
    unball e ((ball e p).1, (ball e p).2.1) = p := by
  have h := direction_div (straight p 0) (e * straight p 1)
  refine Eq.trans (congrArg bent ?_) (bent_straight p)
  ext i
  fin_cases i
  · exact h.1
  · exact (congrArg (e * ·) h.2).trans ((mul_assoc _ _ _).symm.trans (by rw [he, one_mul]; rfl))
  · exact im_div_re _

/-- The ball is smooth. -/
private theorem contMDiff_ball (e : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (ball e) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p => straight p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_straight
  have h1 : ContMDiff (𝓡 3) (𝓡 1) ∞ fun p => Circle.exp (2 * Real.arctan (straight p 2)) :=
    contMDiff_circleExp.comp (contDiff_const.mul (Real.contDiff_arctan.comp (h 2))).contMDiff
  have h2 : ContDiff ℝ ∞ fun p =>
      (!₂[straight p 0, 1, e * straight p 1] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact h 0
    · exact contDiff_const
    · exact contDiff_const.mul (h 1)
  exact (Remodel.diffeomorph productChange _).symm.contMDiff.comp
    (h1.prodMk fun p => (contMDiffAt_direction (ne_zero _ _)).comp p (h2.contMDiff p))

include he in
/-- The ball is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_ball (p : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ball e) p := by
  have hg : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : CircleSphere => unball e (y.1, y.2.1))
      (ball e p) := by
    have h (i : Fin 3) : ContDiff ℝ ∞ fun y : ℂ × EuclideanSpace ℝ (Fin 3) => y.2 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have h1 : ContDiffAt ℝ ∞ (unball e) ((ball e p).1, (ball e p).2.1) := by
      refine contDiff_bent.contDiffAt.comp _ (contDiffAt_euclidean.2 fun i => ?_)
      fin_cases i
      · exact (h 0).contDiffAt.div (h 1).contDiffAt (direction_pos _ _).ne'
      · exact contDiffAt_const.mul ((h 2).contDiffAt.div (h 1).contDiffAt (direction_pos _ _).ne')
      · exact (Complex.imCLM.contDiff.comp contDiff_fst).contDiffAt.div (contDiff_const.add
          (Complex.reCLM.contDiff.comp contDiff_fst)).contDiffAt (re_exp_arctan_pos _).ne'
    exact ContMDiffAt.comp (g := unball e) (ball e p) h1.contMDiffAt
      (contMDiff_coe_fst.prodMk_space contMDiff_coe_snd).contMDiffAt
  have h1 := mfderiv_comp p (hg.mdifferentiableAt (by simp))
    ((contMDiff_ball e).mdifferentiable (by simp) p)
  have h2 : (fun y : CircleSphere => unball e (y.1, y.2.1)) ∘ ball e = id :=
    funext (unball_ball he)
  rw [h2, mfderiv_id] at h1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (ball e) p
  have h3 : Injective L.toLinearMap := LeftInverse.injective
    (g := mfderiv (𝓡 3) (𝓡 3) (fun y : CircleSphere => unball e (y.1, y.2.1)) (ball e p))
    fun v => (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
      h1).symm
  have h4 : Bijective L := ⟨h3, LinearMap.injective_iff_surjective.1 h3⟩
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun q => contMDiff_ball e q) h4

/-- The exchange of the last two coordinates, as a reflection. -/
private def mirror : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Submodule.span ℝ {(!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection

/-- The reflection in coordinates. -/
private theorem mirror_apply (p : EuclideanSpace ℝ (Fin 3)) : mirror p = !₂[p 0, p 2, p 1] := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.inner_apply] <;> ring

/-- Above the picture the two balls are mirror images. -/
private theorem ball_mirror {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 / 2 < p 0) :
    ball 1 (mirror p) = ball (-1) p := by
  have h1 : level (p 0) = 1 := by
    have h2 := level_mul (s := p 0) (.inl rfl) (by nlinarith) (by linarith)
    rwa [one_mul] at h2
  have h2 : straight (mirror p) = !₂[straight p 0, -straight p 1, straight p 2] := by
    rw [mirror_apply]
    ext i
    fin_cases i <;> simp [straight, h1, add_comm]
  rw [ball, h2, ball, one_mul, neg_one_mul]
  rfl

/-- One of the balls is oriented. -/
private theorem exists_isOrientedBall :
    ∃ e : ℝ, e * e = 1 ∧ Skein.IsOrientedBall torusOrientation (ball e) := by
  have hinj {e : ℝ} (he : e * e = 1) : Injective (ball e) := LeftInverse.injective
    (g := fun y : CircleSphere => unball e (y.1, y.2.1)) (unball_ball he)
  have h0 : (-1 : ℝ) * -1 = 1 := by norm_num
  rcases (Orientation.euclidean 3).forall_preservesAt_or_forall_neg torusOrientation (n := ∞)
    (by simp) isPreconnected_univ fun p _ => isLocalDiffeomorphAt_ball (one_mul 1) p with h | h
  · exact ⟨1, one_mul 1, contMDiff_ball 1, fun p => h p trivial, (hinj (one_mul 1)).injOn⟩
  · refine ⟨-1, h0, contMDiff_ball _, fun p => ?_, (hinj h0).injOn⟩
    let q : EuclideanSpace ℝ (Fin 3) := .single 0 1
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun p _ => isLocalDiffeomorphAt_ball h0 p) (x₀ := q) trivial ?_ trivial
    have h3 := (Orientation.preservesAt_neg_neg_iff).2 (h (mirror q) trivial)
    rw [Orientation.neg_neg] at h3
    refine (h3.comp (Orientation.euclidean_reverses_reflection _ (ne_zero _ _) q)
      ((contMDiff_ball 1).mdifferentiable (by simp) _)
      (mirror.contDiff.contMDiff.mdifferentiable one_ne_zero q)).congr_of_eventuallyEq ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.eventually
      (lt_mem_nhds (show 1 / 2 < q 0 by simp [q]; norm_num))] with p hp using ball_mirror hp

/-- A disc in the sphere over the point `1` of the circle. -/
private def disc (w : ℂ) : CircleSphere :=
  (1, direction !₂[w.re, (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2), w.im])

private theorem disc_ne_zero (w : ℂ) :
    (!₂[w.re, (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2), w.im] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
  have h0 : w = 0 := Complex.ext (congrFun (congrArg WithLp.ofLp h) 0)
    (congrFun (congrArg WithLp.ofLp h) 2)
  have h1 : (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  simp [h0] at h1

private theorem contMDiff_disc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ disc := by
  have h : ContDiff ℝ ∞ fun w : ℂ =>
      (!₂[w.re, (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2), w.im] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff
    · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div (contDiff_const.add (contDiff_norm_sq ℝ))
        fun w => by positivity
    · exact Complex.imCLM.contDiff
  exact (Remodel.diffeomorph productChange _).symm.contMDiff.comp (contMDiff_const.prodMk fun w =>
    (contMDiffAt_direction (disc_ne_zero w)).comp w (h.contMDiff w))

private theorem disc_coe {a b : Circle} (hb : (b : ℂ) = Complex.I) : disc a = (1, pillow a b) :=
  Prod.ext rfl (congrArg direction (by
    ext i
    fin_cases i <;> simp [pillowVector, hb, Circle.norm_coe a]))

/-- The boundary of the disc. -/
private theorem disc_exp (t : ℝ) :
    disc (Circle.exp (2 * Real.pi * t)) = torusFold (FlatTorus.proj !₂[0, t, 1 / 4]) := by
  have h (i : Fin 3) := congrFun (FlatTorus.toPiCircle_proj !₂[0, t, 1 / 4]) i
  refine (disc_coe (b := Circle.exp (2 * Real.pi * (1 / 4))) ?_).trans
    (Prod.ext ((h 0).trans (by simp)).symm (congrArg₂ pillow (h 1) (h 2)).symm)
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Circle.coe_exp, Complex.ofReal_div]
  exact Complex.exp_pi_div_two_mul_I

/-- The sphere over the point `1` does not meet the picture `0`. -/
private theorem turnEquation_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (hq : straight q 2 = 0) :
    turnEquation 0 (0, q) ≠ 0 := fun h => by
  have h1 : !₂[q 1, q 2, q 0] ∈ longArcs := h
  have h2 := level_mul_self_nonneg (q 0)
  have h3 := pictureHeight_pos (q 0)
  have h4 : q 1 + level (q 0) * q 2 = 0 := hq
  rcases (mem_longArcs_iff _).1 h1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [show q 2 = q 0 from h5, show q 1 = pictureHeight (q 0) from h6] at h4
    linarith
  · rw [show q 2 = -q 0 from h5, show q 1 = -pictureHeight (q 0) from h6] at h4
    linarith

/-- The disc meets the fibres in the ball. -/
private theorem exists_ball_eq_disc (e : ℝ) {w : ℂ} (hw : torusEquation (disc w) = 0) :
    ∃ q ∈ closedBall 0 1, ball e q = disc w := by
  obtain ⟨i, hi⟩ := (torusEquation_eq_zero_iff _).1 hw
  obtain ⟨a, b, ha, hb, h⟩ : ∃ a b : ℝ, a ^ 2 = 1 ∧ (b = 1 ∨ b = -1) ∧
      corner i = direction !₂[a, b, 0] := by
    fin_cases i
    · exact ⟨1, 1, by simp, by simp, by simp [corner, pillow, pillowVector]⟩
    · exact ⟨-1, 1, by simp, by simp, by simp [corner, pillow, pillowVector]⟩
    · exact ⟨1, -1, by simp, by simp, by simp [corner, pillow, pillowVector]⟩
    · exact ⟨-1, -1, by simp, by simp, by simp [corner, pillow, pillowVector]⟩
  rw [h] at hi
  rcases hb with rfl | rfl
  · have h1 : straight !₂[a * pictureHeight 0, 0, 0] = !₂[a, 0, 0] := by
      ext i
      fin_cases i <;> simp [straight, (pictureHeight_pos 0).ne']
    refine ⟨!₂[a * pictureHeight 0, 0, 0], ?_, ?_⟩
    · have h2 := abs_sq_pictureHeight_sub_le 0 (√3)⁻¹
      rw [pictureHeight_eq_abs (le_abs_self _), sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), abs_le] at h2
      have h3 : ‖(!₂[a * pictureHeight 0, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          pictureHeight 0 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, ha]
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), h3]
      norm_num at h2
      linarith
    · rw [ball, h1]
      exact Prod.ext (by simp [disc]) (Eq.trans (by simp) hi)
  · have h0 : (!₂[a, -1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h =>
      neg_ne_zero.2 one_ne_zero (congrFun (congrArg WithLp.ofLp h) 1)
    have h1 := congrArg Subtype.val hi
    rw [coe_direction h0, show (disc w).2 = direction _ from rfl, coe_direction (disc_ne_zero w)]
      at h1
    have h2 := inv_pos.2 (norm_pos_iff.2 h0)
    have h3 := inv_pos.2 (norm_pos_iff.2 (disc_ne_zero w))
    generalize ‖(!₂[a, -1, 0] : EuclideanSpace ℝ (Fin 3))‖⁻¹ = r at h1 h2
    generalize ‖(!₂[w.re, (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2), w.im] : EuclideanSpace ℝ (Fin 3))‖⁻¹ = s
      at h1 h3
    have e0 : r * a = s * w.re := congrFun (congrArg WithLp.ofLp h1) 0
    have e1 : r * -1 = s * ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) :=
      congrFun (congrArg WithLp.ofLp h1) 1
    have e2 : r * 0 = s * w.im := congrFun (congrArg WithLp.ofLp h1) 2
    have h4 : w.im = 0 := by simpa [h3.ne'] using e2.symm
    have h5 : ‖w‖ ^ 2 = w.re ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, h4]; ring
    set f := (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) with hf
    have h6 : f < 0 := by nlinarith
    have h7 : f ^ 2 = w.re ^ 2 := by
      have h8 : s ^ 2 * f ^ 2 = s ^ 2 * w.re ^ 2 := by
        rw [← mul_pow, ← mul_pow, ← e0, ← e1, mul_pow, mul_pow, ha, neg_one_sq]
      exact mul_left_cancel₀ (pow_ne_zero 2 h3.ne') h8
    rw [h5, ← h7, eq_div_iff (by positivity)] at hf
    have h8 : f * (f ^ 2 + f + 1) < 0 := mul_neg_of_neg_of_pos h6 (by nlinarith [sq_nonneg (f + 1)])
    linarith

/-- **The straight ball.**  There is a ball which shows the picture of a crossing. -/
theorem exists_isTorusBall : ∃ B, IsTorusBall B := by
  obtain ⟨e, he, h⟩ := exists_isOrientedBall
  have h0 (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
      (ball e p).2 = direction !₂[a, 1, 0] ↔ straight p 0 = a ∧ straight p 1 = 0 :=
    direction_eq_iff.trans
      (and_congr_right' (mul_eq_zero_iff_left (left_ne_zero_of_mul_eq_one he)))
  refine ⟨ball e, h, LeftInverse.injective (g := fun y : CircleSphere => unball e (y.1, y.2.1))
    (unball_ball he), fun p => ?_, fun p => ?_, fun p h => ?_, fun p => direction_pos _ _, disc,
    contMDiff_disc, disc_exp, fun w => ⟨fun q _ hq => turnEquation_ne_zero ?_,
      mt (exists_ball_eq_disc e)⟩⟩
  · have h1 : corner 0 = direction !₂[1, 1, 0] := by simp [corner, pillow, pillowVector]
    rw [h1, mem_longArcs_and_pos_iff, h0]
  · have h1 : corner 1 = direction !₂[-1, 1, 0] := by simp [corner, pillow, pillowVector]
    rw [h1, mem_longArcs_and_neg_iff, h0]
  · have h3 := re_exp_arctan_pos (straight p 2)
    rw [show Circle.exp (2 * Real.arctan (straight p 2)) = -1 from h] at h3
    simp at h3
  · have h3 := im_div_re (straight q 2)
    rw [show Circle.exp (2 * Real.arctan (straight q 2)) = 1 from congrArg Prod.fst hq] at h3
    simpa using h3.symm

end FurtherProofs.SkeinTriangle
