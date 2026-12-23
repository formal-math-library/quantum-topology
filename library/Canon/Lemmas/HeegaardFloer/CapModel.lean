/-
Disks between a horizontal line and the unit circle: a Maslov index to which the two corners
contribute.
-/
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# A cap of the unit disk, as a disk in the first symmetric product of the plane

The line of the complex numbers with imaginary part `1 / 2` meets the unit circle at the points
`exp (5πi/6)` and `exp (πi/6)`.  The angle from the line to the circle is `π / 3` at the first
point and `2π / 3` at the second, so in the Maslov index of a disk between the two curves the
corner angles do not cancel, as they do for a disk between the real axis and the circle.

* `HeegaardFloer.PlaneModel.isCornerAngle_cap_left_iff`, `isCornerAngle_cap_right_iff`: the two
  corner angles.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_horizontal_arc_iff`: the Maslov index of a disk
  between a horizontal line and a curve on the unit circle is read off from the increase of the
  argument along the arc on the circle and from the two corner angles.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_cap_iff_one`, `hasMaslovIndex_cap_iff_neg_one`: every
  Whitney disk from the left corner to the right one, between the line and the circle without
  the point `-i`, has Maslov index `1`, and every Whitney disk from the right corner to the left
  one has Maslov index `-1`.
* `HeegaardFloer.PlaneModel.boundaryAngle_sum_cap`: along the boundary of such a disk the
  tangent lines of the two curves turn by `4π / 3` in all, whatever the trivialisation; the two
  corners contribute the remaining `2π / 3`.
* `HeegaardFloer.PlaneModel.capDisk`, `isWhitneyDisk_capDisk`: a Whitney disk from the left
  corner to the right one, which sweeps the cap of the unit disk above the line.
-/

namespace HeegaardFloer

namespace PlaneModel

open scoped Manifold ContDiff Real Topology

open Complex Metric ModelDisk

/-! ### Horizontal lines -/

/-- The tangent vectors of a horizontal line are the real multiples of `1`. -/
theorem isTangentVector_horizontal_iff_exists {c : ℝ} {p τ : ℂ} (hp : p.im = c) :
    IsTangentVector {w : ℂ | w.im = c} p τ ↔ ∃ r : ℝ, τ = r * 1 := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, -, hγ, -, hd⟩
    have h1 : HasDerivAt (fun t => (γ t).im) τ.im 0 := imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have h2 : HasDerivAt (fun t => (γ t).im) 0 0 := by
      have e : (fun t => (γ t).im) = fun _ => c := funext hγ
      rw [e]
      exact hasDerivAt_const 0 c
    have him : τ.im = 0 := h1.unique h2
    exact ⟨τ.re, by apply Complex.ext <;> simp [him]⟩
  · rintro ⟨r, rfl⟩
    refine ⟨fun t => p + t * r, by simp, fun t => ?_, by fun_prop, ?_⟩
    · simp [hp]
    · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (r : ℂ)).const_add p

/-- The Maslov index of a disk between a horizontal line and a curve `B` on the unit circle: if
`θ` is a continuous argument of the disk along the boundary arc on `B`, and the corner angles
at the two ends can only be `Θx` and `Θy`, then the disk has Maslov index `μ` exactly when
`π μ` is the increase of `θ` along the arc plus `Θy - Θx`.  The curve is assumed to have, at each
of its points `p`, the tangent vectors of the circle. -/
theorem hasMaslovIndex_horizontal_arc_iff {c : ℝ} {B : Set ℂ}
    (hB : ∀ p ∈ B, ∀ τ, IsTangentVector B p τ ↔ ∃ r : ℝ, τ = r * (I * p))
    {x y : Fin 1 → ℂ} {Θx Θy : ℝ}
    (hx : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = c})
      (fun _ => B) x Θ ↔ Θ = Θx)
    (hy : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = c})
      (fun _ => B) y Θ ↔ Θ = Θy)
    {u : C(closedBall (0 : ℂ) 1, ℂ)} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t)).im = c)
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      u (circlePt t) ∈ B ∧ u (circlePt t) = Complex.exp (θ t * I)) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = c}) (fun _ => B) x y
        (planeDisk u) μ ↔
      π * μ = θ (3 * π / 2) - θ (π / 2) + (Θy - Θx) := by
  have h1 : (1 : ℂ) ^ 2 = Complex.exp (((0 : ℝ) : ℂ) * I) := by simp
  have hg : ContinuousOn (fun t : ℝ => 2 * θ t + π) (Set.Icc (π / 2) (3 * π / 2)) :=
    (continuousOn_const.mul hθ).add continuousOn_const
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun _ => 1)
      (vβ := fun t => I * Complex.exp (θ t * I)) (gα := fun _ => 0) (gβ := fun t => 2 * θ t + π)
      (Θx := Θx) (Θy := Θy) continuousOn_const hg
      (fun t ht => ⟨fun τ hτ => (isTangentVector_horizontal_iff_exists (hα t ht)).1 hτ, h1⟩)
      (fun t ht => ⟨fun τ hτ => by
        rw [← (hβ t ht).2]
        exact (hB _ (hβ t ht).1 τ).1 hτ, I_mul_exp_sq (θ t)⟩)
      (fun Θ hΘ => (hx Θ).1 hΘ) (fun Θ hΘ => (hy Θ).1 hΘ)
    linarith
  · intro h
    exact hasMaslovIndex_of (vα := fun _ => 1) (vβ := fun t => I * Complex.exp (θ t * I))
      (gα := fun _ => 0) (gβ := fun t => 2 * θ t + π) (Θx := Θx) (Θy := Θy)
      continuousOn_const hg
      (fun t ht => ⟨hα t ht, (isTangentVector_horizontal_iff_exists (hα t ht)).2 ⟨1, by simp⟩,
        h1⟩)
      (fun t ht => ⟨(hβ t ht).1, by
        rw [← (hβ t ht).2]
        exact (hB _ (hβ t ht).1 _).2 ⟨1, by simp⟩, I_mul_exp_sq (θ t)⟩)
      ((hx Θx).2 rfl) ((hy Θy).2 rfl) (by linarith)

/-- The turning of the two boundary arcs of a disk in the model, in any trivialisation: if
along the arcs the tangent lines of the curves are spanned by unit vectors `v t` with
`v t ^ 2 = exp (i g t)`, for continuous functions `g`, then the increases of the two boundary
angles add up to the sum of the increases of the two functions `g`. -/
theorem sub_add_sub_eq_of_isBoundaryAngle {A B : Set ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {ϑα ϑβ : ℝ → ℝ}
    (hΨ : IsTrivialization (planeDisk u) Ψ)
    (hϑα : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (planeDisk u) Ψ (-(π / 2))
      (π / 2) ϑα)
    (hϑβ : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => B) (planeDisk u) Ψ (π / 2)
      (3 * π / 2) ϑβ)
    {vα vβ : ℝ → ℂ} {gα gβ : ℝ → ℝ}
    (hgα : ContinuousOn gα (Set.Icc (-(π / 2)) (π / 2)))
    (hgβ : ContinuousOn gβ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2),
      (∀ τ, IsTangentVector A (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vα t) ∧
        vα t ^ 2 = Complex.exp (gα t * I))
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      (∀ τ, IsTangentVector B (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vβ t) ∧
        vβ t ^ 2 = Complex.exp (gβ t * I)) :
    (ϑα (π / 2) - ϑα (-(π / 2))) + (ϑβ (3 * π / 2) - ϑβ (π / 2)) =
      (gα (π / 2) - gα (-(π / 2))) + (gβ (3 * π / 2) - gβ (π / 2)) := by
  have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have key := sub_add_sub_eq_zero_of_exp_eq (continuousOn_scalar hΨ)
    (fun z hz => scalar_ne_zero hΨ hz) 2 (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (ϑ₁ := fun t => ϑα t - gα t) (ϑ₂ := fun t => ϑβ t - gβ t) (hϑα.1.sub hgα)
    (by rw [e]; exact hϑβ.1.sub hgβ)
    (fun t ht => exp_eq_of_isBoundaryAngle hϑα ht (hα t ht).1 (hα t ht).2)
    (fun t ht => exp_eq_of_isBoundaryAngle hϑβ (by rwa [e] at ht) (hβ t (by rwa [e] at ht)).1
      (hβ t (by rwa [e] at ht)).2)
  rw [e] at key
  linarith

/-! ### The two corners of the cap -/

/-- The left corner of the cap: the point `exp (5πi/6)`, with real part `-√3 / 2` and imaginary
part `1 / 2`. -/
noncomputable def capLeft : ℂ :=
  Complex.exp ((5 * π / 6 : ℝ) * I)

/-- The right corner of the cap: the point `exp (πi/6)`, with real part `√3 / 2` and imaginary
part `1 / 2`. -/
noncomputable def capRight : ℂ :=
  Complex.exp ((π / 6 : ℝ) * I)

/-- The left corner `capLeft` lies on the unit circle. -/
theorem norm_capLeft : ‖capLeft‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The right corner `capRight` lies on the unit circle. -/
theorem norm_capRight : ‖capRight‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The right corner `capRight` has imaginary part `1 / 2`. -/
theorem im_capRight : capRight.im = 1 / 2 := by
  rw [capRight, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_six]

/-- The left corner `capLeft` has imaginary part `1 / 2`. -/
theorem im_capLeft : capLeft.im = 1 / 2 := by
  rw [capLeft, Complex.exp_ofReal_mul_I_im, show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_six]

/-- The right corner `capRight` has real part `cos (π / 6)`. -/
theorem re_capRight : capRight.re = Real.cos (π / 6) := by
  rw [capRight, Complex.exp_ofReal_mul_I_re]

/-- The left corner `capLeft` has real part `-cos (π / 6)`. -/
theorem re_capLeft : capLeft.re = -Real.cos (π / 6) := by
  rw [capLeft, Complex.exp_ofReal_mul_I_re, show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub]

/-- The two corners of the cap are different points. -/
theorem capLeft_ne_capRight : capLeft ≠ capRight := by
  intro h
  have h1 := congrArg Complex.re h
  rw [re_capLeft, re_capRight, Real.cos_pi_div_six] at h1
  have h2 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- The right corner `capRight` lies on the unit circle without the point `-I`. -/
theorem capRight_mem : capRight ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} :=
  ⟨norm_capRight, fun h => by
    have h1 := congrArg Complex.im h
    rw [im_capRight] at h1
    norm_num at h1⟩

/-- The left corner `capLeft` lies on the unit circle without the point `-I`. -/
theorem capLeft_mem : capLeft ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} :=
  ⟨norm_capLeft, fun h => by
    have h1 := congrArg Complex.im h
    rw [im_capLeft] at h1
    norm_num at h1⟩

/-- Multiplication by `i` turns by a right angle. -/
theorem I_mul_exp (θ : ℝ) : I * Complex.exp (θ * I) = Complex.exp ((θ + π / 2 : ℝ) * I) := by
  have h : ((θ + π / 2 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I + θ * I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_div_two_mul_I]

/-- Multiplication by `-i` turns back by a right angle. -/
theorem neg_I_mul_exp (θ : ℝ) :
    -I * Complex.exp (θ * I) = Complex.exp ((θ - π / 2 : ℝ) * I) := by
  have h : Complex.exp ((θ - π / 2 : ℝ) * I) * I = Complex.exp (θ * I) := by
    rw [mul_comm, I_mul_exp, sub_add_cancel]
  rw [← h]
  ring_nf
  rw [I_sq]
  ring

/-- At the right corner of the cap the angle from the line to the circle is `2π / 3`. -/
theorem isCornerAngle_cap_right_iff {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => capRight) Θ ↔ Θ = 2 * π / 3 := by
  have e : I * capRight = Complex.exp ((2 * π / 3 : ℝ) * I) * 1 := by
    rw [capRight, I_mul_exp, mul_one, show π / 6 + π / 2 = 2 * π / 3 by ring]
  have hsin : 0 < Real.sin (2 * π / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [isCornerAngle_iff_of (x := fun _ => capRight) (va := 1) (vb := I * capRight) im_capRight
    (fun τ => isTangentVector_horizontal_iff_exists im_capRight)
    (fun τ => isTangentVector_puncturedCircle_iff capRight_mem τ)
    (by rw [e, mul_one, div_one, Complex.exp_ofReal_mul_I_im]; exact hsin.ne'), e,
    lineAngle_exp_mul one_ne_zero (by positivity) (by linarith [Real.pi_pos])]

/-- At the left corner of the cap the angle from the line to the circle is `π / 3`. -/
theorem isCornerAngle_cap_left_iff {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => capLeft) Θ ↔ Θ = π / 3 := by
  have e : I * capLeft = ((-1 : ℝ) : ℂ) * (Complex.exp ((π / 3 : ℝ) * I) * 1) := by
    rw [capLeft, I_mul_exp, mul_one, show 5 * π / 6 + π / 2 = π / 3 + π by ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hsin : 0 < Real.sin (π / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have him : (Complex.exp ((π / 3 : ℝ) * I) * 1 / 1).im ≠ 0 := by
    rw [mul_one, div_one, Complex.exp_ofReal_mul_I_im]
    exact hsin.ne'
  have e2 := lineAngle_real_mul him one_ne_zero (show (-1 : ℝ) ≠ 0 by norm_num)
  rw [ofReal_one, one_mul] at e2
  rw [isCornerAngle_iff_of (x := fun _ => capLeft) (va := 1) (vb := I * capLeft) im_capLeft
    (fun τ => isTangentVector_horizontal_iff_exists im_capLeft)
    (fun τ => isTangentVector_puncturedCircle_iff capLeft_mem τ)
    (by
      rw [e, div_one, mul_one]
      simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, neg_im]
      rw [Complex.exp_ofReal_mul_I_im]
      exact (neg_neg_of_pos hsin).ne), e, e2,
    lineAngle_exp_mul one_ne_zero (by positivity) (by linarith [Real.pi_pos])]

/-! ### The Maslov index of the disks of the cap -/

/-- On the unit circle without the point `-i`, the number `-i w` lies in the plane slit along
the negative real axis, where the argument is continuous. -/
theorem neg_I_mul_mem_slitPlane {w : ℂ} (hw : w ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) :
    -I * w ∈ slitPlane := by
  obtain ⟨hw1, hw2⟩ := hw
  rw [mem_slitPlane_iff]
  simp only [mul_re, neg_re, I_re, zero_mul, neg_im, I_im, zero_sub, neg_neg, one_mul, mul_im,
    neg_mul, zero_add]
  by_cases hre : w.re = 0
  · left
    have h3 : (w.im - 1) * (w.im + 1) = 0 := by
      have := Complex.sq_norm w
      rw [hw1, normSq_apply, hre] at this
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd (Complex.ext (by simp [hre]) (by simp; linarith)) hw2
  · right
    simpa using hre

/-- A Whitney disk between the line of imaginary part `1 / 2` and the unit circle without the
point `-i` has its ends at the two corners of the cap. -/
theorem eq_capLeft_or_eq_capRight_of_isWhitneyDisk {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} x y u) :
    (x = capLeft ∨ x = capRight) ∧ (y = capLeft ∨ y = capRight) := by
  have key : ∀ p : ℂ, ‖p‖ = 1 → p.im = 1 / 2 → p = capLeft ∨ p = capRight := by
    intro p h1 h2
    have hc : Real.cos (π / 6) ^ 2 = 3 / 4 := by
      rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h3 : (p.re - Real.cos (π / 6)) * (p.re + Real.cos (π / 6)) = 0 := by
      have := Complex.sq_norm p
      rw [h1, normSq_apply, h2] at this
      nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inr (Complex.ext (by rw [re_capRight]; linarith) (by rw [im_capRight, h2]))
    · exact Or.inl (Complex.ext (by rw [re_capLeft]; linarith) (by rw [im_capLeft, h2]))
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hmI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  constructor
  · rw [← h1 ⟨-I, hmI⟩ rfl]
    exact key _ (h4 ⟨-I, hmI⟩ (by simp) (by simp)).1 (h3 ⟨-I, hmI⟩ (by simp) (by simp))
  · rw [← h2 ⟨I, hI⟩ rfl]
    exact key _ (h4 ⟨I, hI⟩ (by simp) (by simp)).1 (h3 ⟨I, hI⟩ (by simp) (by simp))

/-- The argument of `-I * capLeft` is `π / 3`. -/
theorem arg_neg_I_mul_capLeft : arg (-I * capLeft) = π / 3 := by
  rw [capLeft, neg_I_mul_exp, show 5 * π / 6 - π / 2 = π / 3 by ring, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

/-- The argument of `-I * capRight` is `-(π / 3)`. -/
theorem arg_neg_I_mul_capRight : arg (-I * capRight) = -(π / 3) := by
  rw [capRight, neg_I_mul_exp, show π / 6 - π / 2 = -(π / 3) by ring, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

/-- Along an arc that a map of the disk sends into the unit circle without the point `-i`, the
argument of `-i u` plus `π / 2` is continuous. -/
theorem continuousOn_arg_neg_I_mul {u : C(closedBall (0 : ℂ) 1, ℂ)} {s : Set ℝ}
    (hmem : ∀ t ∈ s, u (circlePt t) ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) :
    ContinuousOn (fun t => arg (-I * u (circlePt t)) + π / 2) s := by
  refine ContinuousOn.add (fun t ht => ?_) continuousOn_const
  have hc : Continuous fun t => -I * u (circlePt t) :=
    continuous_const.mul (u.continuous.comp continuous_circlePt)
  exact (ContinuousAt.comp (f := fun t => -I * u (circlePt t))
    (continuousAt_arg (neg_I_mul_mem_slitPlane (hmem t ht))) hc.continuousAt).continuousWithinAt

/-- A point `w` of the unit circle is `exp (i θ)` for `θ` the argument of `-i w` plus `π / 2`. -/
theorem eq_exp_arg_neg_I_mul {w : ℂ} (hw : ‖w‖ = 1) :
    w = Complex.exp ((arg (-I * w) + π / 2 : ℝ) * I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (-I * w)
  rw [norm_mul, norm_neg, norm_I, one_mul, hw, ofReal_one, one_mul] at h
  push_cast
  rw [add_mul, Complex.exp_add, h, show (π : ℂ) / 2 * I = π / 2 * I by rfl,
    Complex.exp_pi_div_two_mul_I]
  ring_nf
  simp

/-- Along the boundary of a Whitney disk from the left corner of the cap to the right one, the
tangent lines of the two curves turn by `4π / 3` in all, in any trivialisation: the increases
of the two boundary angles add up to `4π / 3`.  The remaining `2π / 3` of the full turn of a
disk of Maslov index one are contributed by the two corners. -/
theorem boundaryAngle_sum_cap {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} capLeft capRight u)
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {ϑα ϑβ : ℝ → ℝ}
    (hΨ : IsTrivialization (planeDisk u) Ψ)
    (hϑα : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (planeDisk u) Ψ (-(π / 2)) (π / 2) ϑα)
    (hϑβ : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})
      (planeDisk u) Ψ (π / 2) (3 * π / 2) ϑβ) :
    (ϑα (π / 2) - ϑα (-(π / 2))) + (ϑβ (3 * π / 2) - ϑβ (π / 2)) = 4 * π / 3 := by
  have hmem : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      u (circlePt t) ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := fun t ht =>
    hu.2.2.2 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  have hθ := continuousOn_arg_neg_I_mul hmem
  have h1 : (1 : ℂ) ^ 2 = Complex.exp (((0 : ℝ) : ℂ) * I) := by simp
  have key := sub_add_sub_eq_of_isBoundaryAngle hΨ hϑα hϑβ (vα := fun _ => 1)
    (vβ := fun t => I * Complex.exp ((arg (-I * u (circlePt t)) + π / 2 : ℝ) * I))
    (gα := fun _ => 0) (gβ := fun t => 2 * (arg (-I * u (circlePt t)) + π / 2) + π)
    continuousOn_const ((continuousOn_const.mul hθ).add continuousOn_const)
    (fun t ht => ⟨fun τ hτ => (isTangentVector_horizontal_iff_exists
      (hu.2.2.1 (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))).1 hτ, h1⟩)
    (fun t ht => ⟨fun τ hτ => by
      rw [← eq_exp_arg_neg_I_mul (hmem t ht).1]
      exact (isTangentVector_puncturedCircle_iff (hmem t ht) τ).1 hτ, I_mul_exp_sq _⟩)
  rw [key, hu.1 _ coe_circlePt_three_pi_div_two, hu.2.1 _ coe_circlePt_pi_div_two,
    arg_neg_I_mul_capLeft, arg_neg_I_mul_capRight]
  ring

/-- In the model, along the boundary of a Whitney disk from the left corner of the cap to the
right one the increases of the two boundary angles add up to `4π / 3`, in any trivialisation. -/
theorem boundaryAngle_sum_cap_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2}))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}))
      (fun _ => capLeft) (fun _ => capRight) U)
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {ϑα ϑβ : ℝ → ℝ} (hΨ : IsTrivialization U Ψ)
    (hϑα : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2}) U Ψ
      (-(π / 2)) (π / 2) ϑα)
    (hϑβ : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) U Ψ
      (π / 2) (3 * π / 2) ϑβ) :
    (ϑα (π / 2) - ϑα (-(π / 2))) + (ϑβ (3 * π / 2) - ϑβ (π / 2)) = 4 * π / 3 := by
  rw [← planeDisk_eval U] at hU hΨ hϑα hϑβ
  exact boundaryAngle_sum_cap (isWhitneyDisk_planeDisk_iff.1 hU) hΨ hϑα hϑβ

/-- The Maslov index of every Whitney disk from `x` to `y` between the line of imaginary part
`1 / 2` and the unit circle without the point `-i`, when the corner angles at `x` and `y` can
only be `Θx` and `Θy`: the disk has Maslov index `μ` exactly when `π μ` is the difference of the
arguments of `-i x` and `-i y` plus `Θy - Θx`. -/
theorem hasMaslovIndex_cap_iff {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} x y u) {Θx Θy : ℝ}
    (hx : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => x) Θ ↔ Θ = Θx)
    (hy : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => y) Θ ↔ Θ = Θy) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => x) (fun _ => y) (planeDisk u) μ ↔
      π * μ = arg (-I * x) - arg (-I * y) + (Θy - Θx) := by
  have hmem : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      u (circlePt t) ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := fun t ht =>
    hu.2.2.2 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  rw [hasMaslovIndex_horizontal_arc_iff (fun p hp τ => isTangentVector_puncturedCircle_iff hp τ)
    hx hy (continuousOn_arg_neg_I_mul hmem)
    (fun t ht => hu.2.2.1 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
    (fun t ht => ⟨hmem t ht, eq_exp_arg_neg_I_mul (hmem t ht).1⟩)]
  rw [hu.1 _ coe_circlePt_three_pi_div_two, hu.2.1 _ coe_circlePt_pi_div_two]
  constructor <;> intro h <;> linarith

/-- Every Whitney disk from the left corner of the cap to the right one, between the line of
imaginary part `1 / 2` and the unit circle without the point `-i`, has Maslov index one, and no
other Maslov index.  The arc on the circle contributes `2π / 3` and the two corners `π / 3`. -/
theorem hasMaslovIndex_cap_iff_one {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} capLeft capRight u)
    {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => capLeft) (fun _ => capRight)
        (planeDisk u) μ ↔ μ = 1 := by
  rw [hasMaslovIndex_cap_iff hu (fun Θ => isCornerAngle_cap_left_iff)
    (fun Θ => isCornerAngle_cap_right_iff), arg_neg_I_mul_capLeft, arg_neg_I_mul_capRight]
  constructor
  · intro h
    have h3 : π * ((μ : ℝ) - 1) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    exact_mod_cast sub_eq_zero.1 h4
  · rintro rfl
    push_cast
    ring

/-- Every Whitney disk from the right corner of the cap to the left one, between the line of
imaginary part `1 / 2` and the unit circle without the point `-i`, has Maslov index minus one,
and no other Maslov index. -/
theorem hasMaslovIndex_cap_iff_neg_one {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} capRight capLeft u)
    {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => capRight) (fun _ => capLeft)
        (planeDisk u) μ ↔ μ = -1 := by
  rw [hasMaslovIndex_cap_iff hu (fun Θ => isCornerAngle_cap_right_iff)
    (fun Θ => isCornerAngle_cap_left_iff), arg_neg_I_mul_capLeft, arg_neg_I_mul_capRight]
  constructor
  · intro h
    have h3 : π * ((μ : ℝ) + 1) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    have h5 : (μ : ℝ) = -1 := by linarith
    exact_mod_cast h5
  · rintro rfl
    push_cast
    ring

/-- In the model, every Whitney disk from the left corner of the cap to the right one has Maslov
index one, and no other Maslov index. -/
theorem hasMaslovIndex_cap_iff_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2}))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}))
      (fun _ => capLeft) (fun _ => capRight) U) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => capLeft) (fun _ => capRight) U μ ↔
      μ = 1 := by
  rw [← planeDisk_eval U] at hU ⊢
  exact hasMaslovIndex_cap_iff_one (isWhitneyDisk_planeDisk_iff.1 hU)

/-- In the model, every Whitney disk from the right corner of the cap to the left one has Maslov
index minus one, and no other Maslov index. -/
theorem hasMaslovIndex_cap_iff_neg_one_of_isWhitneyDisk
    {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2}))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}))
      (fun _ => capRight) (fun _ => capLeft) U) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => capRight) (fun _ => capLeft) U μ ↔
      μ = -1 := by
  rw [← planeDisk_eval U] at hU ⊢
  exact hasMaslovIndex_cap_iff_neg_one (isWhitneyDisk_planeDisk_iff.1 hU)

/-! ### A disk that sweeps the cap -/

/-- The function that is `-1` up to `-1 / 2`, then `2 s` up to `1 / 2`, then `1`. -/
noncomputable def capClamp (s : ℝ) : ℝ :=
  max (-1) (min 1 (2 * s))

/-- The function `capClamp` takes the value `1` at every `s` with `1 / 2 ≤ s`. -/
theorem capClamp_of_ge {s : ℝ} (h : 1 / 2 ≤ s) : capClamp s = 1 := by
  rw [capClamp, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The function `capClamp` takes the value `-1` at every `s` with `s ≤ -(1 / 2)`. -/
theorem capClamp_of_le {s : ℝ} (h : s ≤ -(1 / 2)) : capClamp s = -1 := by
  rw [capClamp, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The values of the function `capClamp` are at least `-1`. -/
theorem neg_one_le_capClamp (s : ℝ) : -1 ≤ capClamp s :=
  le_max_left _ _

/-- The values of the function `capClamp` are at most `1`. -/
theorem capClamp_le_one (s : ℝ) : capClamp s ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

/-- The point of the chord of the cap at the height `s` of the disk: it runs from the left
corner to the right one as `s` runs from `-1 / 2` to `1 / 2`. -/
noncomputable def capLine (s : ℝ) : ℂ :=
  (Real.cos (π / 6) * capClamp s : ℝ) + I / 2

/-- The point of the arc of the cap at the height `s` of the disk: it runs from the left corner
to the right one, through `i`, as `s` runs from `-1 / 2` to `1 / 2`. -/
noncomputable def capArc (s : ℝ) : ℂ :=
  Complex.exp ((π / 2 - π / 3 * capClamp s : ℝ) * I)

/-- Every point `capLine s` of the chord of the cap has imaginary part `1 / 2`. -/
theorem im_capLine (s : ℝ) : (capLine s).im = 1 / 2 := by
  simp [capLine]

/-- Every point `capArc s` of the arc of the cap lies on the unit circle. -/
theorem norm_capArc (s : ℝ) : ‖capArc s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Every point `capArc s` of the arc of the cap has positive imaginary part. -/
theorem im_capArc_pos (s : ℝ) : 0 < (capArc s).im := by
  rw [capArc, Complex.exp_ofReal_mul_I_im]
  have h1 := neg_one_le_capClamp s
  have h2 := capClamp_le_one s
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- For `1 / 2 ≤ s` the point `capArc s` is the right corner `capRight`. -/
theorem capArc_of_ge {s : ℝ} (h : 1 / 2 ≤ s) : capArc s = capRight := by
  rw [capArc, capClamp_of_ge h, capRight, show π / 2 - π / 3 * 1 = π / 6 by ring]

/-- For `s ≤ -(1 / 2)` the point `capArc s` is the left corner `capLeft`. -/
theorem capArc_of_le {s : ℝ} (h : s ≤ -(1 / 2)) : capArc s = capLeft := by
  rw [capArc, capClamp_of_le h, capLeft, show π / 2 - π / 3 * -1 = 5 * π / 6 by ring]

/-- For `1 / 2 ≤ s` the point `capLine s` is the right corner `capRight`. -/
theorem capLine_of_ge {s : ℝ} (h : 1 / 2 ≤ s) : capLine s = capRight := by
  apply Complex.ext
  · rw [re_capRight, capLine, capClamp_of_ge h]
    simp
  · rw [im_capLine, im_capRight]

/-- For `s ≤ -(1 / 2)` the point `capLine s` is the left corner `capLeft`. -/
theorem capLine_of_le {s : ℝ} (h : s ≤ -(1 / 2)) : capLine s = capLeft := by
  apply Complex.ext
  · rw [re_capLeft, capLine, capClamp_of_le h]
    simp
  · rw [im_capLine, im_capLeft]

/-- A disk that sweeps the cap of the unit disk above the line of imaginary part `1 / 2`: the
horizontal chords of the disk near the real axis are carried to paths from the arc of the cap
to its chord, and the disk is constant on the two caps `1 / 2 ≤ |Im z|`. -/
noncomputable def capDisk : C(closedBall (0 : ℂ) 1, ℂ) where
  toFun z := capArc (z : ℂ).im +
    ((max 0 (min 1 ((z : ℂ).re + 1 / 2)) : ℝ) : ℂ) * (capLine (z : ℂ).im - capArc (z : ℂ).im)
  continuous_toFun := by
    unfold capArc capLine capClamp
    fun_prop

/-- The value of `capDisk` at `z` is the point with the parameter `max 0 (min 1 (z.re + 1 / 2))` on
the segment from `capArc z.im` to `capLine z.im`. -/
theorem capDisk_apply (z : closedBall (0 : ℂ) 1) :
    capDisk z = capArc (z : ℂ).im +
      ((max 0 (min 1 ((z : ℂ).re + 1 / 2)) : ℝ) : ℂ) *
        (capLine (z : ℂ).im - capArc (z : ℂ).im) :=
  rfl

/-- At a point of the unit circle whose real part is less than `1 / 2` in absolute value, the
chord and the arc of the cap give the same point. -/
theorem capLine_eq_capArc {z : ℂ} (hz : ‖z‖ = 1) (h : z.re ^ 2 < 1 / 4) :
    capLine z.im = capArc z.im := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this
    linarith
  rcases le_or_gt (1 / 2) z.im with h2 | h2
  · rw [capLine_of_ge h2, capArc_of_ge h2]
  · have h3 : z.im ≤ -(1 / 2) := by
      by_contra h4
      rw [not_le] at h4
      nlinarith
    rw [capLine_of_le h3, capArc_of_le h3]

/-- On the boundary arc of non-negative real part the disk runs along the chord of the cap. -/
theorem capDisk_eq_capLine (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1)
    (hre : 0 ≤ (z : ℂ).re) : capDisk z = capLine (z : ℂ).im := by
  rw [capDisk_apply]
  rcases le_or_gt (1 / 2) (z : ℂ).re with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    push_cast
    ring
  · rw [capLine_eq_capArc hz (by nlinarith)]
    ring

/-- On the boundary arc of non-positive real part the disk runs along the arc of the cap. -/
theorem capDisk_eq_capArc (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1)
    (hre : (z : ℂ).re ≤ 0) : capDisk z = capArc (z : ℂ).im := by
  rw [capDisk_apply]
  rcases le_or_gt (z : ℂ).re (-(1 / 2)) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    push_cast
    ring
  · rw [capLine_eq_capArc hz (by nlinarith)]
    ring

/-- The disk that sweeps the cap is a Whitney disk from the left corner to the right one,
between the line of imaginary part `1 / 2` and the unit circle without the point `-i`. -/
theorem isWhitneyDisk_capDisk :
    IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} capLeft capRight capDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · rw [capDisk_eq_capArc z (by rw [hz]; simp) (by rw [hz]; simp), hz]
    exact capArc_of_le (by simp; norm_num)
  · rw [capDisk_eq_capLine z (by rw [hz]; simp) (by rw [hz]; simp), hz]
    exact capLine_of_ge (by simp; norm_num)
  · rw [capDisk_eq_capLine z hz hre]
    exact im_capLine _
  · rw [capDisk_eq_capArc z hz hre]
    refine ⟨norm_capArc _, fun h => ?_⟩
    have h1 := im_capArc_pos (z : ℂ).im
    rw [h] at h1
    simp at h1
    linarith

/-- In the model, the disk that sweeps the cap is a Whitney disk of Maslov index one from the
left corner to the right one. -/
theorem hasMaslovIndex_capDisk :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => capLeft) (fun _ => capRight)
      (planeDisk capDisk) 1 :=
  (hasMaslovIndex_cap_iff_one isWhitneyDisk_capDisk).2 rfl

end PlaneModel

end HeegaardFloer
