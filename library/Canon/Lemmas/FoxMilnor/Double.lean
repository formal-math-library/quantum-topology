/-
The fold of a sphere onto a ball, and the double of a subset of the ball.
-/
import Canon.Lemmas.TopManifold.SphereChart

/-!
# Folding a sphere onto a ball

The unit sphere `Sⁿ` of `ℝⁿ⁺¹` is the double of the closed unit ball `Bⁿ` of `ℝⁿ`: forgetting the
coordinate of index `0` folds the sphere onto the ball, the two closed hemispheres `x₀ ≥ 0` and
`x₀ ≤ 0` being mapped homeomorphically, and the reflection `x₀ ↦ -x₀` exchanges them.  The
preimage of a subset `D` of the ball is its *double*, the union of the two copies of `D` in the
hemispheres, glued along the part of `D` on the boundary sphere.

## Main definitions

* `FoxMilnor.fold n`: the fold map `Sⁿ → Bⁿ`.
* `FoxMilnor.reflect n`: the reflection of `Sⁿ` in the equator `x₀ = 0`.
* `FoxMilnor.upper n`, `FoxMilnor.lower n`: the sections of the fold map over the two closed
  hemispheres.
* `FoxMilnor.equator n`: the inclusion of `Sⁿ⁻¹` as the equator.
* `FoxMilnor.double n D`: the double of a subset `D` of the ball.
-/

open Metric Set TopManifold

namespace FoxMilnor

variable {n : ℕ}

/-- The vector of `ℝⁿ⁺¹` with coordinate `a` at index `0` and later coordinates those of `z`. -/
noncomputable def cons (n : ℕ) (a : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons a z.ofLp : Fin (n + 1) → ℝ)

/-- The coordinate of index `0` of `cons n a z` is `a`. -/
@[simp]
theorem cons_zero (a : ℝ) (z : EuclideanSpace ℝ (Fin n)) : cons n a z 0 = a :=
  rfl

/-- The later coordinates of `cons n a z` are those of `z`. -/
@[simp]
theorem cons_succ (a : ℝ) (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) : cons n a z j.succ = z j :=
  rfl

/-- Forgetting the coordinate of index `0` of `cons n a z` gives `z` back. -/
@[simp]
theorem dropZero_cons (a : ℝ) (z : EuclideanSpace ℝ (Fin n)) : dropZero n (cons n a z) = z :=
  rfl

/-- A vector is recovered from its coordinate of index `0` and its later coordinates. -/
@[simp]
theorem cons_dropZero (y : EuclideanSpace ℝ (Fin (n + 1))) : cons n (y 0) (dropZero n y) = y := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · rfl

/-- The map `(a, z) ↦ cons n a z` is continuous. -/
theorem continuous_cons : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => cons n p.1 p.2 := by
  unfold cons
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · exact continuous_fst
  · exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd

/-- The square of the norm of `cons n a z` is `a² + ‖z‖²`. -/
theorem norm_cons_sq (a : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖cons n a z‖ ^ 2 = a ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp

/-- The square of the norm of a vector of `ℝⁿ⁺¹` is the square of its coordinate of index `0`
plus the square of the norm of the vector of its later coordinates. -/
theorem norm_sq_eq_zero_sq_add (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖y‖ ^ 2 = y 0 ^ 2 + ‖dropZero n y‖ ^ 2 := by
  conv_lhs => rw [← cons_dropZero y]
  exact norm_cons_sq _ _

/-- Forgetting a coordinate does not increase the norm. -/
theorem norm_dropZero_le (y : EuclideanSpace ℝ (Fin (n + 1))) : ‖dropZero n y‖ ≤ ‖y‖ := by
  have h := norm_sq_eq_zero_sq_add y
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg (y 0)])

/-- The fold map from the unit sphere of `ℝⁿ⁺¹` onto the closed unit ball of `ℝⁿ`: it forgets the
coordinate of index `0`. -/
noncomputable def fold (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨dropZero n x, by
    rw [mem_closedBall_zero_iff]
    exact (norm_dropZero_le _).trans (le_of_eq (norm_eq_of_mem_sphere x))⟩

/-- The fold map forgets the coordinate of index `0`. -/
@[simp]
theorem coe_fold (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (fold n x : EuclideanSpace ℝ (Fin n)) = dropZero n x :=
  rfl

/-- The fold map is continuous. -/
theorem continuous_fold : Continuous (fold n) :=
  (continuous_dropZero.comp continuous_subtype_val).subtype_mk _

/-- On the unit sphere, the squares of the coordinate of index `0` and of the norm of the image
under the fold map add up to `1`. -/
theorem zero_sq_add_norm_fold_sq (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (x : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 + ‖(fold n x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      1 := by
  rw [coe_fold, ← norm_sq_eq_zero_sq_add, norm_eq_of_mem_sphere x, one_pow]

/-- The fold map sends exactly the equator `x₀ = 0` to the boundary sphere of the ball. -/
theorem norm_fold_eq_one_iff (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖(fold n x : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by
  have h := zero_sq_add_norm_fold_sq x
  constructor
  · intro h1
    rw [h1] at h
    have : (x : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · intro h0
    rw [h0] at h
    have h2 : ‖(fold n x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- A point of the unit sphere of `ℝⁿ⁺¹` from a coordinate `a` of index `0` and a vector `z` of
later coordinates with `a² + ‖z‖² = 1`. -/
noncomputable def sphereCons (n : ℕ) (a : ℝ) (z : EuclideanSpace ℝ (Fin n))
    (h : a ^ 2 + ‖z‖ ^ 2 = 1) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨cons n a z, by
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((norm_cons_sq a z).trans h)⟩

/-- The reflection of the unit sphere of `ℝⁿ⁺¹` in the equator `x₀ = 0`: it changes the sign of
the coordinate of index `0`. -/
noncomputable def reflectFun (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  sphereCons n (-(x : EuclideanSpace ℝ (Fin (n + 1))) 0) (dropZero n x) (by
    rw [neg_sq]
    exact zero_sq_add_norm_fold_sq x)

/-- The coordinate of index `0` of the reflected point. -/
@[simp]
theorem reflectFun_zero (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (reflectFun n x : EuclideanSpace ℝ (Fin (n + 1))) 0
      = -(x : EuclideanSpace ℝ (Fin (n + 1))) 0 :=
  rfl

/-- The later coordinates of the reflected point. -/
@[simp]
theorem dropZero_reflectFun (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    dropZero n (reflectFun n x : EuclideanSpace ℝ (Fin (n + 1))) = dropZero n x :=
  rfl

/-- The reflection is an involution. -/
@[simp]
theorem reflectFun_reflectFun (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    reflectFun n (reflectFun n x) = x := by
  apply Subtype.ext
  change cons n (-(-(x : EuclideanSpace ℝ (Fin (n + 1))) 0)) (dropZero n x) = x
  rw [neg_neg, cons_dropZero]

/-- The reflection is continuous. -/
theorem continuous_reflectFun : Continuous (reflectFun n) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_cons.comp
    ((((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val).neg.prodMk
      (continuous_dropZero.comp continuous_subtype_val))

/-- The reflection of the unit sphere of `ℝⁿ⁺¹` in the equator `x₀ = 0`, as a homeomorphism. -/
noncomputable def reflect (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun := reflectFun n
  invFun := reflectFun n
  left_inv := reflectFun_reflectFun
  right_inv := reflectFun_reflectFun
  continuous_toFun := continuous_reflectFun
  continuous_invFun := continuous_reflectFun

/-- The reflection changes the sign of the coordinate of index `0`. -/
@[simp]
theorem reflect_zero (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (reflect n x : EuclideanSpace ℝ (Fin (n + 1))) 0 = -(x : EuclideanSpace ℝ (Fin (n + 1))) 0 :=
  rfl

/-- The reflection is an involution. -/
@[simp]
theorem reflect_reflect (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    reflect n (reflect n x) = x :=
  reflectFun_reflectFun x

/-- The reflection is its own inverse. -/
@[simp]
theorem reflect_symm : (reflect n).symm = reflect n :=
  rfl

/-- The fold map is invariant under the reflection. -/
@[simp]
theorem fold_reflect (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    fold n (reflect n x) = fold n x :=
  rfl

/-- Two points of the sphere have the same image under the fold map exactly when they are equal
or exchanged by the reflection. -/
theorem fold_eq_fold_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    fold n x = fold n y ↔ x = y ∨ x = reflect n y := by
  constructor
  · intro h
    have hd : dropZero n (x : EuclideanSpace ℝ (Fin (n + 1))) = dropZero n y :=
      congrArg Subtype.val h
    have hx := zero_sq_add_norm_fold_sq x
    have hy := zero_sq_add_norm_fold_sq y
    rw [coe_fold] at hx hy
    rw [hd] at hx
    have hsq : (x : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2
        = (y : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h0 | h0
    · left
      apply Subtype.ext
      rw [← cons_dropZero (x : EuclideanSpace ℝ (Fin (n + 1))), h0, hd, cons_dropZero]
    · right
      apply Subtype.ext
      rw [← cons_dropZero (x : EuclideanSpace ℝ (Fin (n + 1))), h0, hd]
      rfl
  · rintro (rfl | rfl)
    · rfl
    · exact fold_reflect y

/-- The fixed points of the reflection are the points of the equator `x₀ = 0`. -/
theorem reflect_eq_self_iff (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    reflect n x = x ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (y : EuclideanSpace ℝ (Fin (n + 1))) 0) h
    simp only [reflect_zero] at h0
    linarith
  · intro h
    apply Subtype.ext
    change cons n (-(x : EuclideanSpace ℝ (Fin (n + 1))) 0) (dropZero n x) = x
    rw [h, neg_zero, ← h, cons_dropZero]

/-- For a point `y` of the closed unit ball, `√(1 - ‖y‖²)² + ‖y‖² = 1`. -/
theorem sqrt_sq_add_norm_sq (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    √(1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ 2 + ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
  have h : 0 ≤ 1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin n))]
  rw [Real.sq_sqrt h]
  ring

/-- The section of the fold map over the closed hemisphere `x₀ ≥ 0`: a point `y` of the ball goes
to the point of the sphere over it with coordinate `√(1 - ‖y‖²)` of index `0`. -/
noncomputable def upper (n : ℕ) (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  sphereCons n (√(1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) y (sqrt_sq_add_norm_sq y)

/-- The section of the fold map over the closed hemisphere `x₀ ≤ 0`. -/
noncomputable def lower (n : ℕ) (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  reflect n (upper n y)

/-- The coordinate of index `0` of a point of the upper hemisphere. -/
@[simp]
theorem upper_zero (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (upper n y : EuclideanSpace ℝ (Fin (n + 1))) 0 = √(1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
  rfl

/-- The coordinate of index `0` of a point of the lower hemisphere. -/
@[simp]
theorem lower_zero (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (lower n y : EuclideanSpace ℝ (Fin (n + 1))) 0
      = -√(1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
  rfl

/-- `upper n` is a section of the fold map. -/
@[simp]
theorem fold_upper (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : fold n (upper n y) = y :=
  Subtype.ext rfl

/-- `lower n` is a section of the fold map. -/
@[simp]
theorem fold_lower (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : fold n (lower n y) = y :=
  Subtype.ext rfl

/-- The reflection exchanges the two sections. -/
@[simp]
theorem reflect_upper (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    reflect n (upper n y) = lower n y :=
  rfl

/-- The reflection exchanges the two sections. -/
@[simp]
theorem reflect_lower (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    reflect n (lower n y) = upper n y :=
  reflect_reflect _

/-- A point of the closed hemisphere `x₀ ≥ 0` is the upper point over its image under the fold
map. -/
theorem upper_fold {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : 0 ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) 0) : upper n (fold n x) = x := by
  apply Subtype.ext
  change cons n (√(1 - ‖(fold n x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) (dropZero n x) = x
  have h := zero_sq_add_norm_fold_sq x
  have h' : 1 - ‖(fold n x : EuclideanSpace ℝ (Fin n))‖ ^ 2
      = (x : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 := by linarith
  rw [h', Real.sqrt_sq hx, cons_dropZero]

/-- A point of the closed hemisphere `x₀ ≤ 0` is the lower point over its image under the fold
map. -/
theorem lower_fold {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) 0 ≤ 0) : lower n (fold n x) = x := by
  have h : upper n (fold n (reflect n x)) = reflect n x :=
    upper_fold (by rw [reflect_zero]; linarith)
  rw [fold_reflect] at h
  rw [lower, h, reflect_reflect]

/-- The upper section is continuous. -/
theorem continuous_upper : Continuous (upper n) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_cons.comp (Continuous.prodMk ?_ continuous_subtype_val)
  exact Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2))

/-- The lower section is continuous. -/
theorem continuous_lower : Continuous (lower n) :=
  (reflect n).continuous.comp continuous_upper

/-- The two sections agree exactly on the boundary sphere of the ball. -/
theorem upper_eq_lower_iff (y z : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    upper n y = lower n z ↔ y = z ∧ ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  constructor
  · intro h
    have hyz : y = z := by
      have := congrArg (fold n) h
      rwa [fold_upper, fold_lower] at this
    subst hyz
    refine ⟨rfl, ?_⟩
    have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (x : EuclideanSpace ℝ (Fin (n + 1))) 0) h
    simp only [upper_zero, lower_zero] at h0
    have hs : √(1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) = 0 := by linarith
    have hu : (upper n y : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := hs
    have := (norm_fold_eq_one_iff (upper n y)).2 hu
    rwa [fold_upper] at this
  · rintro ⟨rfl, hy⟩
    have hu : (upper n y : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by
      apply (norm_fold_eq_one_iff (upper n y)).1
      rwa [fold_upper]
    exact ((reflect_eq_self_iff (upper n y)).2 hu).symm

/-- The inclusion of the unit sphere of `ℝⁿ` as the equator `x₀ = 0` of the unit sphere of
`ℝⁿ⁺¹`. -/
noncomputable def equator (n : ℕ) (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  sphereCons n 0 y (by rw [norm_eq_of_mem_sphere y]; norm_num)

/-- The coordinate of index `0` of a point of the equator vanishes. -/
@[simp]
theorem equator_zero (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (equator n y : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 :=
  rfl

/-- The fold map sends a point of the equator to the corresponding point of the boundary sphere
of the ball. -/
@[simp]
theorem coe_fold_equator (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (fold n (equator n y) : EuclideanSpace ℝ (Fin n)) = y :=
  rfl

/-- The reflection fixes the equator. -/
@[simp]
theorem reflect_equator (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    reflect n (equator n y) = equator n y :=
  (reflect_eq_self_iff _).2 rfl

/-- The inclusion of the equator is continuous. -/
theorem continuous_equator : Continuous (equator n) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_cons.comp (continuous_const.prodMk continuous_subtype_val)

/-- The double of a subset `D` of the closed unit ball of `ℝⁿ` in the unit sphere of `ℝⁿ⁺¹`: the
points of the sphere that the fold map sends into `D`. -/
def double (n : ℕ) (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  fold n ⁻¹' D

/-- A point lies in the double of `D` exactly when the fold map sends it into `D`. -/
@[simp]
theorem mem_double {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} : x ∈ double n D ↔ fold n x ∈ D :=
  Iff.rfl

/-- The double of a closed set is closed. -/
theorem isClosed_double {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) : IsClosed (double n D) :=
  hD.preimage continuous_fold

/-- The double is invariant under the reflection. -/
@[simp]
theorem reflect_mem_double {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    reflect n x ∈ double n D ↔ x ∈ double n D :=
  Iff.rfl

/-- On the boundary sphere of the ball, the upper section is the inclusion of the equator. -/
theorem upper_eq_equator (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1) :
    upper n y = equator n ⟨y, mem_sphere_zero_iff_norm.2 hy⟩ := by
  apply Subtype.ext
  change cons n (√(1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) y = cons n 0 y
  rw [hy]
  norm_num

/-- A point of the equator lies in the double of `D` exactly when the corresponding point of the
boundary sphere of the ball lies in `D`. -/
theorem equator_mem_double {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    equator n y ∈ double n D ↔
      (⟨y, mem_closedBall_zero_iff.2 (le_of_eq (norm_eq_of_mem_sphere y))⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∈ D :=
  Iff.rfl

end FoxMilnor
