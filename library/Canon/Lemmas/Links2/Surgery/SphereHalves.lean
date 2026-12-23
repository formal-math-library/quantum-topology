/-
The sphere cut along its equator: the maps that identify each open half with a sphere minus a point.
-/
import Canon.Manifold.Surgery
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The two halves of a sphere

The unit sphere `Sᵏ⁺¹` is cut along its equator `Sᵏ`, the points whose first coordinate is zero, and
each side is closed with a disc.  The result is two spheres.  This file holds the maps that show it:

* `double`: the map of a sphere to itself that doubles the angle from the pole.  It carries each
  open half diffeomorphically onto the sphere without the opposite of the pole;
* `band`: the neighbourhood `Sᵏ × ℝ` of the equator;
* `cap`: the inverse of stereographic projection, which is the disc that closes a half;
* `exists_surgery`: these maps are the parts of a surgery along the framed equator.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace Published2.Surgery.SphereHalves

/-- A smooth map into a sphere with a differentiable left inverse near a point, up to a map with
injective differential, is a local diffeomorphism at that point when the dimensions agree. -/
theorem isLocalDiffeomorphAt_of_comp_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X] [J.Boundaryless]
    (hn : finrank ℝ F = n) {f : X → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt J (𝓡 n) ∞ f y) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {L : EuclideanSpace ℝ (Fin (n + 1)) → Y} (hL : DifferentiableAt ℝ L (f x))
    {φ : X → Y} (hφ : Function.Injective (mfderiv J 𝓘(ℝ, Y) φ x))
    (h : (fun y => L (f y)) =ᶠ[𝓝 x] φ) : IsLocalDiffeomorphAt J (𝓡 n) ∞ f x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' x) hf ?_
  have hd : MDifferentiableAt J (𝓡 n) f x := hf.self_of_nhds.mdifferentiableAt (by simp)
  let c : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)) :=
    Subtype.val
  have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) c (f x) :=
    (contMDiff_coe_sphere (n := n) (m := 1)).mdifferentiable (by simp) _
  have hinj : Function.Injective (mfderiv J (𝓡 n) f x) := by
    rw [← h.mfderiv_eq] at hφ
    have h1 : (fun y => L (f y)) = L ∘ (c ∘ f) := rfl
    rw [h1, mfderiv_comp x (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) hL.mdifferentiableAt
      (hc.comp x hd), mfderiv_comp x hc hd] at hφ
    exact Function.Injective.of_comp (Function.Injective.of_comp hφ)
  let A : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (mfderiv J (𝓡 n) f x).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A)
    (hn.trans finrank_euclideanSpace_fin.symm)).1 hinj⟩

/-- An injective local diffeomorphism on an open set has a smooth inverse on its image, which is
again a local diffeomorphism. -/
theorem exists_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [Nonempty P]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {i : P → N} {U : Set P}
    (hU : IsOpen U) (hi : IsLocalDiffeomorphOn I I ∞ i U) (hinj : InjOn i U) :
    ∃ σ : N → P, (∀ y ∈ U, σ (i y) = y) ∧
      ∀ y ∈ U, IsLocalDiffeomorphAt I I ∞ σ (i y) := by
  classical
  refine ⟨Function.invFunOn i U, fun y hy => hinj.leftInvOn_invFunOn hy, fun y hy => ?_⟩
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (hi ⟨y, hy⟩) ?_
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((Diffeomorph.refl I P ∞).isLocalDiffeomorph y) ?_
  filter_upwards [hU.mem_nhds hy] with z hz
  exact (hinj.leftInvOn_invFunOn hz).symm

/-! ### Coordinates -/

variable {k : ℕ}

/-- The vector `(0, x)`. -/
def up (k : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.cons 0 x)
      map_add' := fun x y => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c x => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp }

/-- The vector `x` for a vector `(t, x)`. -/
def down (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.tail x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The first unit vector. -/
def pole (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1

/-- The first coordinate of `(0, x)`. -/
@[simp] theorem up_zero (x : EuclideanSpace ℝ (Fin k)) : up k x 0 = 0 := rfl

/-- The other coordinates of `(0, x)`. -/
@[simp] theorem up_succ (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) : up k x i.succ = x i := rfl

/-- The coordinates of `x` for the vector `(t, x)`. -/
@[simp] theorem down_apply (x : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin k) :
    down k x i = x i.succ := rfl

/-- The first coordinate of the first unit vector. -/
@[simp] theorem pole_zero : pole k 0 = 1 := by simp [pole]

/-- The other coordinates of the first unit vector. -/
@[simp] theorem pole_succ (i : Fin k) : pole k i.succ = 0 := by simp [pole]

/-- The square of the norm of `(t, x)`. -/
theorem norm_sq_eq (y : EuclideanSpace ℝ (Fin (k + 1))) : ‖y‖ ^ 2 = y 0 ^ 2 + ‖down k y‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

/-- The unit sphere of `ℝᵏ⁺¹`. -/
abbrev Sph (k : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The point `(2 t² - 1, 2 t x)` for a point `(t, x)` of the sphere: it has twice the angle from
the pole. -/
def double (p : Sph k) : Sph k :=
  ⟨(2 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0) • (p : EuclideanSpace ℝ (Fin (k + 1))) - pole k, by
    have hp : ‖(p : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere, one_pow]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
    rw [norm_sq_eq] at hp
    have hd : down k ((2 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0) •
        (p : EuclideanSpace ℝ (Fin (k + 1))) - pole k) =
        (2 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0) •
          down k (p : EuclideanSpace ℝ (Fin (k + 1))) := by
      ext i
      simp
    rw [hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pole_zero]
    linear_combination (4 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0 ^ 2) * hp⟩

/-- The inverse of stereographic projection from the pole. -/
def cap (w : EuclideanSpace ℝ (Fin k)) : Sph k :=
  ⟨(1 + ‖w‖ ^ 2)⁻¹ • ((2 : ℝ) • up k w + (‖w‖ ^ 2 - 1) • pole k), by
    have h : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have hd : down k ((2 : ℝ) • up k w + (‖w‖ ^ 2 - 1) • pole k) = (2 : ℝ) • w := by
      ext i
      simp
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_eq_one₀ h.ne', ← sq_eq_sq₀ h.le (norm_nonneg _), norm_sq_eq, hd, norm_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pole_zero, up_zero,
      Real.norm_ofNat]
    ring⟩

/-- The band around the equator: the point of the sphere in the direction of `(s, u)`. -/
def band (u : Sph k) (s : ℝ) : Sph (k + 1) :=
  ⟨(√(1 + s ^ 2))⁻¹ • (up (k + 1) (u : EuclideanSpace ℝ (Fin (k + 1))) + s • pole (k + 1)), by
    have h : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hd : down (k + 1) (up (k + 1) (u : EuclideanSpace ℝ (Fin (k + 1))) + s • pole (k + 1)) =
        (u : EuclideanSpace ℝ (Fin (k + 1))) := by
      ext i
      simp
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_eq_one₀ (Real.sqrt_pos.2 h).ne', ← sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
      norm_sq_eq, hd, Real.sq_sqrt h.le, norm_eq_of_mem_sphere]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pole_zero, up_zero]
    ring⟩

/-- Doubling the angle carries the band to the cap around the opposite of the pole. -/
theorem double_band (u : Sph k) (s : ℝ) :
    double (band u s) = cap (s • (u : EuclideanSpace ℝ (Fin (k + 1)))) := by
  have h : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hu : ‖s • (u : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = s ^ 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
  refine Subtype.ext ?_
  ext i
  have hs : (√(1 + s ^ 2))⁻¹ * (√(1 + s ^ 2))⁻¹ = (1 + s ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h.le]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [double, band, cap, hu, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      pole_zero, up_zero, mul_one, zero_add, mul_zero]
    linear_combination (2 * s ^ 2) * hs + mul_inv_cancel₀ h.ne'
  · simp only [double, band, cap, hu, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      pole_zero, up_zero, pole_succ, up_succ, mul_one, zero_add, mul_zero, add_zero, sub_zero]
    linear_combination (2 * s * (u : EuclideanSpace ℝ (Fin (k + 1))) i) * hs

/-- The first coordinate of a point of the band has the sign of its second parameter. -/
theorem band_zero (u : Sph k) (s : ℝ) :
    (band u s : EuclideanSpace ℝ (Fin (k + 2))) 0 = (√(1 + s ^ 2))⁻¹ * s := by
  simp [band]

/-- Doubling the angle is smooth. -/
theorem contMDiff_double : ContMDiff (𝓡 k) (𝓡 k) ∞ (double (k := k)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  refine ContMDiff.codRestrict_sphere (n := k) ?_ _
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 1)) => (2 * y 0) • y - pole k := by
    fun_prop
  exact h.contMDiff.comp contMDiff_coe_sphere

/-- The cap is smooth. -/
theorem contMDiff_cap : ContMDiff (𝓡 k) (𝓡 k) ∞ (cap (k := k)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  refine ContMDiff.codRestrict_sphere (n := k) ?_ _
  have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin k) => ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin k) => (1 + ‖w‖ ^ 2)⁻¹ :=
    (contDiff_const.add h1).inv fun w => by positivity
  have h3 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin k) => (2 : ℝ) • up k w := by fun_prop
  have h4 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin k) => (‖w‖ ^ 2 - 1) • pole k := by
    fun_prop
  exact (h2.smul (h3.add h4)).contMDiff

/-- The direction of `(s, u)`, without the restriction of `u` to the unit sphere. -/
theorem contDiff_band (ε : ℝ) :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 1) =>
      (√(1 + (ε * q.2 0) ^ 2))⁻¹ • (up (k + 1) q.1 + (ε * q.2 0) • pole (k + 1)) := by
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 1) =>
    ε * q.2 0 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 1) =>
    up (k + 1) q.1 + (ε * q.2 0) • pole (k + 1) := by fun_prop
  have h3 : ∀ q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 1),
    0 < 1 + (ε * q.2 0) ^ 2 := fun q => by positivity
  have h4 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 1) =>
      (√(1 + (ε * q.2 0) ^ 2))⁻¹ :=
    ((contDiff_const.add (h1.pow 2)).sqrt fun q => (h3 q).ne').inv fun q =>
      (Real.sqrt_pos.2 (h3 q)).ne'
  exact h4.smul h2

/-- The band is smooth. -/
theorem contMDiff_band (ε : ℝ) :
    ContMDiff ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞
      fun p : Sph k × EuclideanSpace ℝ (Fin 1) => band p.1 (ε * p.2 0) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 2))
  refine ContMDiff.codRestrict_sphere (n := k + 1) ?_ _
  have h : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) ×
      EuclideanSpace ℝ (Fin 1)) ∞ fun p : Sph k × EuclideanSpace ℝ (Fin 1) =>
        ((p.1 : EuclideanSpace ℝ (Fin (k + 1))), p.2) :=
    (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd
  exact (contDiff_band ε).contMDiff.comp h

/-- Doubling the angle of a point off the equator can be undone: the point is the direction of the
double plus the pole, up to sign. -/
theorem sign_smul_double (p : Sph k) (hp : (p : EuclideanSpace ℝ (Fin (k + 1))) 0 ≠ 0) :
    (double p : EuclideanSpace ℝ (Fin (k + 1))) + pole k ≠ 0 ∧
      (SignType.sign ((p : EuclideanSpace ℝ (Fin (k + 1))) 0) : ℝ) •
        ‖(double p : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖⁻¹ •
          ((double p : EuclideanSpace ℝ (Fin (k + 1))) + pole k) = p := by
  have h : (double p : EuclideanSpace ℝ (Fin (k + 1))) + pole k =
      (2 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0) • (p : EuclideanSpace ℝ (Fin (k + 1))) :=
    sub_add_cancel _ _
  have hn : ‖(2 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0) • (p : EuclideanSpace ℝ (Fin (k + 1)))‖ =
      2 * |(p : EuclideanSpace ℝ (Fin (k + 1))) 0| := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
  rw [h]
  refine ⟨fun h0 => hp ?_, ?_⟩
  · rw [h0, norm_zero] at hn
    exact abs_eq_zero.1 (by linarith)
  · rw [hn, smul_smul, smul_smul]
    have ha : |(p : EuclideanSpace ℝ (Fin (k + 1))) 0| ≠ 0 := abs_ne_zero.2 hp
    have h1 : (SignType.sign ((p : EuclideanSpace ℝ (Fin (k + 1))) 0) : ℝ) *
        ((2 * |(p : EuclideanSpace ℝ (Fin (k + 1))) 0|)⁻¹ *
          (2 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0)) = 1 := by
      have h2 := sign_mul_self ((p : EuclideanSpace ℝ (Fin (k + 1))) 0)
      field_simp
      linarith
    rw [mul_assoc, h1, one_smul]

/-- Doubling the angle is a local diffeomorphism off the equator. -/
theorem isLocalDiffeomorphAt_double (p : Sph k) (hp : (p : EuclideanSpace ℝ (Fin (k + 1))) 0 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 k) (𝓡 k) ∞ double p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  let s : ℝ := SignType.sign ((p : EuclideanSpace ℝ (Fin (k + 1))) 0)
  have hL : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) =>
      s • ‖y + pole k‖⁻¹ • (y + pole k)) (double p) := by
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => y + pole k)
      (double p : EuclideanSpace ℝ (Fin (k + 1))) := by fun_prop
    exact (((h1.norm ℝ (sign_smul_double p hp).1).inv
      (norm_ne_zero_iff.2 (sign_smul_double p hp).1)).smul h1).const_smul s
  refine isLocalDiffeomorphAt_of_comp_eq finrank_euclideanSpace_fin
    (Filter.Eventually.of_forall fun y => contMDiff_double y) hL
    (φ := fun q : Sph k => (q : EuclideanSpace ℝ (Fin (k + 1))))
    (injective_mvfderiv_subtypeVal_sphere p) ?_
  have hc : Continuous fun q : Sph k => (q : EuclideanSpace ℝ (Fin (k + 1))) 0 := by fun_prop
  have hs : ∀ᶠ q : Sph k in 𝓝 p, SignType.sign ((q : EuclideanSpace ℝ (Fin (k + 1))) 0) =
      SignType.sign ((p : EuclideanSpace ℝ (Fin (k + 1))) 0) := by
    rcases hp.lt_or_gt with h | h
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q hq
      rw [sign_neg hq, sign_neg h]
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with q hq
      rw [sign_pos hq, sign_pos h]
  filter_upwards [hs, (isOpen_ne_fun hc continuous_const).mem_nhds hp] with q hq hq0
  have := (sign_smul_double q hq0).2
  rwa [hq] at this

/-- Points on the same side of the equator with the same double are equal. -/
theorem double_injective {p q : Sph k} (hp : (p : EuclideanSpace ℝ (Fin (k + 1))) 0 ≠ 0)
    (hpq : SignType.sign ((p : EuclideanSpace ℝ (Fin (k + 1))) 0) =
      SignType.sign ((q : EuclideanSpace ℝ (Fin (k + 1))) 0)) (h : double p = double q) :
    p = q := by
  have hq : (q : EuclideanSpace ℝ (Fin (k + 1))) 0 ≠ 0 := fun h0 => by
    rw [h0, sign_zero] at hpq
    exact hp (sign_eq_zero_iff.1 hpq)
  refine Subtype.ext ?_
  rw [← (sign_smul_double p hp).2, ← (sign_smul_double q hq).2, hpq, h]

/-- The double of a point off the equator is not the opposite of the pole. -/
theorem double_ne (p : Sph k) (hp : (p : EuclideanSpace ℝ (Fin (k + 1))) 0 ≠ 0) :
    (double p : EuclideanSpace ℝ (Fin (k + 1))) ≠ -pole k := fun h =>
  (sign_smul_double p hp).1 (by rw [h, neg_add_cancel])

/-- Every other point is the double of a point of either side. -/
theorem exists_double_eq (x : Sph k) (hx : (x : EuclideanSpace ℝ (Fin (k + 1))) ≠ -pole k) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∃ p : Sph k, 0 < s * (p : EuclideanSpace ℝ (Fin (k + 1))) 0 ∧ double p = x := by
  have h0 : (x : EuclideanSpace ℝ (Fin (k + 1))) + pole k ≠ 0 := fun h =>
    hx (eq_neg_of_add_eq_zero_left h)
  have hn : 0 < ‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖ := norm_pos_iff.2 h0
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere, one_pow]
  have hsq : ‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖ ^ 2 =
      2 * ((x : EuclideanSpace ℝ (Fin (k + 1))) 0 + 1) := by
    have hd : down k ((x : EuclideanSpace ℝ (Fin (k + 1))) + pole k) =
        down k (x : EuclideanSpace ℝ (Fin (k + 1))) := by
      ext i
      simp
    rw [norm_sq_eq] at hx1 ⊢
    rw [hd]
    simp only [PiLp.add_apply, pole_zero]
    linear_combination hx1
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let p : Sph k := ⟨s • ‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖⁻¹ •
      ((x : EuclideanSpace ℝ (Fin (k + 1))) + pole k), by
    have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
    rw [mem_sphere_zero_iff_norm, norm_smul, hs1, one_mul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne']⟩
  have hp0 : (p : EuclideanSpace ℝ (Fin (k + 1))) 0 =
      s * (‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖⁻¹ *
        ((x : EuclideanSpace ℝ (Fin (k + 1))) 0 + 1)) := by
    simp [p]
    ring
  have hx0 : (x : EuclideanSpace ℝ (Fin (k + 1))) 0 + 1 =
      ‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖ ^ 2 / 2 := by linarith
  refine ⟨p, ?_, Subtype.ext ?_⟩
  · rw [hp0, ← mul_assoc, hs2, one_mul, hx0]
    positivity
  · change (2 * (p : EuclideanSpace ℝ (Fin (k + 1))) 0) • (p : EuclideanSpace ℝ (Fin (k + 1))) -
      pole k = x
    rw [hp0, hx0, sub_eq_iff_eq_add, smul_smul, smul_smul]
    have : 2 * (s * (‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖⁻¹ *
        (‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖ ^ 2 / 2))) * s *
          ‖(x : EuclideanSpace ℝ (Fin (k + 1))) + pole k‖⁻¹ = 1 := by
      field_simp
      linear_combination hs2
    rw [this, one_smul]

/-- The centre of the cap is the opposite of the pole. -/
theorem cap_zero :
    (cap (0 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1))) = -pole k := by
  simp [cap]

/-- The first coordinate of a point of the cap. -/
theorem cap_apply_zero (w : EuclideanSpace ℝ (Fin k)) :
    (cap w : EuclideanSpace ℝ (Fin (k + 1))) 0 = (1 + ‖w‖ ^ 2)⁻¹ * (‖w‖ ^ 2 - 1) := by
  simp [cap]

/-- Stereographic projection from the pole undoes the cap. -/
theorem smul_down_cap (w : EuclideanSpace ℝ (Fin k)) :
    (cap w : EuclideanSpace ℝ (Fin (k + 1))) 0 < 1 ∧
      (1 - (cap w : EuclideanSpace ℝ (Fin (k + 1))) 0)⁻¹ •
        down k (cap w : EuclideanSpace ℝ (Fin (k + 1))) = w := by
  have h : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have h0 : (cap w : EuclideanSpace ℝ (Fin (k + 1))) 0 = 1 - 2 * (1 + ‖w‖ ^ 2)⁻¹ := by
    simp only [cap, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, up_zero, pole_zero]
    field_simp
    ring
  have hd : down k (cap w : EuclideanSpace ℝ (Fin (k + 1))) = (2 * (1 + ‖w‖ ^ 2)⁻¹) • w := by
    ext i
    simp [cap]
    ring
  have h2 : 0 < 2 * (1 + ‖w‖ ^ 2)⁻¹ := by positivity
  refine ⟨by linarith, ?_⟩
  rw [hd, h0, sub_sub_cancel, inv_smul_smul₀ h2.ne']

/-- The cap is injective. -/
theorem cap_injective : Function.Injective (cap (k := k)) := fun w w' h => by
  rw [← (smul_down_cap w).2, ← (smul_down_cap w').2, h]

/-- The cap is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cap (w : EuclideanSpace ℝ (Fin k)) :
    IsLocalDiffeomorphAt (𝓡 k) (𝓡 k) ∞ cap w := by
  have hL : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) =>
      (1 - y 0)⁻¹ • down k y) (cap w) := by
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => 1 - y 0)
      (cap w : EuclideanSpace ℝ (Fin (k + 1))) := by fun_prop
    exact (h1.inv (sub_ne_zero.2 (smul_down_cap w).1.ne')).smul (down k).differentiableAt
  refine isLocalDiffeomorphAt_of_comp_eq finrank_euclideanSpace_fin
    (Filter.Eventually.of_forall fun y => contMDiff_cap y) hL (φ := id) ?_
    (Filter.Eventually.of_forall fun y => (smul_down_cap y).2)
  rw [mfderiv_id]
  exact Function.injective_id

/-- The equatorial coordinates of a point of the band. -/
theorem smul_band (u : Sph k) (s : ℝ) :
    down (k + 1) (band u s : EuclideanSpace ℝ (Fin (k + 2))) ≠ 0 ∧
      ‖down (k + 1) (band u s : EuclideanSpace ℝ (Fin (k + 2)))‖⁻¹ •
        down (k + 1) (band u s : EuclideanSpace ℝ (Fin (k + 2))) = u ∧
      ‖down (k + 1) (band u s : EuclideanSpace ℝ (Fin (k + 2)))‖⁻¹ *
        (band u s : EuclideanSpace ℝ (Fin (k + 2))) 0 = s := by
  have h : (0 : ℝ) < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hd : down (k + 1) (band u s : EuclideanSpace ℝ (Fin (k + 2))) =
      (√(1 + s ^ 2))⁻¹ • (u : EuclideanSpace ℝ (Fin (k + 1))) := by
    ext i
    simp [band]
  have hn : ‖(√(1 + s ^ 2))⁻¹ • (u : EuclideanSpace ℝ (Fin (k + 1)))‖ = (√(1 + s ^ 2))⁻¹ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, norm_inv, Real.norm_of_nonneg h.le]
  rw [hd, hn, inv_inv, smul_inv_smul₀ h.ne', band_zero, mul_inv_cancel_left₀ h.ne']
  exact ⟨fun h0 => (inv_pos.2 h).ne' (by rw [← hn, h0, norm_zero]), rfl, rfl⟩

/-- The band is injective. -/
theorem band_injective {u u' : Sph k} {s s' : ℝ} (h : band u s = band u' s') : u = u' ∧ s = s' := by
  have h1 := smul_band u s
  have h2 := smul_band u' s'
  rw [h] at h1
  exact ⟨Subtype.ext (h1.2.1.symm.trans h2.2.1), h1.2.2.symm.trans h2.2.2⟩

/-- The band is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_band {ε : ℝ} (hε : ε ≠ 0) (p : Sph k × EuclideanSpace ℝ (Fin 1)) :
    IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞
      (fun p : Sph k × EuclideanSpace ℝ (Fin 1) => band p.1 (ε * p.2 0)) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 2)) => ‖down (k + 1) y‖⁻¹)
      (band p.1 (ε * p.2 0) : EuclideanSpace ℝ (Fin (k + 2))) :=
    ((down (k + 1)).differentiableAt.norm ℝ (smul_band _ _).1).inv
      (norm_ne_zero_iff.2 (smul_band _ _).1)
  have hL : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 2)) =>
      (‖down (k + 1) y‖⁻¹ • down (k + 1) y,
        (ε⁻¹ * (‖down (k + 1) y‖⁻¹ * y 0)) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (band p.1 (ε * p.2 0) : EuclideanSpace ℝ (Fin (k + 2))) := by
    have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 2)) => y 0)
      (band p.1 (ε * p.2 0) : EuclideanSpace ℝ (Fin (k + 2))) := by fun_prop
    exact (hd.smul (down (k + 1)).differentiableAt).prodMk
      (((hd.mul h0).const_mul ε⁻¹).smul_const _)
  refine isLocalDiffeomorphAt_of_comp_eq (by simp)
    (Filter.Eventually.of_forall fun y => contMDiff_band ε y) hL
    (φ := Prod.map Subtype.val id) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      mfderiv_prodMap (contMDiff_coe_sphere (m := 1).mdifferentiable (by simp) _)
        mdifferentiableAt_id, mfderiv_id]
    exact Function.Injective.prodMap (injective_mvfderiv_subtypeVal_sphere p.1)
      Function.injective_id
  · refine Prod.ext (smul_band _ _).2.1 ?_
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    change (ε⁻¹ * (‖down (k + 1) (band y.1 (ε * y.2 0) : EuclideanSpace ℝ (Fin (k + 2)))‖⁻¹ *
      (band y.1 (ε * y.2 0) : EuclideanSpace ℝ (Fin (k + 2))) 0)) •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0 = y.2 0
    rw [(smul_band _ _).2.2, inv_mul_cancel_left₀ hε]
    simp

/-! ### The two halves -/

/-- The map that carries each open half of the sphere to a sphere of its own, by doubling the angle
from the pole. -/
def halves (p : Sph k) : Sph k ⊕ Sph k :=
  if 0 < (p : EuclideanSpace ℝ (Fin (k + 1))) 0 then Sum.inl (double p) else Sum.inr (double p)

/-- The first coordinate is continuous on the sphere. -/
theorem continuous_zero : Continuous fun q : Sph k => (q : EuclideanSpace ℝ (Fin (k + 1))) 0 := by
  fun_prop

/-- On the half around the pole the map goes to the first sphere. -/
theorem halves_eventuallyEq_of_pos {p : Sph k} (hp : 0 < (p : EuclideanSpace ℝ (Fin (k + 1))) 0) :
    Sum.inl ∘ double =ᶠ[𝓝 p] halves := by
  filter_upwards [(isOpen_lt continuous_const continuous_zero).mem_nhds hp] with q hq
  exact (if_pos hq).symm

/-- On the other half the map goes to the second sphere. -/
theorem halves_eventuallyEq_of_neg {p : Sph k} (hp : (p : EuclideanSpace ℝ (Fin (k + 1))) 0 < 0) :
    Sum.inr ∘ double =ᶠ[𝓝 p] halves := by
  filter_upwards [(isOpen_lt continuous_zero continuous_const).mem_nhds hp] with q hq
  exact (if_neg (not_lt.2 (le_of_lt hq))).symm

/-- Off the equator the map to the two spheres is a local diffeomorphism. -/
theorem isLocalDiffeomorphOn_halves :
    IsLocalDiffeomorphOn (𝓡 k) (𝓡 k) ∞ (halves (k := k))
      {p | (p : EuclideanSpace ℝ (Fin (k + 1))) 0 = 0}ᶜ := by
  rintro ⟨p, hp⟩
  rcases lt_or_gt_of_ne hp with h | h
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorphAt_inr_comp_iff.2 (isLocalDiffeomorphAt_double p hp))
      (halves_eventuallyEq_of_neg h)
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorphAt_inl_comp_iff.2 (isLocalDiffeomorphAt_double p hp))
      (halves_eventuallyEq_of_pos h)

/-- Off the equator the map to the two spheres is injective. -/
theorem injOn_halves :
    InjOn (halves (k := k)) {p | (p : EuclideanSpace ℝ (Fin (k + 1))) 0 = 0}ᶜ := by
  intro p hp q hq h
  rcases lt_or_gt_of_ne hp with h1 | h1 <;> rcases lt_or_gt_of_ne hq with h2 | h2 <;>
    simp only [halves, h1, h2, if_true, if_neg (not_lt.2 (le_of_lt h1)),
      if_neg (not_lt.2 (le_of_lt h2)), reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
  · exact double_injective hp (by rw [sign_neg h1, sign_neg h2]) h
  · exact double_injective hp (by rw [sign_pos h1, sign_pos h2]) h

/-- The two spheres without the opposites of their poles are the two open halves. -/
theorem halves_image : halves '' {p : Sph k | (p : EuclideanSpace ℝ (Fin (k + 1))) 0 = 0}ᶜ =
    {x | Sum.elim (fun y : Sph k => (y : EuclideanSpace ℝ (Fin (k + 1))))
      (fun y : Sph k => (y : EuclideanSpace ℝ (Fin (k + 1)))) x = -pole k}ᶜ := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩ h
    rw [halves] at h
    split_ifs at h <;> exact double_ne p hp h
  · intro hx
    rcases x with x | x
    · obtain ⟨p, hp, rfl⟩ := exists_double_eq x hx (Or.inl rfl)
      rw [one_mul] at hp
      exact ⟨p, hp.ne', if_pos hp⟩
    · obtain ⟨p, hp, rfl⟩ := exists_double_eq x hx (Or.inr rfl)
      have hp' : (p : EuclideanSpace ℝ (Fin (k + 1))) 0 < 0 := by linarith
      exact ⟨p, hp'.ne, if_neg (not_lt.2 hp'.le)⟩

/-- The two caps that close the halves, around the opposites of the poles of the two spheres. -/
def caps (A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (q : EuclideanSpace ℝ (Fin k) × Sph 0) : Sph k ⊕ Sph k :=
  if 0 < (q.2 : EuclideanSpace ℝ (Fin 1)) 0 then Sum.inl (cap (A q.1)) else Sum.inr (cap (-A q.1))

/-- The coordinate of a point of the zero-sphere is positive or negative. -/
theorem sphere_zero_pos_or_neg (v : Sph 0) :
    0 < (v : EuclideanSpace ℝ (Fin 1)) 0 ∨ (v : EuclideanSpace ℝ (Fin 1)) 0 < 0 := by
  rcases Manifold.coe_sphere_zero_apply_eq_one_or v with h | h <;> rw [h] <;> norm_num

/-- A point of the caps has a neighbourhood on which they are a local diffeomorphism of the first
factor. -/
theorem exists_caps_eventuallyEq (A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (q : EuclideanSpace ℝ (Fin k) × Sph 0) :
    ∃ f : EuclideanSpace ℝ (Fin k) → Sph k ⊕ Sph k, IsLocalDiffeomorphAt (𝓡 k) (𝓡 k) ∞ f q.1 ∧
      f ∘ Prod.fst =ᶠ[𝓝 q] caps A := by
  have hA : IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ A := A.toDiffeomorph.isLocalDiffeomorph
  have hA' : IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ fun w => -A w :=
    (A.trans (ContinuousLinearEquiv.neg ℝ)).toDiffeomorph.isLocalDiffeomorph
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin k) × Sph 0 =>
    (q.2 : EuclideanSpace ℝ (Fin 1)) 0 := continuous_zero.comp continuous_snd
  rcases sphere_zero_pos_or_neg q.2 with h | h
  · refine ⟨Sum.inl ∘ (cap ∘ A), isLocalDiffeomorphAt_inl_comp_iff.2
      ((hA q.1).comp _ _ (isLocalDiffeomorphAt_cap _)), ?_⟩
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
    exact (if_pos hy).symm
  · refine ⟨Sum.inr ∘ (cap ∘ fun w => -A w), isLocalDiffeomorphAt_inr_comp_iff.2
      ((hA' q.1).comp _ _ (isLocalDiffeomorphAt_cap _)), ?_⟩
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
    exact (if_neg (not_lt.2 (le_of_lt hy))).symm

/-- The caps are smooth. -/
theorem contMDiff_caps (A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ContMDiff ((𝓡 k).prod (𝓡 0)) (𝓡 k) ∞ (caps A) := fun q => by
  obtain ⟨f, hf, h⟩ := exists_caps_eventuallyEq A q
  exact (hf.contMDiffAt.comp q contMDiffAt_fst).congr_of_eventuallyEq h.symm

/-- The differential of the caps is bijective. -/
theorem bijective_mfderiv_caps (A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (q : EuclideanSpace ℝ (Fin k) × Sph 0) :
    Function.Bijective (mfderiv ((𝓡 k).prod (𝓡 0)) (𝓡 k) (caps A) q) := by
  obtain ⟨f, hf, h⟩ := exists_caps_eventuallyEq A q
  rw [← h.mfderiv_eq, mfderiv_comp q (hf.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    mfderiv_fst]
  refine (hf.mfderivToContinuousLinearEquiv (by simp)).bijective.comp ⟨?_, fun a => ⟨(a, 0), rfl⟩⟩
  exact fun a b hab => Prod.ext hab (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a.2 b.2)

/-- The caps are injective. -/
theorem caps_injective (A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Function.Injective (caps A) := by
  intro p q h
  have hv : ∀ v v' : Sph 0, (0 < (v : EuclideanSpace ℝ (Fin 1)) 0 ↔
      0 < (v' : EuclideanSpace ℝ (Fin 1)) 0) → v = v' := fun v v' h => by
    refine Subtype.ext ?_
    ext i
    rw [Fin.fin_one_eq_zero i]
    rcases Manifold.coe_sphere_zero_apply_eq_one_or v with h1 | h1 <;>
      rcases Manifold.coe_sphere_zero_apply_eq_one_or v' with h2 | h2 <;>
        rw [h1, h2] at h ⊢ <;> norm_num at h
  rcases sphere_zero_pos_or_neg p.2 with h1 | h1 <;>
    rcases sphere_zero_pos_or_neg q.2 with h2 | h2 <;>
    simp only [caps, h1, h2, if_true, if_neg (not_lt.2 (le_of_lt h1)),
      if_neg (not_lt.2 (le_of_lt h2)), reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
  · exact Prod.ext (A.injective (cap_injective h)) (hv _ _ (iff_of_true h1 h2))
  · exact Prod.ext (A.injective (neg_injective (cap_injective h)))
      (hv _ _ (iff_of_false (not_lt.2 h1.le) (not_lt.2 h2.le)))

/-- The centres of the caps are the opposites of the poles. -/
theorem caps_image (A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    caps A '' ({0} ×ˢ univ) =
      {x | Sum.elim (fun y : Sph k => (y : EuclideanSpace ℝ (Fin (k + 1))))
        (fun y : Sph k => (y : EuclideanSpace ℝ (Fin (k + 1)))) x = -pole k} := by
  ext x
  constructor
  · rintro ⟨⟨w, v⟩, ⟨hw, -⟩, rfl⟩
    obtain rfl : w = 0 := hw
    simp only [caps, map_zero, neg_zero, mem_ofPred_eq]
    split_ifs <;> exact cap_zero
  · intro hx
    rcases x with x | x
    · refine ⟨(0, ⟨EuclideanSpace.single 0 1, by simp⟩), ⟨rfl, mem_univ _⟩, ?_⟩
      have : x = cap 0 := Subtype.ext (hx.trans cap_zero.symm)
      simp [caps, this]
    · refine ⟨(0, ⟨EuclideanSpace.single 0 (-1), by simp⟩), ⟨rfl, mem_univ _⟩, ?_⟩
      have : x = cap 0 := Subtype.ext (hx.trans cap_zero.symm)
      simp [caps, this]

/-! ### The framed equator -/

/-- The equator of a sphere of dimension at least two is a framed sphere, for either orientation:
the band around it reverses the orientation after a reflection of the equator if necessary. -/
theorem exists_band (hk : 0 < k) (o : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))) :
    ∃ (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
      (S : Manifold.FramedSphere.Embedding o k 1),
      ∀ p, S.toFun p =
        band (Manifold.sphereEquiv A p.1) (1 / 2 * (p.2 : EuclideanSpace ℝ (Fin 1)) 0) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hk
  have : PreconnectedSpace (Sph k) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  let b : Sph k × EuclideanSpace ℝ (Fin 1) → Sph (k + 1) := fun p => band p.1 (1 / 2 * p.2 0)
  have hb : ∀ p, IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞ b p :=
    isLocalDiffeomorphAt_band (by norm_num)
  have hbi : Function.Injective b := fun p q h => by
    obtain ⟨h1, h2⟩ := band_injective h
    refine Prod.ext h1 ?_
    ext i
    rw [Fin.fin_one_eq_zero i]
    linarith
  have key : ∀ A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      (∀ p : Sph k × EuclideanSpace ℝ (Fin 1),
        ((Manifold.sphereOrientation k).prod (Manifold.Orientation.euclidean 1)).PreservesAt (-o)
          (b ∘ Prod.map (Manifold.sphereEquiv A) id) p) →
      ∃ S : Manifold.FramedSphere.Embedding o k 1, ∀ p, S.toFun p =
        band (Manifold.sphereEquiv A p.1) (1 / 2 * (p.2 : EuclideanSpace ℝ (Fin 1)) 0) :=
    fun A hA => ⟨⟨fun p => b (Manifold.sphereEquiv A p.1, p.2), fun p q h => by
      have h' := hbi h
      exact Prod.ext ((Manifold.sphereEquiv A).injective (congrArg Prod.fst h'))
        (Subtype.ext (congrArg Prod.snd h')), b ∘ Prod.map (Manifold.sphereEquiv A) id,
      (contMDiff_band (1 / 2)).comp (Manifold.contMDiff_prodMap_sphereEquiv k 1 A), fun _ => rfl,
      fun p => hA _⟩, fun _ => rfl⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    ((Manifold.sphereOrientation k).prod (Manifold.Orientation.euclidean 1)) o (n := ∞)
    (by simp) isPreconnected_univ (fun p _ => hb p) with h | h
  · have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := by simp
    refine ⟨_, key ((Submodule.span ℝ {(EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin (k + 1)))})ᗮ.reflection) fun p => ?_⟩
    exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h _ (mem_univ _))).comp
      (Manifold.Orientation.preservesAt_neg_prodMap_sphereEquiv_of_det_neg k 1 _
        ((Manifold.det_reflection_orthogonal_span_singleton _ hv).trans_lt (by norm_num)) p)
      ((hb _).mdifferentiableAt (by simp))
      ((Manifold.contMDiff_prodMap_sphereEquiv k 1 _).mdifferentiable (by simp) _)
  · refine ⟨_, key (LinearIsometryEquiv.refl ℝ _) fun p => ?_⟩
    have hid : b ∘ Prod.map (Manifold.sphereEquiv (LinearIsometryEquiv.refl ℝ _)) id = b := rfl
    rw [hid]
    exact h p (mem_univ p)

/-- Each open half of the sphere is connected. -/
theorem isPreconnected_half (s : ℝ) :
    IsPreconnected {p : Sph k | 0 < s * (p : EuclideanSpace ℝ (Fin (k + 1))) 0} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have hC : IsPreconnected {y : EuclideanSpace ℝ (Fin (k + 1)) | 0 < s * y 0} := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have h1 : s * (a • x + b • y) 0 = a * (s * x 0) + b * (s * y 0) := by
      simp
      ring
    change 0 < s * (a • x + b • y) 0
    rw [h1]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this
      simpa using hy
    · have := mul_pos ha' hx
      have := mul_nonneg hb (le_of_lt hy)
      linarith
  have himg : Subtype.val '' {p : Sph k | 0 < s * (p : EuclideanSpace ℝ (Fin (k + 1))) 0} =
      (fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖⁻¹ • y) '' {y | 0 < s * y 0} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      change ‖(p : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ • (p : EuclideanSpace ℝ (Fin (k + 1))) = p
      rw [norm_eq_of_mem_sphere, inv_one, one_smul]
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at hy
      refine ⟨⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0]⟩, ?_, rfl⟩
      change 0 < s * (‖y‖⁻¹ • y) 0
      have h1 : s * (‖y‖⁻¹ • y) 0 = ‖y‖⁻¹ * (s * y 0) := by
        simp
        ring
      rw [h1]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 hy0)) hy
  rw [himg]
  refine hC.image _ ?_
  refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn fun y hy h => ?_)
    continuousOn_id
  rw [norm_eq_zero.1 h] at hy
  simp at hy

/-- The two spheres have orientations for which the map from the open halves preserves
orientation. -/
theorem exists_orientation (o : Manifold.Orientation (𝓡 k) (Sph k)) :
    ∃ o₁ o₂ : Manifold.Orientation (𝓡 k) (Sph k), ∀ p : Sph k,
      (p : EuclideanSpace ℝ (Fin (k + 1))) 0 ≠ 0 → o.PreservesAt (o₁.sum o₂) halves p := by
  have key : ∀ s : ℝ, ∃ o₁ : Manifold.Orientation (𝓡 k) (Sph k), ∀ p : Sph k,
      0 < s * (p : EuclideanSpace ℝ (Fin (k + 1))) 0 → o.PreservesAt o₁ double p := fun s => by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o o (n := ∞) (by simp)
      (isPreconnected_half s) (fun p hp => isLocalDiffeomorphAt_double p fun h => by
        have hp' : 0 < s * (p : EuclideanSpace ℝ (Fin (k + 1))) 0 := hp
        rw [h, mul_zero] at hp'
        exact hp'.false) with h | h
    · exact ⟨o, h⟩
    · exact ⟨-o, h⟩
  obtain ⟨o₁, h₁⟩ := key 1
  obtain ⟨o₂, h₂⟩ := key (-1)
  refine ⟨o₁, o₂, fun p hp => ?_⟩
  rcases lt_or_gt_of_ne hp with h | h
  · exact ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2
      (h₂ p (by linarith))).congr_of_eventuallyEq (halves_eventuallyEq_of_neg h)
  · exact ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2
      (h₁ p (by linarith))).congr_of_eventuallyEq (halves_eventuallyEq_of_pos h)

/-- The opposites of the poles of the two spheres. -/
def centres (k : ℕ) : Set (Sph k ⊕ Sph k) :=
  {x | Sum.elim (fun y : Sph k => (y : EuclideanSpace ℝ (Fin (k + 1))))
    (fun y : Sph k => (y : EuclideanSpace ℝ (Fin (k + 1)))) x = -pole k}

/-- The core of the framed equator is the equator. -/
theorem core_eq_equator {o : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))}
    (S : Manifold.FramedSphere.Embedding o k 1)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hS : ∀ p, S.toFun p =
      band (Manifold.sphereEquiv A p.1) (1 / 2 * (p.2 : EuclideanSpace ℝ (Fin 1)) 0)) :
    S.core = {p : Sph (k + 1) | (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0} := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    change (S.toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) :
      EuclideanSpace ℝ (Fin (k + 2))) 0 = 0
    rw [hS, band_zero]
    simp
  · intro hp
    have hp0 : (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0 := hp
    have hn : ‖down (k + 1) (p : EuclideanSpace ℝ (Fin (k + 2)))‖ = 1 := by
      have h1 := norm_sq_eq (p : EuclideanSpace ℝ (Fin (k + 2)))
      rw [norm_eq_of_mem_sphere, hp0] at h1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
      linarith
    let u : Sph k :=
      ⟨down (k + 1) (p : EuclideanSpace ℝ (Fin (k + 2))), mem_sphere_zero_iff_norm.2 hn⟩
    refine ⟨(Manifold.sphereEquiv A).symm u, ?_⟩
    change S.toFun (_, ⟨0, mem_closedBall_self zero_le_one⟩) = p
    rw [hS, Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [band_zero, hp0]
      simp
    · simp [band, u]

/-- Surgery on a sphere along the framed equator gives two spheres: the parts of the surgery. -/
theorem exists_surgery {o : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1))}
    (S : Manifold.FramedSphere.Embedding o k 1)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hS : ∀ p, S.toFun p =
      band (Manifold.sphereEquiv A p.1) (1 / 2 * (p.2 : EuclideanSpace ℝ (Fin 1)) 0)) :
    ∃ (o₁ o₂ : Manifold.Orientation (𝓡 (k + 1)) (Sph (k + 1)))
      (i : Sph (k + 1) ⊕ Sph (k + 1) → Sph (k + 1)),
      (∀ p : Sph (k + 1), (p : EuclideanSpace ℝ (Fin (k + 2))) 0 ≠ 0 → i (halves p) = p) ∧
      S.IsBeltSphere i (centres (k + 1)) ∧
      IsLocalDiffeomorphOn (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ i (centres (k + 1))ᶜ ∧
      InjOn i (centres (k + 1))ᶜ ∧
      (∀ y ∈ (centres (k + 1))ᶜ, (o₁.sum o₂).PreservesAt o i y) ∧
      i '' (centres (k + 1))ᶜ = S.coreᶜ := by
  have hU : IsOpen {p : Sph (k + 1) | (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0}ᶜ :=
    (isClosed_eq continuous_zero continuous_const).isOpen_compl
  have : Nonempty (Sph (k + 1)) := ⟨cap 0⟩
  obtain ⟨i, hi, hid⟩ := exists_inverse hU isLocalDiffeomorphOn_halves injOn_halves
  obtain ⟨o₁, o₂, ho⟩ := exists_orientation o
  have himg : halves '' {p : Sph (k + 1) | (p : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0}ᶜ =
    (centres (k + 1))ᶜ := halves_image
  have hcore := core_eq_equator S A hS
  refine ⟨o₁, o₂, i, hi, ?_, ?_, ?_, ?_, ?_⟩
  · let A' := A.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num)))
    refine ⟨caps A', (caps_injective _).injOn, (contMDiff_caps _).contMDiffOn,
      fun q _ => bijective_mfderiv_caps _ q, (caps_image _).symm, fun u v w θ hθ hw => ?_⟩
    have hA' : ∀ x, A' x = (1 / 2 : ℝ) • A x := fun _ => rfl
    have hw0 : (w : EuclideanSpace ℝ (Fin 1)) 0 = θ * (v : EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [hw]
      rfl
    have hAu : ((Manifold.sphereEquiv A u : Sph k) : EuclideanSpace ℝ (Fin (k + 1))) = A u := rfl
    rw [hS, hw0]
    rcases Manifold.coe_sphere_zero_apply_eq_one_or v with hv | hv
    · have hp : 0 < (band (Manifold.sphereEquiv A u) (1 / 2 * (θ * 1)) :
          EuclideanSpace ℝ (Fin (k + 2))) 0 := by
        rw [band_zero]
        have := hθ.1
        positivity
      rw [hv, ← hi _ hp.ne']
      refine congrArg i ?_
      rw [halves, if_pos hp, caps, if_pos (by rw [hv]; norm_num), double_band, hA', map_smul, hAu,
        smul_smul, mul_one]
    · have hp : (band (Manifold.sphereEquiv A u) (1 / 2 * (θ * -1)) :
          EuclideanSpace ℝ (Fin (k + 2))) 0 < 0 := by
        rw [band_zero]
        refine mul_neg_of_pos_of_neg (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) ?_
        linarith [hθ.1]
      rw [hv, ← hi _ hp.ne]
      refine congrArg i ?_
      rw [halves, if_neg (not_lt.2 hp.le), caps, if_neg (by rw [hv]; norm_num), double_band, hA',
        map_smul, hAu, smul_smul, mul_neg_one, mul_neg, neg_smul]
  · rw [← himg]
    rintro ⟨_, p, hp, rfl⟩
    exact hid p hp
  · rw [← himg]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [hi p hp, hi q hq] at h
    rw [h]
  · rw [← himg]
    rintro _ ⟨p, hp, rfl⟩
    refine (ho p hp).of_comp_right ((o.preservesAt_id p).congr_of_eventuallyEq ?_)
      ((hid p hp).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphOn_halves ⟨p, hp⟩).mdifferentiableAt (by simp))
    filter_upwards [hU.mem_nhds hp] with q hq using (hi q hq).symm
  · rw [← himg, hcore, ← image_comp]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Function.comp_apply, hi q hq]
      exact hq
    · exact fun hp => ⟨p, hp, hi p hp⟩

end Published2.Surgery.SphereHalves
