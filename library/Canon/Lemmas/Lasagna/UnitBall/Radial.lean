/-
Radial isotopies of the closed ball.
-/
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial isotopies of the closed ball

A map `x ↦ k ‖x‖ • x` whose profile `t ↦ k t * t` has positive derivative, with `k` constant
near the origin and equal to `1` at `1`, restricts to a diffeomorphism of the closed ball which
is joined to the identity by maps of the same kind.  It maps a straight collar, with framing and
orientation, to a straight collar.

## Main results

* `Lasagna.exists_isBallIsotopy_radial`: the isotopy.
* `Lasagna.RadialProfile.image_cone`, `Lasagna.RadialProfile.image_coneFraming`,
  `Lasagna.RadialProfile.image_coneFrames`: images of straight collars.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The vector of a tangent vector of the sphere is orthogonal to its point. -/
theorem inner_sphereVec (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    inner ℝ (v.proj : EuclideanSpace ℝ (Fin 4)) (sphereVec v) = (0 : ℝ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (range_mvfderiv_subtypeVal (n := 3) v.proj ▸ ⟨_, rfl⟩)

/-- The radial map with factor `k`. -/
def radialMap (k : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  k ‖x‖ • x

/-- Conditions on the factor of a radial map of the closed ball: it is smooth, constant up to
`a > 0`, equal to `1` at `1`, positive, and its profile `t ↦ k t * t` increases. -/
structure RadialProfile (k : ℝ → ℝ) (a : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ k
  pos : 0 < a
  le_one : a ≤ 1
  eq_zero : ∀ t ≤ a, k t = k 0
  map_one : k 1 = 1
  factor_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < k t
  deriv_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < k t + deriv k t * t

namespace RadialProfile

variable {k : ℝ → ℝ} {a : ℝ}

theorem contDiff_radialMap (hk : RadialProfile k a) : ContDiff ℝ ∞ (radialMap k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_id.const_smul (k 0)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) hk.pos] with y hy
    show k ‖y‖ • y = k 0 • y
    rw [hk.eq_zero _ (mem_ball_zero_iff.1 hy).le]
  · exact (hk.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id

theorem radialMap_smul {t : ℝ} (ht : 0 ≤ t) {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) :
    radialMap k (t • p) = (k t * t) • p := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg ht, hp, mul_one, smul_smul]

theorem radialMap_of_le (hk : RadialProfile k a) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ a) :
    radialMap k x = k 0 • x := by
  rw [radialMap, hk.eq_zero _ hx]

theorem deriv_eq_zero (hk : RadialProfile k a) {t : ℝ} (ht : t ≤ a) : deriv k t = 0 := by
  have h1 : HasDerivWithinAt k (deriv k t) (Iic a) t :=
    ((hk.contDiff.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt k 0 (Iic a) t :=
    (hasDerivWithinAt_const t (Iic a) (k 0)).congr (fun s hs => hk.eq_zero s hs) (hk.eq_zero t ht)
  exact (uniqueDiffOn_Iic a t ht).eq_deriv _ h1 h2

/-- The derivative of a radial map off the origin. -/
theorem fderiv_radialMap (hk : RadialProfile k a) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (radialMap k) x w =
      k ‖x‖ • w + (deriv k ‖x‖ * (‖x‖⁻¹ * inner ℝ x w)) • x := by
  have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext v
    simp
    field_simp
  have h1 : HasFDerivAt (fun y => k ‖y‖) (deriv k ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    ((hk.contDiff.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x hn
  have h2 := h1.smul (hasFDerivAt_id x)
  rw [show radialMap k =
    (fun y : EuclideanSpace ℝ (Fin 4) => k ‖y‖) • _root_.id from funext fun _ => rfl, h2.fderiv]
  simp [smul_smul, mul_assoc]

theorem fderiv_radialMap_of_le (hk : RadialProfile k a) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ ≤ a) (w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (radialMap k) x w = k 0 • w := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h : radialMap k =ᶠ[𝓝 0] fun y => k 0 • id y := by
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) hk.pos] with y hy
      exact hk.radialMap_of_le (mem_ball_zero_iff.1 hy).le
    rw [h.fderiv_eq, fderiv_fun_const_smul differentiableAt_id, fderiv_id]
    rfl
  · rw [hk.fderiv_radialMap hx0, hk.eq_zero _ hx, hk.deriv_eq_zero hx]
    simp

theorem bijective_fderiv_radialMap (hk : RadialProfile k a) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Bijective (fderiv ℝ (radialMap k) x) := by
  have hx1 : ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hx⟩
  have hinj : Injective (fderiv ℝ (radialMap k) x) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [hk.fderiv_radialMap_of_le (by simp [hk.pos.le])] at hw
      exact (smul_eq_zero.1 hw).resolve_left (hk.factor_pos 0 ⟨le_rfl, zero_le_one⟩).ne'
    · rw [hk.fderiv_radialMap hx0] at hw
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have h1 := congrArg (inner ℝ x) hw
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at h1
      have h2 : (k ‖x‖ + deriv k ‖x‖ * ‖x‖) * inner ℝ x w = 0 := by
        rw [← h1]
        field_simp
      have h3 : inner ℝ x w = 0 := (mul_eq_zero.1 h2).resolve_left (hk.deriv_pos _ hx1).ne'
      rw [h3, mul_zero, mul_zero, zero_smul, add_zero] at hw
      exact (smul_eq_zero.1 hw).resolve_left (hk.factor_pos _ hx1).ne'
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

theorem strictMonoOn_profile (hk : RadialProfile k a) :
    StrictMonoOn (fun t => k t * t) (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (hk.contDiff.continuous.mul continuous_id).continuousOn fun t ht => ?_
  have hd : HasDerivAt (fun t => k t * t) (deriv k t * t + k t * 1) t :=
    ((hk.contDiff.differentiable (by simp)) t).hasDerivAt.mul (hasDerivAt_id t)
  rw [hd.deriv]
  have := hk.deriv_pos t (interior_subset ht)
  linarith

theorem norm_radialMap (hk : RadialProfile k a) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖radialMap k x‖ = k ‖x‖ * ‖x‖ := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg
    (hk.factor_pos _ ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hx⟩).le]

theorem exists_profile_eq (hk : RadialProfile k a) {b s : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (k b * b) 1) : ∃ t ∈ Icc b 1, k t * t = s :=
  intermediate_value_Icc hb.2 (hk.contDiff.continuous.mul continuous_id).continuousOn
    ⟨hs.1, by
      show s ≤ k 1 * 1
      rw [hk.map_one, mul_one]
      exact hs.2⟩

theorem bijOn_radialMap (hk : RadialProfile k a) :
    BijOn (radialMap k) (closedBall 0 1) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hmono := hk.strictMonoOn_profile
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · rw [mem_closedBall_zero_iff, hk.norm_radialMap hx]
    have h := hmono.monotoneOn ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hx⟩
      ⟨zero_le_one, le_rfl⟩ (mem_closedBall_zero_iff.1 hx)
    simpa [hk.map_one] using h
  · have hn : ‖x‖ = ‖y‖ := hmono.injOn ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hx⟩
      ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hy⟩
      ((hk.norm_radialMap hx).symm.trans ((congrArg norm h).trans (hk.norm_radialMap hy)))
    rw [radialMap, radialMap, hn] at h
    exact smul_right_injective _
      (hk.factor_pos _ ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hy⟩).ne' h
  · obtain ⟨t, ht, hts⟩ := hk.exists_profile_eq (b := 0) ⟨le_rfl, zero_le_one⟩
      (s := ‖y‖) ⟨by simp, mem_closedBall_zero_iff.1 hy⟩
    have hkt := hk.factor_pos t ht
    refine ⟨(k t)⁻¹ • y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hkt.le, ← hts,
        inv_mul_cancel_left₀ hkt.ne']
      exact ht.2
    · have hnorm : ‖(k t)⁻¹ • y‖ = t := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hkt.le, ← hts, inv_mul_cancel_left₀ hkt.ne']
      rw [radialMap, hnorm, smul_smul, mul_inv_cancel₀ hkt.ne', one_smul]

/-- The tangent map at a point `t • p` on a unit vector `p` and a vector `u` orthogonal to it. -/
theorem fderiv_radialMap_smul (hk : RadialProfile k a) {t : ℝ} (ht : 0 < t)
    {p u : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) (hu : inner ℝ p u = (0 : ℝ)) (α β : ℝ) :
    fderiv ℝ (radialMap k) (t • p) (α • p + β • u) =
      ((k t + deriv k t * t) * α) • p + (k t * β) • u := by
  have hn : ‖t • p‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hp, mul_one]
  have hx : t • p ≠ 0 := fun h => ht.ne' (by rw [← hn, h, norm_zero])
  have hpp : inner ℝ p p = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [hk.fderiv_radialMap hx, hn, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hpp, hu, mul_one, mul_zero, add_zero, inv_mul_cancel_left₀ ht.ne']
  module

theorem tangentMap_radialMap (k : ℝ → ℝ) (x w : EuclideanSpace ℝ (Fin 4)) :
    tangentMap (𝓡 4) (𝓡 4) (radialMap k)
        (⟨x, w⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
      ⟨radialMap k x, fderiv ℝ (radialMap k) x w⟩ := by
  simp only [tangentMap]
  rw [mfderiv_eq_fderiv]
  rfl

variable {L : SphereLink} {b : ℝ}

/-- The image of the points of a straight collar. -/
theorem image_cone (hk : RadialProfile k a) (hb : b ∈ Icc (0 : ℝ) 1) :
    radialMap k '' L.cone b = L.cone (k b * b) := by
  have hp : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun p => mem_sphere_zero_iff_norm.1 p.2
  ext x
  constructor
  · rintro ⟨_, ⟨p, hpL, t, ht, rfl⟩, rfl⟩
    refine ⟨p, hpL, k t * t, ⟨?_, ?_⟩, radialMap_smul (hb.1.trans ht.1) (hp p)⟩
    · exact hk.strictMonoOn_profile.monotoneOn hb ⟨hb.1.trans ht.1, ht.2⟩ ht.1
    · have := hk.strictMonoOn_profile.monotoneOn ⟨hb.1.trans ht.1, ht.2⟩ ⟨zero_le_one, le_rfl⟩ ht.2
      simpa [hk.map_one] using this
  · rintro ⟨p, hpL, s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hk.exists_profile_eq hb hs
    exact ⟨t • (p : EuclideanSpace ℝ (Fin 4)), ⟨p, hpL, t, ht, rfl⟩,
      radialMap_smul (hb.1.trans ht.1) (hp p)⟩

/-- The image of the framing of a straight collar. -/
theorem image_coneFraming (hk : RadialProfile k a) (hb : b ∈ Ioc (0 : ℝ) 1) :
    tangentMap (𝓡 4) (𝓡 4) (radialMap k) '' L.coneFraming b = L.coneFraming (k b * b) := by
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  have key : ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ t ∈ Icc b 1,
      tangentMap (𝓡 4) (𝓡 4) (radialMap k)
          (⟨t • (v.proj : EuclideanSpace ℝ (Fin 4)), t • sphereVec v⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(k t * t) • (v.proj : EuclideanSpace ℝ (Fin 4)), (k t * t) • sphereVec v⟩ := by
    intro v t ht
    have ht0 : 0 < t := lt_of_lt_of_le hb.1 ht.1
    have hp : ‖(v.proj : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 v.proj.2
    have h := hk.fderiv_radialMap_smul ht0 hp (inner_sphereVec v) 0 t
    rw [zero_smul, zero_add, mul_zero, zero_smul, zero_add] at h
    rw [tangentMap_radialMap, radialMap_smul ht0.le hp, h]
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, t, ht, rfl⟩, rfl⟩
    refine ⟨v, hv, k t * t, ⟨hk.strictMonoOn_profile.monotoneOn hb' ⟨hb.1.le.trans ht.1, ht.2⟩
      ht.1, ?_⟩, key v t ht⟩
    have := hk.strictMonoOn_profile.monotoneOn ⟨hb.1.le.trans ht.1, ht.2⟩ ⟨zero_le_one, le_rfl⟩ ht.2
    simpa [hk.map_one] using this
  · rintro ⟨v, hv, s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hk.exists_profile_eq hb' hs
    exact ⟨_, ⟨v, hv, t, ht, rfl⟩, key v t ht⟩

/-- The image of the positive bases of a straight collar. -/
theorem image_coneFrames (hk : RadialProfile k a) (hb : b ∈ Ioc (0 : ℝ) 1) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) (radialMap k)) (tangentMap (𝓡 4) (𝓡 4) (radialMap k)) ''
        L.coneFrames b = L.coneFrames (k b * b) := by
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  have key : ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ t ∈ Icc b 1,
      ∀ α β : ℝ, tangentMap (𝓡 4) (𝓡 4) (radialMap k)
          (⟨t • (v.proj : EuclideanSpace ℝ (Fin 4)),
            α • (v.proj : EuclideanSpace ℝ (Fin 4)) + β • sphereVec v⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(k t * t) • (v.proj : EuclideanSpace ℝ (Fin 4)),
          ((k t + deriv k t * t) * α) • (v.proj : EuclideanSpace ℝ (Fin 4)) +
            (k t * β) • sphereVec v⟩ := by
    intro v t ht α β
    have ht0 : 0 < t := lt_of_lt_of_le hb.1 ht.1
    have hp : ‖(v.proj : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 v.proj.2
    rw [tangentMap_radialMap, radialMap_smul ht0.le hp,
      hk.fderiv_radialMap_smul ht0 hp (inner_sphereVec v)]
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, t, ht, α, β, γ, δ, hdet, rfl⟩, rfl⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le.trans ht.1, ht.2⟩
    refine ⟨v, hv, k t * t, ⟨hk.strictMonoOn_profile.monotoneOn hb' htI ht.1, ?_⟩,
      (k t + deriv k t * t) * α, k t * β, (k t + deriv k t * t) * γ, k t * δ, ?_,
      Prod.ext (key v t ht α β) (key v t ht γ δ)⟩
    · have := hk.strictMonoOn_profile.monotoneOn htI ⟨zero_le_one, le_rfl⟩ ht.2
      simpa [hk.map_one] using this
    · have := mul_pos (mul_pos (hk.deriv_pos t htI) (hk.factor_pos t htI)) hdet
      nlinarith
  · rintro ⟨v, hv, s, hs, α, β, γ, δ, hdet, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hk.exists_profile_eq hb' hs
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le.trans ht.1, ht.2⟩
    have h1 := hk.deriv_pos t htI
    have h2 := hk.factor_pos t htI
    refine ⟨_, ⟨v, hv, t, ht, α / (k t + deriv k t * t), β / k t, γ / (k t + deriv k t * t),
      δ / k t, ?_, rfl⟩, ?_⟩
    · rw [show α / (k t + deriv k t * t) * (δ / k t) - β / k t * (γ / (k t + deriv k t * t)) =
        (α * δ - β * γ) / ((k t + deriv k t * t) * k t) by field_simp]
      positivity
    · refine Prod.ext ((key v t ht _ _).trans ?_) ((key v t ht _ _).trans ?_) <;>
        rw [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h2.ne']

/-- The profile joined to the constant profile one. -/
theorem mix (hk : RadialProfile k a) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    RadialProfile (fun t => 1 + μ * (k t - 1)) a := by
  have hd : ∀ t, deriv (fun t => 1 + μ * (k t - 1)) t = μ * deriv k t := fun t =>
    ((((hk.contDiff.differentiable (by simp)) t).hasDerivAt.sub_const 1).const_mul μ
      |>.const_add 1).deriv
  have hmix : ∀ A : ℝ, 0 < A → 0 < 1 + μ * (A - 1) := fun A hA => by
    rcases eq_or_lt_of_le hμ.1 with h | h
    · rw [← h]
      simp
    · have := mul_pos h hA
      nlinarith [hμ.2]
  refine ⟨contDiff_const.add (contDiff_const.mul (hk.contDiff.sub contDiff_const)), hk.pos,
    hk.le_one, fun t ht => by rw [hk.eq_zero t ht], by simp [hk.map_one],
    fun t ht => hmix _ (hk.factor_pos t ht), fun t ht => ?_⟩
  rw [hd]
  have := hmix _ (hk.deriv_pos t ht)
  linarith

end RadialProfile

/-- **Radial isotopy.**  A radial map with a profile as above is the stage at time one of an
isotopy of the closed ball. -/
theorem exists_isBallIsotopy_radial {k : ℝ → ℝ} {a : ℝ} (hk : RadialProfile k a) :
    ∃ f, IsBallIsotopy f ∧ f 1 = radialMap k := by
  have hμ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have e : ∀ s, (fun y : EuclideanSpace ℝ (Fin 4) =>
      y + Real.smoothTransition s • (radialMap k y - y)) =
      radialMap fun t => 1 + Real.smoothTransition s * (k t - 1) := fun s => funext fun y => by
    show y + Real.smoothTransition s • (k ‖y‖ • y - y) = _
    simp only [radialMap]
    module
  refine ⟨fun s x => x + Real.smoothTransition s • (radialMap k x - x), ⟨?_, fun x => ?_,
    fun s x hx => ?_, fun s => ?_, fun s x hx => ?_⟩, ?_⟩
  · exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((hk.contDiff_radialMap.comp contDiff_snd).sub contDiff_snd))
  · simp [Real.smoothTransition.zero_of_nonpos le_rfl]
  · simp [radialMap, mem_sphere_zero_iff_norm.1 hx, hk.map_one]
  · show BijOn (fun y => y + Real.smoothTransition s • (radialMap k y - y)) _ _
    rw [e]
    exact (hk.mix (hμ s)).bijOn_radialMap
  · show Bijective (fderiv ℝ (fun y => y + Real.smoothTransition s • (radialMap k y - y)) x)
    rw [e]
    exact (hk.mix (hμ s)).bijective_fderiv_radialMap hx
  · funext x
    simp [Real.smoothTransition.one]

end Lasagna

end
