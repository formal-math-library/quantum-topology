/-
A homeomorphism of Euclidean 3-space that moves the points of the open unit ball along the rays
from the origin.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Defs

/-!
# A radial homeomorphism of the unit ball

The homeomorphism `Knot.ballSqueeze` of `ℝ³` fixes every point of norm at least `1` and moves the
point at the distance `e < 1` from the origin, along its ray, to the distance
`1 - 1 / (1 - log (1 - e²))`.  Near the unit sphere it pushes the points away from the sphere so
strongly that a curve which crosses the sphere transversally is taken to a curve which is tangent
to the ray, to infinite order, where it crosses the sphere.

## Main definitions and results

* `Knot.radialMap m`: the map `p ↦ (m ‖p‖ / ‖p‖) • p`.
* `Knot.ballProfile`, `Knot.ballProfileInv`: the change of the distance and its inverse.
* `Knot.ballSqueeze`: the homeomorphism.
* `Knot.ballSqueeze_of_one_le_norm`: it fixes the points of norm at least `1`.
-/

open Set Filter Topology

noncomputable section

namespace Knot

/-! ### Radial maps -/

/-- The map of `ℝ³` which moves the point at the distance `e` from the origin, along its ray, to
the distance `m e`. -/
def radialMap (m : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (m ‖p‖ * ‖p‖⁻¹) • p

/-- A radial map fixes the origin. -/
@[simp] theorem radialMap_zero (m : ℝ → ℝ) : radialMap m 0 = 0 := by simp [radialMap]

/-- The norm of the image of a point under a radial map. -/
theorem norm_radialMap {m : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    ‖radialMap m p‖ = |m ‖p‖| := by
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [radialMap, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, mul_assoc,
    inv_mul_cancel₀ h, mul_one]

/-- A radial map with a continuous profile vanishing at `0` is continuous. -/
theorem continuous_radialMap {m : ℝ → ℝ} (hm : Continuous m) (h0 : m 0 = 0) :
    Continuous (radialMap m) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp
    have hle : ∀ q : EuclideanSpace ℝ (Fin 3), ‖radialMap m q‖ ≤ |m ‖q‖| := fun q => by
      by_cases hq : q = 0
      · subst hq
        simp
      · exact (norm_radialMap hq).le
    have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin 3) => |m ‖q‖|) (𝓝 0) (𝓝 0) :=
      (continuous_abs.comp (hm.comp continuous_norm)).tendsto' 0 0 (by simp [h0])
    rw [ContinuousAt, radialMap_zero]
    exact squeeze_zero_norm hle ht
  · exact (((hm.comp continuous_norm).continuousAt).mul
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hp))).smul continuousAt_id

/-- Two radial maps whose profiles are inverse to each other on the nonnegative reals are
inverse to each other. -/
theorem radialMap_radialMap {m n : ℝ → ℝ} (h0 : m 0 = 0) (hn : ∀ e, 0 ≤ e → 0 ≤ n e)
    (hmn : ∀ e, 0 ≤ e → m (n e) = e) (p : EuclideanSpace ℝ (Fin 3)) :
    radialMap m (radialMap n p) = p := by
  by_cases hp : p = 0
  · subst hp
    simp
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hne : n ‖p‖ ≠ 0 := fun hz => h (by rw [← hmn ‖p‖ (norm_nonneg p), hz, h0])
  have hnorm : ‖radialMap n p‖ = n ‖p‖ := by
    rw [norm_radialMap hp, abs_of_nonneg (hn _ (norm_nonneg p))]
  rw [radialMap, hnorm, hmn _ (norm_nonneg p), radialMap, smul_smul]
  have : ‖p‖ * (n ‖p‖)⁻¹ * (n ‖p‖ * ‖p‖⁻¹) = 1 := by
    field_simp
  rw [this, one_smul]

/-! ### The profile -/

/-- The function `δ ↦ 1 / (1 - log δ)` on the positive reals, extended by `0`. -/
def invOneSubLog (δ : ℝ) : ℝ := if 0 < δ then (1 - Real.log δ)⁻¹ else 0

/-- For `δ > 0` the value `Knot.invOneSubLog δ` is `(1 - log δ)⁻¹`. -/
theorem invOneSubLog_of_pos {δ : ℝ} (h : 0 < δ) : invOneSubLog δ = (1 - Real.log δ)⁻¹ := if_pos h

/-- For `δ ≤ 0` the value `Knot.invOneSubLog δ` is `0`. -/
theorem invOneSubLog_of_nonpos {δ : ℝ} (h : δ ≤ 0) : invOneSubLog δ = 0 := if_neg (not_lt.2 h)

/-- The function `δ ↦ 1 / (1 - log δ)`, extended by `0`, is continuous on the reals up to `1`. -/
theorem continuousOn_invOneSubLog : ContinuousOn invOneSubLog (Iic 1) := by
  intro δ hδ
  rcases lt_trichotomy δ 0 with h | h | h
  · have : invOneSubLog =ᶠ[𝓝 δ] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with x hx using invOneSubLog_of_nonpos hx.le
    exact (continuousAt_const.congr this.symm).continuousWithinAt
  · subst h
    have hr : Tendsto invOneSubLog (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (1 - Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ => 1 + -Real.log x) (𝓝[>] 0) atTop :=
          tendsto_atTop_add_const_left _ 1
            (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
        have h3 := tendsto_inv_atTop_zero.comp h2
        refine h3.congr fun x => ?_
        simp [sub_eq_add_neg]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (invOneSubLog_of_pos hx).symm
    have hl : Tendsto invOneSubLog (𝓝[≤] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (invOneSubLog_of_nonpos hx).symm
    have hc : ContinuousAt invOneSubLog 0 := by
      have hs : Tendsto invOneSubLog (𝓝[≤] 0 ⊔ 𝓝[>] 0) (𝓝 0) := hl.sup hr
      rw [nhdsLE_sup_nhdsGT] at hs
      rwa [ContinuousAt, invOneSubLog_of_nonpos le_rfl]
    exact hc.continuousWithinAt
  · have hne : 1 - Real.log δ ≠ 0 := by
      have : Real.log δ ≤ 0 := Real.log_nonpos h.le hδ
      linarith
    have : invOneSubLog =ᶠ[𝓝 δ] fun x => (1 - Real.log x)⁻¹ := by
      filter_upwards [lt_mem_nhds h] with x hx using invOneSubLog_of_pos hx
    have hc : ContinuousAt (fun x : ℝ => (1 - Real.log x)⁻¹) δ :=
      (continuousAt_const.sub (Real.continuousAt_log h.ne')).inv₀ hne
    exact (hc.congr this.symm).continuousWithinAt

/-- The distance from the origin of the image under `Knot.ballSqueeze` of a point at the
distance `e`: it is `1 - 1 / (1 - log (1 - e²))` for `0 ≤ e < 1`, and `e` for `e ≥ 1`. -/
def ballProfile (e : ℝ) : ℝ := max e 1 - invOneSubLog (1 - e ^ 2)

/-- The distance from the origin of the preimage under `Knot.ballSqueeze` of a point at the
distance `r`: it is `√(1 - exp (1 - 1 / (1 - r)))` for `r < 1`, and `r` for `r ≥ 1`. -/
def ballProfileInv (r : ℝ) : ℝ := max r 1 * √(1 - Real.exp 1 * expNegInvGlue (1 - r))

/-- The profile `Knot.ballProfile` is continuous. -/
theorem continuous_ballProfile : Continuous ballProfile := by
  have h : Continuous fun e : ℝ => invOneSubLog (1 - e ^ 2) :=
    continuousOn_invOneSubLog.comp_continuous (by fun_prop) fun e => by
      show 1 - e ^ 2 ≤ 1
      nlinarith [sq_nonneg e]
  exact (continuous_id.max continuous_const).sub h

/-- The inverse profile `Knot.ballProfileInv` is continuous. -/
theorem continuous_ballProfileInv : Continuous ballProfileInv := by
  have h : Continuous expNegInvGlue := expNegInvGlue.contDiff (n := 0) |>.continuous
  unfold ballProfileInv
  fun_prop

/-- The profile `Knot.ballProfile` is the identity on the reals that are at least `1`. -/
theorem ballProfile_of_one_le {e : ℝ} (h : 1 ≤ e) : ballProfile e = e := by
  rw [ballProfile, invOneSubLog_of_nonpos (by nlinarith), max_eq_left h, sub_zero]

/-- The inverse profile `Knot.ballProfileInv` is the identity on the reals that are at least `1`. -/
theorem ballProfileInv_of_one_le {r : ℝ} (h : 1 ≤ r) : ballProfileInv r = r := by
  rw [ballProfileInv, expNegInvGlue.zero_of_nonpos (by linarith), max_eq_left h]
  simp

/-- The profile below `1`. -/
theorem ballProfile_of_lt_one {e : ℝ} (h0 : 0 ≤ e) (h : e < 1) :
    ballProfile e = 1 - (1 - Real.log (1 - e ^ 2))⁻¹ := by
  rw [ballProfile, invOneSubLog_of_pos (by nlinarith), max_eq_right h.le]

/-- The inverse profile below `1`. -/
theorem ballProfileInv_of_lt_one {r : ℝ} (h : r < 1) :
    ballProfileInv r = √(1 - Real.exp (1 - (1 - r)⁻¹)) := by
  have hg : expNegInvGlue (1 - r) = Real.exp (-(1 - r)⁻¹) := by
    rw [expNegInvGlue, if_neg (by linarith)]
  rw [ballProfileInv, max_eq_right h.le, one_mul, hg, ← Real.exp_add, ← sub_eq_add_neg]

/-- The profile takes `[0, 1)` into `[0, 1)`. -/
theorem ballProfile_mem_Ico {e : ℝ} (h0 : 0 ≤ e) (h : e < 1) : ballProfile e ∈ Ico (0 : ℝ) 1 := by
  have hδ : 0 < 1 - e ^ 2 := by nlinarith
  have hl : Real.log (1 - e ^ 2) ≤ 0 := Real.log_nonpos hδ.le (by nlinarith [sq_nonneg e])
  have h1 : 1 ≤ 1 - Real.log (1 - e ^ 2) := by linarith
  have h2 : 0 < (1 - Real.log (1 - e ^ 2))⁻¹ := inv_pos.2 (by linarith)
  have h3 : (1 - Real.log (1 - e ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  rw [ballProfile_of_lt_one h0 h]
  constructor <;> linarith

/-- The inverse profile takes `[0, 1)` into `[0, 1)`. -/
theorem ballProfileInv_mem_Ico {r : ℝ} (h0 : 0 ≤ r) (h : r < 1) :
    ballProfileInv r ∈ Ico (0 : ℝ) 1 := by
  rw [ballProfileInv_of_lt_one h]
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have : 0 < Real.exp (1 - (1 - r)⁻¹) := Real.exp_pos _
  calc √(1 - Real.exp (1 - (1 - r)⁻¹)) < √1 := Real.sqrt_lt_sqrt (by
          have h1 : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
          have : Real.exp (1 - (1 - r)⁻¹) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          linarith) (by linarith)
    _ = 1 := Real.sqrt_one

/-- The profile `Knot.ballProfile` is non-negative on the non-negative reals. -/
theorem ballProfile_nonneg {e : ℝ} (h0 : 0 ≤ e) : 0 ≤ ballProfile e := by
  rcases lt_or_ge e 1 with h | h
  · exact (ballProfile_mem_Ico h0 h).1
  · rw [ballProfile_of_one_le h]
    exact h0

/-- The inverse profile `Knot.ballProfileInv` is non-negative. -/
theorem ballProfileInv_nonneg (r : ℝ) : 0 ≤ ballProfileInv r :=
  mul_nonneg (le_max_of_le_right zero_le_one) (Real.sqrt_nonneg _)

/-- The inverse profile undoes the profile. -/
theorem ballProfileInv_ballProfile {e : ℝ} (h0 : 0 ≤ e) : ballProfileInv (ballProfile e) = e := by
  rcases lt_or_ge e 1 with h | h
  · have hm := ballProfile_mem_Ico h0 h
    have hδ : 0 < 1 - e ^ 2 := by nlinarith
    rw [ballProfileInv_of_lt_one hm.2, ballProfile_of_lt_one h0 h]
    have : 1 - (1 - (1 - (1 - Real.log (1 - e ^ 2))⁻¹))⁻¹ = Real.log (1 - e ^ 2) := by
      rw [sub_sub_cancel, inv_inv]
      ring
    rw [this, Real.exp_log hδ, sub_sub_cancel, Real.sqrt_sq h0]
  · rw [ballProfile_of_one_le h, ballProfileInv_of_one_le h]

/-- The profile undoes the inverse profile. -/
theorem ballProfile_ballProfileInv {r : ℝ} (h0 : 0 ≤ r) : ballProfile (ballProfileInv r) = r := by
  rcases lt_or_ge r 1 with h | h
  · have hm := ballProfileInv_mem_Ico h0 h
    have h1 : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
    have hexp : Real.exp (1 - (1 - r)⁻¹) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [ballProfile_of_lt_one hm.1 hm.2, ballProfileInv_of_lt_one h,
      Real.sq_sqrt (by linarith), sub_sub_cancel, Real.log_exp, sub_sub_cancel, inv_inv]
    ring
  · rw [ballProfileInv_of_one_le h, ballProfile_of_one_le h]

/-- The profile `Knot.ballProfile` vanishes at `0`. -/
theorem ballProfile_zero : ballProfile 0 = 0 := by
  rw [ballProfile_of_lt_one le_rfl one_pos]
  simp

/-- The inverse profile `Knot.ballProfileInv` vanishes at `0`. -/
theorem ballProfileInv_zero : ballProfileInv 0 = 0 := by
  have h := ballProfileInv_ballProfile (le_refl (0 : ℝ))
  rwa [ballProfile_zero] at h

/-- The profile is positive at positive distances. -/
theorem ballProfile_pos {e : ℝ} (h0 : 0 < e) : 0 < ballProfile e := by
  refine lt_of_le_of_ne (ballProfile_nonneg h0.le) fun hz => ?_
  have h := ballProfileInv_ballProfile h0.le
  rw [← hz, ballProfileInv_zero] at h
  exact h0.ne h

/-! ### The homeomorphism -/

/-- The homeomorphism of `ℝ³` which fixes every point of norm at least `1` and moves the point at
the distance `e < 1` from the origin, along its ray, to the distance `Knot.ballProfile e`. -/
def ballSqueeze : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := radialMap ballProfile
  invFun := radialMap ballProfileInv
  left_inv := radialMap_radialMap ballProfileInv_zero (fun _ h => ballProfile_nonneg h)
    fun _ h => ballProfileInv_ballProfile h
  right_inv := radialMap_radialMap ballProfile_zero (fun e _ => ballProfileInv_nonneg e)
    fun _ h => ballProfile_ballProfileInv h
  continuous_toFun := continuous_radialMap continuous_ballProfile ballProfile_zero
  continuous_invFun := continuous_radialMap continuous_ballProfileInv ballProfileInv_zero

/-- The homeomorphism `Knot.ballSqueeze` moves a point `p` along its ray to the distance
`Knot.ballProfile ‖p‖` from the origin. -/
theorem ballSqueeze_apply (p : EuclideanSpace ℝ (Fin 3)) :
    ballSqueeze p = (ballProfile ‖p‖ * ‖p‖⁻¹) • p := rfl

/-- The homeomorphism `Knot.ballSqueeze` fixes the points of norm at least `1`. -/
theorem ballSqueeze_of_one_le_norm {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ ‖p‖) :
    ballSqueeze p = p := by
  rw [ballSqueeze_apply, ballProfile_of_one_le h, mul_inv_cancel₀ (by linarith), one_smul]

/-- The norm of the image of a point under `Knot.ballSqueeze`. -/
theorem norm_ballSqueeze (p : EuclideanSpace ℝ (Fin 3)) : ‖ballSqueeze p‖ = ballProfile ‖p‖ := by
  by_cases hp : p = 0
  · subst hp
    simp [ballSqueeze_apply, ballProfile_zero]
  · exact (norm_radialMap hp).trans (abs_of_nonneg (ballProfile_nonneg (norm_nonneg p)))

/-- The homeomorphism `Knot.ballSqueeze` maps the closed unit ball into itself. -/
theorem norm_ballSqueeze_le_one {p : EuclideanSpace ℝ (Fin 3)} (h : ‖p‖ ≤ 1) :
    ‖ballSqueeze p‖ ≤ 1 := by
  rw [norm_ballSqueeze]
  rcases h.lt_or_eq with h | h
  · exact (ballProfile_mem_Ico (norm_nonneg p) h).2.le
  · rw [h, ballProfile_of_one_le le_rfl]

end Knot
