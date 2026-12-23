/-
Turns of a coordinate plane, and the track of a link that is turned.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Turns of a coordinate plane

The turn of the plane of the coordinates `0` and `2` of `ℝ³` and of `ℝ⁴` commutes with the inverse
stereographic projection, so turning a link by an angle that grows with the height gives a link
cobordism of `ℝ³` that is no product.  The angle is a smooth function of the square of the radius
of the shell `(1 + t) / 2`, zero near the bottom and one from some height below the top on, and it
is not symmetric in the height.

## Main definitions

* `FoamCat.PlaneTurn.turn θ`: the turn, as a linear map of `ℝⁿ`, `3 ≤ n`.
* `FoamCat.PlaneTurn.angle t`: the angle at height `t`.
* `FoamCat.PlaneTurn.track K`: the link cobordism swept out by the turned link.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Real

noncomputable section

namespace FoamCat.PlaneTurn

variable {m : ℕ}

/-- The coordinates `2` and `0` differ. -/
theorem two_ne_zero' : (2 : Fin (m + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this

/-- The turn of the plane of the coordinates `0` and `2` by the angle `θ`. -/
def turn (θ : ℝ) : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) :=
  let p (i : Fin (m + 3)) : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  let e (i : Fin (m + 3)) : EuclideanSpace ℝ (Fin (m + 3)) := EuclideanSpace.single i 1
  ContinuousLinearMap.id ℝ _ + (cos θ - 1) • ((p 0).smulRight (e 0) + (p 2).smulRight (e 2)) +
    sin θ • ((p 0).smulRight (e 2) - (p 2).smulRight (e 0))

/-- The coordinates of a turned point. -/
theorem turn_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin (m + 3))) (j : Fin (m + 3)) :
    turn θ x j = if j = 0 then cos θ * x 0 - sin θ * x 2
      else if j = 2 then sin θ * x 0 + cos θ * x 2 else x j := by
  have h20 : (2 : Fin (m + 3)) ≠ 0 := two_ne_zero'
  simp only [turn, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  split_ifs with h0 h2 h2 <;> subst_vars <;> simp_all <;> ring

/-- The turn by zero is the identity. -/
theorem turn_zero (x : EuclideanSpace ℝ (Fin (m + 3))) : turn 0 x = x := by
  ext j
  rw [turn_apply]
  split_ifs with h0 h2 <;> subst_vars <;> simp

/-- Opposite turns cancel. -/
theorem turn_neg_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin (m + 3))) : turn (-θ) (turn θ x) = x := by
  have h20 : (2 : Fin (m + 3)) ≠ 0 := two_ne_zero'
  have hs := sin_sq_add_cos_sq θ
  ext j
  rw [turn_apply]
  simp only [turn_apply, h20, if_true, if_false, cos_neg, sin_neg]
  split_ifs with h0 h2
  · subst h0
    linear_combination (x 0) * hs
  · subst h2
    linear_combination (x 2) * hs
  · rfl

/-- Opposite turns cancel, in the other order. -/
theorem turn_turn_neg (θ : ℝ) (x : EuclideanSpace ℝ (Fin (m + 3))) : turn θ (turn (-θ) x) = x := by
  simpa using turn_neg_turn (-θ) x

/-- A turn is injective. -/
theorem turn_injective (θ : ℝ) :
    Function.Injective (turn θ : EuclideanSpace ℝ (Fin (m + 3)) → _) :=
  Function.LeftInverse.injective (turn_neg_turn θ)

/-- A turn keeps inner products. -/
theorem inner_turn (θ : ℝ) (x y : EuclideanSpace ℝ (Fin (m + 3))) :
    ⟪turn θ x, turn θ y⟫ = ⟪x, y⟫ := by
  have hs := sin_sq_add_cos_sq θ
  have h20 : (2 : Fin (m + 3)) ≠ 0 := two_ne_zero'
  rw [PiLp.inner_apply, PiLp.inner_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_add (0 : Fin (m + 3)) 2 h20.symm ?_ (by simp) (by simp)]
  · simp [turn_apply, h20]
    linear_combination (x 0 * y 0 + x 2 * y 2) * hs
  · rintro j - ⟨h0, h2⟩
    simp [turn_apply, h0, h2]

/-- A turn keeps the norm. -/
theorem norm_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin (m + 3))) : ‖turn θ x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_turn]

/-- The turn is smooth in the angle and the point. -/
theorem contDiff_turn :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin (m + 3)) => turn q.1 q.2 := by
  have h : ContDiff ℝ ∞ (turn : ℝ → EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] _) := by
    unfold turn
    exact (contDiff_const.add ((contDiff_cos.sub contDiff_const).smul contDiff_const)).add
      (contDiff_sin.smul contDiff_const)
  exact (h.comp contDiff_fst).clm_apply contDiff_snd

/-- Turning commutes with the inverse stereographic projection. -/
theorem stereoInv_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (Knot.stereoInv (turn (m := 0) θ x) : EuclideanSpace ℝ (Fin 4)) =
      turn (m := 1) θ (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
  have hn : ‖turn (m := 0) θ x‖ = ‖x‖ := norm_turn θ x
  rw [Knot.stereoInv_coe, Knot.stereoInv_coe, hn, map_smul]
  congr 1
  ext j
  rw [turn_apply]
  fin_cases j <;> simp [Knot.stereoVec, turn_apply, hn] <;> ring

/-- The angle in the square `u` of the radius. -/
def angleSq (u : ℝ) : ℝ := smoothTransition (5 * u - 2)

/-- The angle at height `t`: that of the square of the radius `(1 + t) / 2`, cut off below. -/
def angle (t : ℝ) : ℝ := angleSq (((1 + t) / 2) ^ 2 * smoothTransition (1 + t))

/-- The angle in the square of the radius is smooth. -/
theorem contDiff_angleSq : ContDiff ℝ ∞ angleSq :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The angle is smooth. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_angleSq.comp ((((contDiff_const.add contDiff_id).div_const 2).pow 2).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)))

/-- On the unit interval the angle is that of the square of the radius. -/
theorem angle_eq {t : ℝ} (ht : 0 ≤ t) : angle t = angleSq (((1 + t) / 2) ^ 2) := by
  rw [angle, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Up to the height `1/5` the angle is zero. -/
theorem angle_of_le {t : ℝ} (ht : t ≤ 1 / 5) : angle t = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  rcases le_total (1 + t) 0 with h | h
  · rw [smoothTransition.zero_of_nonpos h]
    norm_num
  · have h1 : ((1 + t) / 2) ^ 2 ≤ (3 / 5) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [smoothTransition.le_one (1 + t), smoothTransition.nonneg (1 + t),
      sq_nonneg ((1 + t) / 2)]

/-- From the height `4/5` on the angle is one. -/
theorem angle_of_ge {t : ℝ} (ht : 4 / 5 ≤ t) : angle t = 1 := by
  rw [angle_eq (by linarith)]
  exact smoothTransition.one_of_one_le (by nlinarith)

/-- The link turned by the angle of the height `t`. -/
def family {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (t : ℝ) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  K.map (turn (m := 0) (angle t)) (turn (m := 0) (angle t)).contMDiff (turn_injective _)
    fun x => by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      exact turn_injective _

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The points of the turned link. -/
@[simp] theorem family_apply (t : ℝ) (i : Fin n) (s : ℝ) :
    family K t i s = turn (m := 0) (angle t) (K i s) := rfl

/-- A point lies on the turned link when turned back it lies on the link. -/
theorem mem_family_iff (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (family K t).carrier ↔ ∃ i s, K i s = turn (m := 0) (-angle t) x := by
  rw [Knot.Link.carrier, Set.mem_iUnion]
  refine exists_congr fun i => exists_congr fun s => ?_
  rw [family_apply]
  exact ⟨fun h => by rw [← h, turn_neg_turn], fun h => by rw [h, turn_turn_neg]⟩

/-- Turned links depend smoothly on the height. -/
theorem contDiff_family (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => family K p.1 i p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((angle p.1, K i p.2) : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (contDiff_angle.comp contDiff_fst).prodMk ((K.contDiff i).comp contDiff_snd)
  have e := (contDiff_turn (m := 0)).comp h
  simpa only [family_apply, Function.comp_def] using e

/-- The link cobordism swept out by the turned link, from the link to the link turned by one. -/
def track : Knot.LinkCobordism (family K 0) (family K 1) :=
  Knot.LinkCobordism.ofFamily (family K) (contDiff_family K) (ε := 1 / 5) (by norm_num)
    (fun t ht => Knot.Link.ext fun i s => by
      rw [family_apply, family_apply, angle_of_le ht.le, angle_of_le (by norm_num)])
    fun t ht => Knot.Link.ext fun i s => by
      rw [family_apply, family_apply, angle_of_ge (by linarith), angle_of_ge (by norm_num)]

/-- The velocity of the turned link is the turned velocity. -/
theorem deriv_family (t : ℝ) (i : Fin n) (s : ℝ) :
    deriv (family K t i) s = turn (m := 0) (angle t) (deriv (K i) s) :=
  ((turn (m := 0) (angle t)).hasFDerivAt.comp_hasDerivAt s
    ((K.contDiff i).differentiable (by simp) s).hasDerivAt).deriv

end FoamCat.PlaneTurn

end
