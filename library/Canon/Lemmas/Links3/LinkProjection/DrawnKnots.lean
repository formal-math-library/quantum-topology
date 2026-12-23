/-
Small links over plane curves with few maxima and minima.
-/
import Canon.Lemmas.Knot.BridgeSum
import Canon.Lemmas.Links3.Knot.GraphKnot
import Canon.Lemmas.Links3.LinkProjection.IrregularLinks
import Canon.Published3.Knot.RegularProjection

/-!
# Links over plane curves with few maxima and minima

The height in the plane is the second coordinate.

* `Published3.LinkProjection.standingEight`: the knot `t ↦ (sin t cos t, cos t, sin t)` over a
  figure eight that stands upright: one maximum, one minimum and one crossing between them.
* `Published3.LinkProjection.standingCusp`: the knot `t ↦ (sin³ t, cos t, sin t)` over a curve with
  a cusp at its top and one at its bottom.
* `Published3.LinkProjection.flatCircle`: the knot `t ↦ (cos t, 2 sin t - sin² t, sin t)` over an
  embedded curve whose top is a degenerate maximum of the height.
* `Published3.LinkProjection.steppedCircles`: two circles side by side, one higher than the other.
* The standard trivial links `Knot.unlink n`: circles side by side, all at the same height.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.LinkProjection

open Knot

/-- The heights of the points of three sets in the plane are pairwise different if this holds in
each set and between any two of them. -/
theorem injective_heights {A B C : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : ∀ p ∈ A, ∀ q ∈ A, p 1 = q 1 → p = q) (hB : ∀ p ∈ B, ∀ q ∈ B, p 1 = q 1 → p = q)
    (hC : ∀ p ∈ C, ∀ q ∈ C, p 1 = q 1 → p = q) (hAB : ∀ p ∈ A, ∀ q ∈ B, p 1 ≠ q 1)
    (hAC : ∀ p ∈ A, ∀ q ∈ C, p 1 ≠ q 1) (hBC : ∀ p ∈ B, ∀ q ∈ C, p 1 ≠ q 1) :
    Function.Injective (Sum.elim (fun p : A => p.1 1)
      (Sum.elim (fun p : B => p.1 1) fun p : C => p.1 1)) := by
  refine Function.Injective.sumElim (fun p q h => Subtype.ext (hA p p.2 q q.2 h))
    (Function.Injective.sumElim (fun p q h => Subtype.ext (hB p p.2 q q.2 h))
      (fun p q h => Subtype.ext (hC p p.2 q q.2 h)) fun p q => hBC p p.2 q q.2) ?_
  rintro p (q | q)
  · exact hAB p p.2 q q.2
  · exact hAC p p.2 q q.2

/-- The cosine has a local minimum exactly at the points where its value is `-1`. -/
theorem isLocalMin_cos_iff (t : ℝ) : IsLocalMin (fun s => Real.cos s) t ↔ Real.cos t = -1 := by
  have h := isLocalMin_iff_of_nondegenerate Real.hasDerivAt_cos
    (fun s => (Real.hasDerivAt_sin s).neg)
    (fun s hs hs' => by nlinarith [Real.sin_sq_add_cos_sq s]) t
  refine h.trans ?_
  have h1 := Real.sin_sq_add_cos_sq t
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : Real.sin t = 0 := by linarith
    rw [h4] at h1
    nlinarith
  · intro h2
    rw [h2] at h1 ⊢
    have h3 : Real.sin t = 0 := by nlinarith
    rw [h3]
    norm_num

/-! ### Curves of the form `t ↦ (h t, cos t, sin t)` -/

section SideGraph

variable {h : ℝ → ℝ}

/-- The curve `t ↦ (h t, cos t, sin t)`. -/
def sideCurve (h : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[h t, Real.cos t, Real.sin t]

theorem hasDerivAt_sideCurve (hh : ContDiff ℝ ∞ h) (t : ℝ) : HasDerivAt (sideCurve h)
    (!₂[deriv h t, -Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hh.differentiable (by simp) t).hasDerivAt
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

/-- The knot `t ↦ (h t, cos t, sin t)`, for a smooth function `h` of period `2π`. -/
def sideKnot (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hp : Function.Periodic h (2 * Real.pi)) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => sideCurve h)
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact hh
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin)
    (fun _ t => by simp only [sideCurve, Real.cos_add_two_pi, Real.sin_add_two_pi, hp t])
    (fun _ t => by
      rw [(hasDerivAt_sideCurve hh t).deriv]
      intro h0
      have h1 : -Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
      have h2 : Real.cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun i j _ _ hst => ⟨Subsingleton.elim i j, exists_int_sub_eq_of_cos_eq_of_sin_eq
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hst)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst)⟩)

variable (hh : ContDiff ℝ ∞ h) (hp : Function.Periodic h (2 * Real.pi))

theorem sideKnot_apply (i : Fin 1) (t : ℝ) :
    sideKnot h hh hp i t = !₂[h t, Real.cos t, Real.sin t] := rfl

theorem shadow_sideKnot (i : Fin 1) (t : ℝ) :
    shadow (sideKnot h hh hp) i t = !₂[h t, Real.cos t] := rfl

theorem deriv_shadow_sideKnot (i : Fin 1) (t : ℝ) :
    deriv (shadow (sideKnot h hh hp) i) t = !₂[deriv h t, -Real.sin t] :=
  deriv_vertProj_mk (hasDerivAt_sideCurve hh t)

/-- Two points of the curve `t ↦ (h t, cos t, sin t)` over the same point of the plane lie at
opposite heights. -/
theorem sin_eq_neg_sin {i j : Fin 1} {s t : ℝ}
    (hst : shadow (sideKnot h hh hp) i s = shadow (sideKnot h hh hp) j t)
    (hne : sideKnot h hh hp i s ≠ sideKnot h hh hp j t) : Real.sin s = -Real.sin t := by
  obtain ⟨h1, h2⟩ : h s = h t ∧ Real.cos s = Real.cos t := mk_eq_mk_iff.1 hst
  have h3 : Real.sin s ^ 2 = Real.sin t ^ 2 := by
    have h4 := Real.sin_sq_add_cos_sq s
    have h5 := Real.sin_sq_add_cos_sq t
    rw [h2] at h4
    linarith
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h3).resolve_left fun h4 => hne ?_
  rw [sideKnot_apply, sideKnot_apply, h1, h2, h4]

include hp in
/-- Where the cosine is `±1`, the curve is at the parameter `0` or `π`. -/
theorem apply_eq_of_cos_eq {a t : ℝ} (h1 : Real.cos t = Real.cos a) (h2 : Real.sin a = 0) :
    h t = h a := by
  obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq h1 (by
    have h3 := Real.sin_sq_add_cos_sq t
    have h4 := Real.sin_sq_add_cos_sq a
    rw [h1] at h3
    rw [h2] at h4 ⊢
    nlinarith : Real.sin t = Real.sin a)
  rw [show t = a + k * (2 * Real.pi) by linarith, hp.int_mul k a]

/-- The knot `t ↦ (h t, cos t, sin t)` has its only drawn maximum at the parameter `0`. -/
theorem shadow_sideKnot_of_isLocalMax {i : Fin 1} {t : ℝ}
    (ht : IsLocalMax (fun s => shadow (sideKnot h hh hp) i s 1) t) :
    shadow (sideKnot h hh hp) i t = !₂[h 0, 1] := by
  have h1 : Real.cos t = 1 := (isLocalMax_cos_iff t).1 ht
  rw [shadow_sideKnot, h1, apply_eq_of_cos_eq hp (h1.trans Real.cos_zero.symm) Real.sin_zero]

/-- The knot `t ↦ (h t, cos t, sin t)` has its only drawn minimum at the parameter `π`. -/
theorem shadow_sideKnot_of_isLocalMin {i : Fin 1} {t : ℝ}
    (ht : IsLocalMin (fun s => shadow (sideKnot h hh hp) i s 1) t) :
    shadow (sideKnot h hh hp) i t = !₂[h Real.pi, -1] := by
  have h1 : Real.cos t = -1 := (isLocalMin_cos_iff t).1 ht
  rw [shadow_sideKnot, h1, apply_eq_of_cos_eq hp (h1.trans Real.cos_pi.symm) Real.sin_pi]

/-- The critical points of the cosine are non-degenerate. -/
theorem cos_nondegenerate (t : ℝ) (h : deriv (fun s => Real.cos s) t = 0) :
    deriv (deriv fun s => Real.cos s) t ≠ 0 := by
  rw [deriv_deriv_eq Real.hasDerivAt_cos fun s => (Real.hasDerivAt_sin s).neg]
  rw [Real.deriv_cos] at h
  intro h1
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- At most two points of the knot `t ↦ (h t, cos t, sin t)` lie over a point of the plane. -/
theorem isDoublePoint_sideKnot {p : EuclideanSpace ℝ (Fin 2)}
    (hmp : p ∈ multiplePoints (sideKnot h hh hp)) : IsDoublePoint (sideKnot h hh hp) p := by
  obtain ⟨i, j, s, t, rfl, h2, h3⟩ := mem_crossings_vertProj_iff.1 hmp
  have h4 := sin_eq_neg_sin hh hp h2.symm h3
  have h5 : pointsOver (sideKnot h hh hp) (Diagram.vertProj (sideKnot h hh hp i s)) =
      {sideKnot h hh hp i s, sideKnot h hh hp j t} := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.1 hx
      by_cases h6 : sideKnot h hh hp k u = sideKnot h hh hp i s
      · exact Or.inl h6
      · right
        have h7 := sin_eq_neg_sin hh hp hx' h6
        obtain ⟨h8, h9⟩ : h u = h t ∧ Real.cos u = Real.cos t :=
          mk_eq_mk_iff.1 (hx'.trans h2.symm)
        rw [Set.mem_singleton_iff, sideKnot_apply, sideKnot_apply, h8, h9, h7, h4, neg_neg]
    · rintro (rfl | rfl)
      · exact ⟨Set.mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩
      · exact ⟨Set.mem_iUnion.2 ⟨j, t, rfl⟩, h2⟩
  rw [IsDoublePoint, h5, Set.encard_pair h3]

end SideGraph

/-! ### The standing figure eight -/

theorem hasDerivAt_sin_mul_cos (t : ℝ) :
    HasDerivAt (fun t => Real.sin t * Real.cos t) (Real.cos t ^ 2 - Real.sin t ^ 2) t :=
  ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)

/-- The knot `t ↦ (sin t cos t, cos t, sin t)` over a standing figure eight. -/
def standingEight : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  sideKnot (fun t => Real.sin t * Real.cos t) (Real.contDiff_sin.mul Real.contDiff_cos)
    fun t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem shadow_standingEight (i : Fin 1) (t : ℝ) :
    shadow standingEight i t = !₂[Real.sin t * Real.cos t, Real.cos t] := rfl

/-- Where two branches of the standing figure eight cross, the cosine vanishes. -/
theorem cos_eq_zero_of_cross {i j : Fin 1} {s t : ℝ}
    (hst : shadow standingEight i s = shadow standingEight j t)
    (hne : standingEight i s ≠ standingEight j t) :
    Real.cos s = 0 ∧ Real.cos t = 0 ∧ Real.sin s = -Real.sin t := by
  have h3 : Real.sin s = -Real.sin t := sin_eq_neg_sin _ _ hst hne
  obtain ⟨h1, h2⟩ : Real.sin s * Real.cos s = Real.sin t * Real.cos t ∧ Real.cos s = Real.cos t :=
    mk_eq_mk_iff.1 hst
  have h4 : Real.sin t ≠ 0 := by
    intro h4
    refine hne ?_
    show (!₂[Real.sin s * Real.cos s, Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.sin t * Real.cos t, Real.cos t, Real.sin t]
    rw [h1, h2, h3, h4, neg_zero]
  have h5 : Real.cos t = 0 := by
    rw [h3, h2] at h1
    have h6 : Real.sin t * Real.cos t = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left h4
  exact ⟨h2.trans h5, h5, h3⟩

/-- The standing figure eight crosses itself at the origin alone. -/
theorem multiplePoints_standingEight : multiplePoints standingEight = {!₂[0, 0]} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · intro hp
    obtain ⟨i, j, s, t, rfl, h2, h3⟩ := mem_crossings_vertProj_iff.1 hp
    have h4 := (cos_eq_zero_of_cross h2.symm h3).1
    show (!₂[Real.sin s * Real.cos s, Real.cos s] : EuclideanSpace ℝ (Fin 2)) = _
    rw [h4, mul_zero]
  · rintro rfl
    refine mem_crossings_vertProj_iff.2 ⟨0, 0, Real.pi / 2, -(Real.pi / 2), ?_, ?_, fun h => ?_⟩
    · show (!₂[Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2), Real.cos (Real.pi / 2)] :
        EuclideanSpace ℝ (Fin 2)) = _
      rw [Real.cos_pi_div_two, mul_zero]
    · show (!₂[Real.sin (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2)), Real.cos (-(Real.pi / 2))] :
        EuclideanSpace ℝ (Fin 2)) = _
      rw [Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    · have h1 : Real.sin (Real.pi / 2) = Real.sin (-(Real.pi / 2)) :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      rw [Real.sin_neg, Real.sin_pi_div_two] at h1
      norm_num at h1

theorem isRegular_standingEight : IsRegular standingEight := by
  have hd : ∀ (i : Fin 1) t, deriv (shadow standingEight i) t =
      !₂[Real.cos t ^ 2 - Real.sin t ^ 2, -Real.sin t] := fun i t => by
    rw [← (hasDerivAt_sin_mul_cos t).deriv]
    exact deriv_shadow_sideKnot _ _ i t
  refine ⟨fun i t h => ?_, ?_, fun p hp => ⟨isDoublePoint_sideKnot _ _ hp, ?_⟩⟩
  · rw [hd, ← mk_zero_zero] at h
    obtain ⟨h1, h2⟩ := mk_eq_mk_iff.1 h
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [multiplePoints_standingEight]
    exact Set.finite_singleton _
  · intro i j s t h1 h2 h3
    obtain ⟨h4, h5, h6⟩ := cos_eq_zero_of_cross (h1.trans h2.symm) h3
    rw [hd, hd]
    refine linearIndependent_of_det_ne_zero fun h7 => ?_
    have h8 := Real.sin_sq_add_cos_sq t
    rw [h5] at h8
    rw [h4, h5, h6] at h7
    have h9 : Real.sin t = 0 := by nlinarith
    rw [h9] at h8
    norm_num at h8

/-! ### The standing curve with two cusps -/

/-- The knot `t ↦ (sin³ t, cos t, sin t)`. -/
def standingCusp : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  sideKnot (fun t => Real.sin t ^ 3) (Real.contDiff_sin.pow 3)
    fun t => by simp only [Real.sin_add_two_pi]

theorem multiplePoints_standingCusp : multiplePoints standingCusp = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, j, s, t, rfl, h2, h3⟩ := mem_crossings_vertProj_iff.1 hp
  obtain ⟨h4, h5⟩ : Real.sin t ^ 3 = Real.sin s ^ 3 ∧ Real.cos t = Real.cos s :=
    mk_eq_mk_iff.1 h2
  have h6 : Real.sin t = Real.sin s := (Odd.strictMono_pow (by decide : Odd 3)).injective h4
  refine h3 ?_
  show (!₂[Real.sin s ^ 3, Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 3)) =
    !₂[Real.sin t ^ 3, Real.cos t, Real.sin t]
  rw [h5, h6]

theorem not_isRegular_standingCusp : ¬ IsRegular standingCusp := by
  intro h
  refine h.1 0 0 ?_
  have h1 : deriv (fun t => Real.sin t ^ 3) 0 = 0 := by
    have h2 := ((Real.hasDerivAt_sin 0).fun_pow 3).deriv
    rw [h2, Real.sin_zero]
    norm_num
  rw [show deriv (shadow standingCusp 0) 0 = _ from deriv_shadow_sideKnot _ _ 0 0, h1,
    Real.sin_zero, neg_zero]
  exact mk_zero_zero

/-! ### An embedded curve with a flat top -/

/-- The curve `t ↦ (cos t, 2 sin t - sin² t, sin t)`. -/
def flatCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, 2 * Real.sin t - Real.sin t ^ 2, Real.sin t]

theorem hasDerivAt_flatCurve (t : ℝ) : HasDerivAt flatCurve
    (!₂[-Real.sin t, 2 * Real.cos t * (1 - Real.sin t), Real.cos t] : EuclideanSpace ℝ (Fin 3))
    t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_flatTop t
  · exact Real.hasDerivAt_sin t

/-- The knot `t ↦ (cos t, 2 sin t - sin² t, sin t)`. -/
def flatCircle : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => flatCurve)
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact Real.contDiff_cos
      · exact (contDiff_const.mul Real.contDiff_sin).sub (Real.contDiff_sin.pow 2)
      · exact Real.contDiff_sin)
    (fun _ t => by simp only [flatCurve, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun _ t => by
      rw [(hasDerivAt_flatCurve t).deriv]
      intro h0
      have h1 : -Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      have h2 : Real.cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun i j _ _ hst => ⟨Subsingleton.elim i j, exists_int_sub_eq_of_cos_eq_of_sin_eq
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hst)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst)⟩)

theorem shadow_flatCircle (i : Fin 1) (t : ℝ) :
    shadow flatCircle i t = !₂[Real.cos t, 2 * Real.sin t - Real.sin t ^ 2] := rfl

theorem shadow_flatCircle_of_isLocalMax {i : Fin 1} {t : ℝ}
    (ht : IsLocalMax (fun s => shadow flatCircle i s 1) t) :
    shadow flatCircle i t = !₂[0, 1] := by
  have h1 : Real.sin t = 1 := (isLocalMax_height_flatTopKnot_iff t).1 ht
  have h2 := Real.sin_sq_add_cos_sq t
  rw [h1] at h2
  have h3 : Real.cos t = 0 := by nlinarith
  rw [shadow_flatCircle, h1, h3]
  norm_num

theorem shadow_flatCircle_of_isLocalMin {i : Fin 1} {t : ℝ}
    (ht : IsLocalMin (fun s => shadow flatCircle i s 1) t) :
    shadow flatCircle i t = !₂[0, -3] := by
  have h1 : Real.sin t = -1 := (isLocalMin_height_flatTopKnot_iff t).1 ht
  have h2 := Real.sin_sq_add_cos_sq t
  rw [h1] at h2
  have h3 : Real.cos t = 0 := by nlinarith
  rw [shadow_flatCircle, h1, h3]
  norm_num

/-- The critical point of the height at the top of the flat circle is degenerate. -/
theorem flatCircle_degenerate :
    ¬ (deriv (fun s => shadow flatCircle 0 s 1) (Real.pi / 2) = 0 →
      deriv (deriv fun s => shadow flatCircle 0 s 1) (Real.pi / 2) ≠ 0) := by
  intro h
  have h1 : deriv (fun s => 2 * Real.sin s - Real.sin s ^ 2) (Real.pi / 2) = 0 →
      deriv (deriv fun s => 2 * Real.sin s - Real.sin s ^ 2) (Real.pi / 2) ≠ 0 := h
  rw [(hasDerivAt_flatTop _).deriv, deriv_deriv_eq hasDerivAt_flatTop hasDerivAt_deriv_flatTop,
    Real.sin_pi_div_two] at h1
  norm_num at h1

theorem multiplePoints_flatCircle : multiplePoints flatCircle = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, j, s, t, rfl, h2, h3⟩ := mem_crossings_vertProj_iff.1 hp
  obtain ⟨h4, h5⟩ : Real.cos t = Real.cos s ∧
      2 * Real.sin t - Real.sin t ^ 2 = 2 * Real.sin s - Real.sin s ^ 2 := mk_eq_mk_iff.1 h2
  have h6 : Real.sin t = Real.sin s := by
    have h7 : (Real.sin t - Real.sin s) * (2 - Real.sin t - Real.sin s) = 0 := by linarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · linarith
    · linarith [Real.sin_le_one t, Real.sin_le_one s]
  refine h3 ?_
  show (!₂[Real.cos s, 2 * Real.sin s - Real.sin s ^ 2, Real.sin s] : EuclideanSpace ℝ (Fin 3)) =
    !₂[Real.cos t, 2 * Real.sin t - Real.sin t ^ 2, Real.sin t]
  rw [h4, h6]

/-- A link whose projection is immersed and has no multiple points has a regular projection. -/
theorem isRegular_of_multiplePoints_eq_empty {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : ∀ i t, deriv (shadow L i) t ≠ 0) (h0 : multiplePoints L = ∅) : IsRegular L :=
  ⟨h, h0 ▸ Set.finite_empty, fun p hp => absurd (h0 ▸ hp) (Set.notMem_empty p)⟩

theorem isRegular_flatCircle : IsRegular flatCircle := by
  refine isRegular_of_multiplePoints_eq_empty (fun i t h => ?_) multiplePoints_flatCircle
  rw [show deriv (shadow flatCircle i) t = _ from deriv_vertProj_mk (hasDerivAt_flatCurve t),
    ← mk_zero_zero] at h
  obtain ⟨h1, h2⟩ := mk_eq_mk_iff.1 h
  have h3 := Real.sin_sq_add_cos_sq t
  have h4 : Real.sin t = 0 := by linarith
  rw [h4] at h2 h3
  have h5 : Real.cos t = 0 := by linarith
  rw [h5] at h3
  norm_num at h3

/-! ### Two circles side by side -/

theorem shadow_unlink {n : ℕ} (i : Fin n) (t : ℝ) :
    shadow (unlink n) i t = !₂[3 * (i : ℕ) + Real.cos t, Real.sin t] := rfl

theorem multiplePoints_unlink (n : ℕ) : multiplePoints (unlink n) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, j, s, t, rfl, h2, h3⟩ := mem_crossings_vertProj_iff.1 hp
  obtain ⟨h4, h5⟩ : 3 * ((j : ℕ) : ℝ) + Real.cos t = 3 * (i : ℕ) + Real.cos s ∧
    Real.sin t = Real.sin s := mk_eq_mk_iff.1 h2
  refine h3 ?_
  show (!₂[3 * ((i : ℕ) : ℝ) + Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) =
    !₂[3 * ((j : ℕ) : ℝ) + Real.cos t, Real.sin t, 0]
  rw [h4, h5]

theorem isRegular_unlink (n : ℕ) : IsRegular (unlink n) := by
  refine isRegular_of_multiplePoints_eq_empty (fun i t h => ?_) (multiplePoints_unlink n)
  rw [show deriv (shadow (unlink n) i) t = _ from deriv_vertProj_mk (hasDerivAt_xyCircle _ t),
    ← mk_zero_zero] at h
  obtain ⟨h1, h2⟩ := mk_eq_mk_iff.1 h
  nlinarith [Real.sin_sq_add_cos_sq t]

/-! ### Two circles side by side, one higher than the other -/

/-- The circle `t ↦ (3 i + cos t, i / 2 + sin t, 0)`. -/
def steppedCurve (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * i + Real.cos t, i / 2 + Real.sin t, 0]

theorem hasDerivAt_steppedCurve (i : ℕ) (t : ℝ) : HasDerivAt (steppedCurve i)
    (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact (Real.hasDerivAt_cos t).const_add _
  · exact (Real.hasDerivAt_sin t).const_add _
  · exact hasDerivAt_const t _

theorem steppedCurve_injective {i j : ℕ} {s t : ℝ} (h : steppedCurve i s = steppedCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : 3 * (i : ℝ) + Real.cos s = 3 * j + Real.cos t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : (i : ℝ) / 2 + Real.sin s = j / 2 + Real.sin t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : i = j := by
    have h3 := Real.neg_one_le_cos s
    have h4 := Real.neg_one_le_cos t
    have h5 := Real.cos_le_one s
    have h6 := Real.cos_le_one t
    rcases lt_trichotomy i j with h7 | h7 | h7
    · have h8 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h7
      linarith
    · exact h7
    · have h8 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h7
      linarith
  subst h2
  exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)⟩

/-- The link of the two circles `t ↦ (cos t, sin t, 0)` and `t ↦ (3 + cos t, 1 / 2 + sin t, 0)`. -/
def steppedCircles : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (fun i => steppedCurve i)
    (fun _ => by
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · exact contDiff_const.add Real.contDiff_cos
      · exact contDiff_const.add Real.contDiff_sin
      · exact contDiff_const)
    (fun _ t => by simp only [steppedCurve, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun _ t => by
      rw [(hasDerivAt_steppedCurve _ t).deriv]
      intro h0
      have h1 : -Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      have h2 : Real.cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun _ _ _ _ hst => ⟨Fin.ext (steppedCurve_injective hst).1, (steppedCurve_injective hst).2⟩)

theorem shadow_steppedCircles (i : Fin 2) (t : ℝ) :
    shadow steppedCircles i t = !₂[3 * (i : ℕ) + Real.cos t, (i : ℕ) / 2 + Real.sin t] := rfl

theorem shadow_steppedCircles_of_isLocalMax {i : Fin 2} {t : ℝ}
    (ht : IsLocalMax (fun s => shadow steppedCircles i s 1) t) :
    shadow steppedCircles i t = !₂[3 * ((i : ℕ) : ℝ), ((i : ℕ) : ℝ) / 2 + 1] := by
  have h1 : IsLocalMax (fun s => Real.sin s) t := by
    have h2 : IsLocalMax (fun s => ((i : ℕ) : ℝ) / 2 + Real.sin s) t := ht
    exact h2.mono fun s hs => le_of_add_le_add_left hs
  have h2 := (isLocalMax_sin_iff t).1 h1
  have h3 := Real.sin_sq_add_cos_sq t
  rw [h2] at h3
  have h4 : Real.cos t = 0 := by nlinarith
  rw [shadow_steppedCircles, h2, h4, add_zero]

theorem shadow_steppedCircles_of_isLocalMin {i : Fin 2} {t : ℝ}
    (ht : IsLocalMin (fun s => shadow steppedCircles i s 1) t) :
    shadow steppedCircles i t = !₂[3 * ((i : ℕ) : ℝ), ((i : ℕ) : ℝ) / 2 - 1] := by
  have h1 : IsLocalMin (fun s => Real.sin s) t := by
    have h2 : IsLocalMin (fun s => ((i : ℕ) : ℝ) / 2 + Real.sin s) t := ht
    exact h2.mono fun s hs => le_of_add_le_add_left hs
  have h2 := (isLocalMin_sin_iff t).1 h1
  have h3 := Real.sin_sq_add_cos_sq t
  rw [h2] at h3
  have h4 : Real.cos t = 0 := by nlinarith
  rw [shadow_steppedCircles, h2, h4, add_zero, ← sub_eq_add_neg]

theorem isLocalMax_drawnHeight_steppedCircles (i : Fin 2) :
    IsLocalMax (fun s => shadow steppedCircles i s 1) (Real.pi / 2) := by
  refine Filter.Eventually.of_forall fun s => ?_
  show ((i : ℕ) : ℝ) / 2 + Real.sin s ≤ (i : ℕ) / 2 + Real.sin (Real.pi / 2)
  rw [Real.sin_pi_div_two]
  linarith [Real.sin_le_one s]

theorem steppedCircles_nondegenerate (i : Fin 2) (t : ℝ)
    (h : deriv (fun s => shadow steppedCircles i s 1) t = 0) :
    deriv (deriv fun s => shadow steppedCircles i s 1) t ≠ 0 := by
  have h1 : ∀ s, HasDerivAt (fun s => ((i : ℕ) : ℝ) / 2 + Real.sin s) (Real.cos s) s :=
    fun s => (Real.hasDerivAt_sin s).const_add _
  have h2 : Real.cos t = 0 := (h1 t).deriv.symm.trans h
  have h3 : deriv (deriv fun s => shadow steppedCircles i s 1) t = -Real.sin t :=
    deriv_deriv_eq h1 Real.hasDerivAt_cos t
  rw [h3]
  intro h4
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem multiplePoints_steppedCircles : multiplePoints steppedCircles = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, j, s, t, rfl, h2, h3⟩ := mem_crossings_vertProj_iff.1 hp
  obtain ⟨h4, h5⟩ : 3 * ((j : ℕ) : ℝ) + Real.cos t = 3 * (i : ℕ) + Real.cos s ∧
    ((j : ℕ) : ℝ) / 2 + Real.sin t = (i : ℕ) / 2 + Real.sin s := mk_eq_mk_iff.1 h2
  refine h3 ?_
  show (!₂[3 * ((i : ℕ) : ℝ) + Real.cos s, (i : ℕ) / 2 + Real.sin s, 0] :
    EuclideanSpace ℝ (Fin 3)) = !₂[3 * ((j : ℕ) : ℝ) + Real.cos t, (j : ℕ) / 2 + Real.sin t, 0]
  rw [h4, h5]

theorem isRegular_steppedCircles : IsRegular steppedCircles := by
  refine isRegular_of_multiplePoints_eq_empty (fun i t h => ?_) multiplePoints_steppedCircles
  rw [show deriv (shadow steppedCircles i) t = _ from
    deriv_vertProj_mk (hasDerivAt_steppedCurve _ t), ← mk_zero_zero] at h
  obtain ⟨h1, h2⟩ := mk_eq_mk_iff.1 h
  nlinarith [Real.sin_sq_add_cos_sq t]

end Published3.LinkProjection
