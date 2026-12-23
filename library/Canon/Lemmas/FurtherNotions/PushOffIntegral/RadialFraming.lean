/-
The round unknot with its radial framing: general position of the push-offs and the self-linking
number.
-/
import Canon.Knot.Morse
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.FurtherNotions.PushOffIntegral.RadialCircle

/-!
# The push-offs of the radially framed circle

The push-offs of the round circle in a vertical plane along its radial framing are the concentric
circles of greater radius.  They are Morse knots, none of their critical heights is one of the
circle, and they are not linked with it.

## Main definition

* `Kontsevich.PushOff.radialCopy`: the concentric circle as a knot.

## Main results

* `Kontsevich.PushOff.isPushoff_radialRound`: it is the push-off of the radially framed circle.
* `Kontsevich.PushOff.isMorse_radialCopy`, `Kontsevich.PushOff.height_ne_height_radialCopy`: the
  circle and its push-off are in general position for the height.
* `Kontsevich.PushOff.isSelfLinkingNumber_radialRound`: the self-linking number is zero.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich.PushOff

/-! ### The push-offs -/

/-- Two points of concentric circles around the origin agree only if the radii agree and the
parameters differ by a multiple of the period. -/
theorem smul_roundCurve_injective {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a • roundCurve s = b • roundCurve t) : a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hab : a = b := by
    have h1 := congrArg norm h
    rwa [norm_smul, norm_smul, norm_roundCurve, norm_roundCurve, mul_one, mul_one,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at h1
  subst hab
  exact ⟨rfl, roundCurve_injective (smul_right_injective _ ha.ne' h)⟩

/-- The velocity of a concentric circle. -/
theorem deriv_smul_roundCurve (a s : ℝ) :
    deriv (fun s => a • roundCurve s) s = a • deriv roundCurve s :=
  ((hasDerivAt_roundCurve s).differentiableAt.hasDerivAt.const_smul a).deriv

/-- The circle of radius `1 + ε` around the origin, in the vertical plane of the round unknot. -/
def radialCopy {ε : ℝ} (hε : 0 < ε) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ s => (1 + ε) • roundCurve s)
    (fun _ => contDiff_roundCurve.const_smul _)
    (fun _ s => congrArg ((1 + ε) • ·) (periodic_roundCurve s))
    (fun _ s => by
      rw [deriv_smul_roundCurve]
      exact smul_ne_zero (by linarith) (deriv_roundCurve_ne_zero s))
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      (smul_roundCurve_injective (by linarith) (by linarith) h).2⟩)

/-- A point of the radially framed circle, moved along the framing. -/
theorem shiftPoint_radialRound (a s : ℝ) :
    radialRound.shiftPoint a s = (1 + a) • roundCurve s :=
  congrFun (copy_radialRound a) s

/-- The push-off of the radially framed circle at any distance is the concentric circle. -/
theorem isPushoff_radialRound {ε : ℝ} (hε : 0 < ε) :
    radialRound.IsPushoff ε (radialCopy hε) := by
  refine ⟨hε, fun t => (shiftPoint_radialRound ε t).symm, fun a ha b hb s t h => ?_⟩
  rw [shiftPoint_radialRound, shiftPoint_radialRound] at h
  obtain ⟨h1, h2⟩ := smul_roundCurve_injective (by linarith [ha.1]) (by linarith [hb.1]) h
  exact ⟨by linarith, h2⟩

/-! ### General position -/

/-- The height along the concentric circle. -/
theorem height_radialCopy {ε : ℝ} (hε : 0 < ε) (i : Fin 1) :
    (radialCopy hε).height i = fun s => (1 + ε) * Real.sin s := rfl

/-- The derivative of the height along the concentric circle. -/
theorem deriv_height_radialCopy {ε : ℝ} (hε : 0 < ε) (i : Fin 1) :
    deriv ((radialCopy hε).height i) = fun s => (1 + ε) * Real.cos s := by
  rw [height_radialCopy]
  exact funext fun s => ((Real.hasDerivAt_sin s).const_mul _).deriv

/-- The square of the sine is one where the cosine vanishes. -/
theorem sin_sq_eq_one_of_cos_eq_zero {s : ℝ} (h : Real.cos s = 0) : Real.sin s ^ 2 = 1 := by
  have := Real.sin_sq_add_cos_sq s
  rw [h] at this
  linarith

/-- The concentric circle is a Morse knot. -/
theorem isMorse_radialCopy {ε : ℝ} (hε : 0 < ε) : (radialCopy hε).IsMorse := by
  intro i s h
  rw [deriv_height_radialCopy] at h ⊢
  rw [((Real.hasDerivAt_cos s).const_mul _).deriv]
  intro h'
  have h0 : (1 + ε : ℝ) ≠ 0 := by linarith
  have h1 := sin_sq_eq_one_of_cos_eq_zero ((mul_eq_zero.1 h).resolve_left h0)
  have h2 : Real.sin s = 0 := neg_eq_zero.1 ((mul_eq_zero.1 h').resolve_left h0)
  rw [h2] at h1
  norm_num at h1

/-- No critical height of the circle is a critical height of its push-off. -/
theorem height_ne_height_radialCopy {ε : ℝ} (hε : 0 < ε) {s s' : ℝ}
    (h : deriv (radialRound.toLink.height 0) s = 0)
    (h' : deriv ((radialCopy hε).height 0) s' = 0) :
    radialRound.toLink.height 0 s ≠ (radialCopy hε).height 0 s' := by
  rw [deriv_height_radialCopy] at h'
  have h0 : (1 + ε : ℝ) ≠ 0 := by linarith
  have e1 : Real.sin s ^ 2 = 1 :=
    sin_sq_eq_one_of_cos_eq_zero (by rwa [show radialRound.toLink.height 0 = Real.sin from rfl,
      Real.deriv_sin] at h)
  have e2 := sin_sq_eq_one_of_cos_eq_zero ((mul_eq_zero.1 h').resolve_left h0)
  intro h1
  have h2 : Real.sin s = (1 + ε) * Real.sin s' := h1
  rw [h2, mul_pow, e2] at e1
  nlinarith

/-! ### The self-linking number -/

/-- The velocity of a curve in the plane `y = 0` has vanishing second coordinate. -/
theorem deriv_snd_eq_zero {c : ℝ → ℝ × ℝ × ℝ} (hc : ∀ s, (c s).2.1 = 0) (s : ℝ) :
    (deriv c s).2.1 = 0 := by
  by_cases h : DifferentiableAt ℝ c s
  · have h₁ := GaussLinking.hasDerivAt_c2 h.hasDerivAt
    have h₂ : (fun τ => (c τ).2.1) = fun _ => (0 : ℝ) := funext hc
    rw [h₂] at h₁
    exact h₁.unique (hasDerivAt_const s 0)
  · rw [deriv_zero_of_not_differentiableAt h]
    rfl

/-- The Gauss linking integral of two curves in the plane `y = 0` vanishes. -/
theorem gaussLinking_eq_zero_of_vertical {T : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (h₁ : ∀ s, (c₁ s).2.1 = 0) (h₂ : ∀ t, (c₂ t).2.1 = 0) :
    GaussLinking.gaussLinking T c₁ c₂ = 0 := by
  have h : ∀ s t, GaussLinking.gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) = 0 := by
    intro s t
    have e₁ := deriv_snd_eq_zero h₁ s
    have e₂ := deriv_snd_eq_zero h₂ t
    simp [GaussLinking.gaussIntegrand, GaussLinking.det3, e₁, e₂, h₁ s, h₂ t]
  simp [GaussLinking.gaussLinking, h]

/-- The self-linking number of the radially framed circle is zero. -/
theorem isSelfLinkingNumber_radialRound : radialRound.IsSelfLinkingNumber 0 := by
  refine radialRound.exists_pos_forall_link_pushoff 0 one_pos fun ε _ _ => ?_
  rw [Int.cast_zero, mul_zero]
  refine gaussLinking_eq_zero_of_vertical (fun _ => rfl) fun t => ?_
  show (0 : ℝ) + ε * 0 = 0
  rw [mul_zero, add_zero]

end Kontsevich.PushOff

end
