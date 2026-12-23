/-
The plane circle with a circle twisted once about it, near it.
-/
import Canon.Knot.LinkingNumber
import Canon.Knot.Standard
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# A pair of linked curves near the unit circle

The plane unit circle and the curve `twistedCurve (1/10)` near it form a link with linking number
`-1`.  Along both the expression `z' + x y' - y x'` is positive, so the link is an example of a
transverse link with linked components.

## Main definitions and results

* `Knot.twistedPair`: the link.
* `Knot.twistedPair_contact_pos`: the positivity.
* `Knot.linkingNumber_twistedPair`: the linking number.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The velocity of `twistedCurve ε`. -/
theorem hasDerivAt_twistedCurve (ε t : ℝ) : HasDerivAt (twistedCurve ε)
    !₂[-(ε * Real.sin t) * Real.cos t + (1 + ε * Real.cos t) * -Real.sin t,
      -(ε * Real.sin t) * Real.sin t + (1 + ε * Real.cos t) * Real.cos t, ε * Real.cos t] t := by
  have hc := ((Real.hasDerivAt_cos t).const_mul ε).const_add 1
  have h : HasDerivAt (fun s => ![(1 + ε * Real.cos s) * Real.cos s,
        (1 + ε * Real.cos s) * Real.sin s, ε * Real.sin s])
      ![-(ε * Real.sin t) * Real.cos t + (1 + ε * Real.cos t) * -Real.sin t,
        -(ε * Real.sin t) * Real.sin t + (1 + ε * Real.cos t) * Real.cos t, ε * Real.cos t] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa using hc.fun_mul (Real.hasDerivAt_cos t)
      · simpa using hc.fun_mul (Real.hasDerivAt_sin t)
      · simpa using (Real.hasDerivAt_sin t).const_mul ε
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- For `|ε| ≤ 1/10` the expression `z' + x y' - y x'` is positive along `twistedCurve ε`. -/
theorem twistedCurve_contact_pos {ε : ℝ} (h : |ε| ≤ 1 / 10) (t : ℝ) :
    0 < deriv (twistedCurve ε) t 2 + twistedCurve ε t 0 * deriv (twistedCurve ε) t 1 -
      twistedCurve ε t 1 * deriv (twistedCurve ε) t 0 := by
  rw [(hasDerivAt_twistedCurve ε t).deriv]
  simp [twistedCurve]
  have hc : |ε * Real.cos t| ≤ 1 / 10 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)).trans h
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have hpos : 0 < ε * Real.cos t + (1 + ε * Real.cos t) ^ 2 := by nlinarith
  have he := congrArg ((1 + ε * Real.cos t) ^ 2 * ·) (Real.sin_sq_add_cos_sq t)
  simp only [mul_add] at he
  nlinarith [hpos, he]

/-- Each curve `twistedCurve ε` is smooth. -/
theorem contDiff_twistedCurve_right (ε : ℝ) : ContDiff ℝ ∞ (twistedCurve ε) :=
  ((contDiff_twistedCurve (e := fun _ => ε) contDiff_const).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id) : _)

/-- The link of the plane unit circle and the curve `twistedCurve (1/10)`. -/
def twistedPair : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff ![unknotCurve, twistedCurve (1 / 10)]
    (Fin.forall_fin_two.2 ⟨contDiff_unknotCurve, contDiff_twistedCurve_right (1 / 10)⟩)
    (Fin.forall_fin_two.2 ⟨periodic_unknotCurve, periodic_twistedCurve _⟩)
    (Fin.forall_fin_two.2 ⟨fun t => by
      show deriv unknotCurve t ≠ 0
      intro e
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
      simp [(hasDerivAt_unknotCurve t).deriv] at h0 h1
      nlinarith [Real.sin_sq_add_cos_sq t], fun t e => by
      have := twistedCurve_contact_pos (ε := 1 / 10) (by norm_num) t
      rw [show deriv (twistedCurve (1 / 10)) t = 0 from e] at this
      simp at this⟩)
    (fun i j s t h => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, unknotCurve_injective h⟩
      · exact absurd h (unknotCurve_ne_twistedCurve (by norm_num) (by norm_num) s t)
      · exact absurd h.symm (unknotCurve_ne_twistedCurve (by norm_num) (by norm_num) t s)
      · refine ⟨rfl, ?_⟩
        have e0 : (1 + 1 / 10 * Real.cos s) * Real.cos s =
            (1 + 1 / 10 * Real.cos t) * Real.cos t := by
          simpa [twistedCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
        have e2 : Real.sin s = Real.sin t := by
          simpa [twistedCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
        have ec : Real.cos s = Real.cos t := by
          have hp : (Real.cos s - Real.cos t) *
              (1 + 1 / 10 * (Real.cos s + Real.cos t)) = 0 := by linear_combination e0
          have hne : (1 + 1 / 10 * (Real.cos s + Real.cos t)) ≠ 0 := by
            nlinarith [Real.neg_one_le_cos s, Real.neg_one_le_cos t]
          linarith [(mul_eq_zero.1 hp).resolve_right hne]
        exact unknotCurve_injective (by simp [unknotCurve, e2, ec]))

/-- Along both components of the pair the expression `z' + x y' - y x'` is positive. -/
theorem twistedPair_contact_pos (i : Fin 2) (t : ℝ) :
    0 < deriv (twistedPair i) t 2 + twistedPair i t 0 * deriv (twistedPair i) t 1 -
      twistedPair i t 1 * deriv (twistedPair i) t 0 := by
  fin_cases i
  · show 0 < deriv unknotCurve t 2 + unknotCurve t 0 * deriv unknotCurve t 1 -
      unknotCurve t 1 * deriv unknotCurve t 0
    simp [(hasDerivAt_unknotCurve t).deriv, unknotCurve]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · exact twistedCurve_contact_pos (ε := 1 / 10) (by norm_num) t

/-- The two curves have linking number `-1`. -/
theorem linkingNumber_twistedPair : twistedPair.linkingNumber 0 1 = -1 := by
  obtain ⟨K, hK, hv⟩ := FramedLink.exists_unknot_twisted 1
  obtain ⟨ε₀, hε₀, h⟩ := FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot 1 hK hv
  set δ : ℝ := min ε₀ (1 / 10) with hδdef
  have hδ : 0 < δ := lt_min hε₀ (by norm_num)
  have hδ' : δ ≤ 1 / 10 := min_le_right _ _
  have hp : (K.pushoff 0 δ : ℝ → EuclideanSpace ℝ (Fin 3)) = twistedCurve δ := by
    funext t
    show K.toFun 0 t + δ • K.framing 0 t = _
    rw [hv, show K.toFun 0 = Knot.unknot 0 by rw [hK]]
    ext k
    fin_cases k <;> simp [unknot, Link.ofContDiff, unknotCurve, twistedCurve] <;> ring
  have h1 := h δ hδ (min_le_left _ _)
  rw [hp, show K.toFun 0 = Knot.unknot 0 by rw [hK]] at h1
  have he : ContDiff ℝ ∞ fun u : ℝ => δ + Real.smoothTransition u * (1 / 10 - δ) :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun u t => twistedCurve (δ + Real.smoothTransition u * (1 / 10 - δ)) t)
    ((contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out)
    ((contDiff_twistedCurve he).of_le ENat.LEInfty.out)
    (fun _ => periodic_unknotCurve) (fun u => periodic_twistedCurve _)
    (fun u s t => unknotCurve_ne_twistedCurve
      (by nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u])
      (by nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]) s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at key
  refine twistedPair.linkingNumber_eq_of_linkingIntegral_eq (by decide) ?_
  show linkingIntegral unknotCurve (twistedCurve (1 / 10)) = _
  rw [← key]
  exact h1

end Knot
