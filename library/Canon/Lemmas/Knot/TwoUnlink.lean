/-
The unlink of two parallel circles in the 3-sphere, and its projection to the plane without two
points.
-/
import Canon.Lemmas.Knot.ChainLinkGroup
import Canon.Lemmas.Knot.Isotopy

/-!
# The unlink of two parallel circles

In the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `(z, w)`, the circles `z = 0` and
`z = 1 / √2` bound disjoint discs, on which `z` is a real number that is at most `0`,
respectively at least `1 / √2`; so they form an unlink of two components: the chain of three
circles `Knot.ChainLink.chainLink` without its middle circle `w = 0`.  A point `(z, w)` of the
sphere lies off the two circles exactly when `z` is neither `0` nor `1 / √2`; so
`(z, w) ↦ z / max(|w|, 1/2)` maps the complement to the plane without `0` and `1`, and
`ζ ↦ (ζ, 1) / √(|ζ|² + 1)` is a section of this map over the disc `|ζ| ≤ 3/2`.

## Main definitions and results

* `Knot.TwoUnlink.unlink`: the unlink of two parallel circles, a link in the 3-sphere.
* `Knot.TwoUnlink.eq_unlink`: a link with these two parametrized components is this unlink.
* `Knot.TwoUnlink.mem_complement_iff`: the points of its complement.
* `Knot.TwoUnlink.disc`, `Knot.TwoUnlink.disc_spec`: the two disjoint discs spanned by the
  circles.
* `Knot.TwoUnlink.ofChain`: the inclusion of the complement of the chain.
* `Knot.TwoUnlink.toPlane`, `Knot.TwoUnlink.lift`, `Knot.TwoUnlink.toPlane_lift`: the projection
  to the plane without `0` and `1` and its section over the disc `|ζ| ≤ 3/2`.
-/

open scoped Manifold ContDiff
open Metric Real Knot.SphereTube Surface.PointPush

noncomputable section

namespace Knot.TwoUnlink

/-- The unlink of two components in the 3-sphere: the chain of three circles without its middle
circle, that is, the parallel circles `t ↦ (0, e^{it})` and `t ↦ (1, e^{it}) / √2`, which bound
disjoint discs. -/
def unlink : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  ChainLink.chainLink.sublink (Fin.succEmb 2)

/-- The components of the unlink are the second and the third circle of the chain. -/
theorem unlink_apply (i : Fin 2) (t : ℝ) :
    (unlink i t : EuclideanSpace ℝ (Fin 4)) = ChainLink.curve i.succ t := rfl

/-- A link in the 3-sphere whose two components are the circles `t ↦ (0, e^{it})` and
`t ↦ (1, e^{it}) / √2`, with these parametrizations, is the unlink. -/
theorem eq_unlink (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[√2 / 2, 0, √2 / 2 * cos t, √2 / 2 * sin t]) :
    L = unlink := by
  refine Link.ext fun i t => Subtype.ext ?_
  fin_cases i
  · exact (h₀ t).trans (ChainLink.curve_one_eq t).symm
  · exact (h₁ t).trans (ChainLink.curve_two_eq t).symm

/-- A point of the 3-sphere lies off the unlink exactly when its first complex coordinate is
neither `0` nor `1 / √2`. -/
theorem mem_complement_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ unlink.complement ↔ zCoord p.1 ≠ 0 ∧ zCoord p.1 ≠ ((√2 / 2 : ℝ) : ℂ) := by
  have hr := ChainLink.sqrt_two_div_two_pos
  have hs := ChainLink.sum_sq_eq_one p
  rw [Link.mem_complement]
  constructor
  · intro h
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have h0 : p.1 0 = 0 := congrArg Complex.re hz
      have h1 : p.1 1 = 0 := congrArg Complex.im hz
      obtain ⟨t, ht0, ht1⟩ := ChainLink.exists_cos_sin (ρ := 1) (a := p.1 2) (b := p.1 3) one_pos
        (by rw [h0, h1] at hs; linarith)
      refine h 0 t (Subtype.ext ?_)
      rw [unlink_apply, euclidean_four_ext_iff]
      have hc := ChainLink.curve_one_apply t
      exact ⟨hc.1.trans h0.symm, hc.2.1.trans h1.symm, hc.2.2.1.trans (by linarith),
        hc.2.2.2.trans (by linarith)⟩
    · have h0 : p.1 0 = √2 / 2 := congrArg Complex.re hz
      have h1 : p.1 1 = 0 := by
        have := congrArg Complex.im hz
        simpa [zCoord] using this
      obtain ⟨t, ht0, ht1⟩ := ChainLink.exists_cos_sin (ρ := √2 / 2) (a := p.1 2) (b := p.1 3) hr
        (by
          rw [h0, h1, ChainLink.sqrt_two_div_two_sq] at hs
          rw [ChainLink.sqrt_two_div_two_sq]
          linarith)
      refine h 1 t (Subtype.ext ?_)
      rw [unlink_apply, euclidean_four_ext_iff]
      have hc := ChainLink.curve_two_apply t
      exact ⟨hc.1.trans h0.symm, hc.2.1.trans h1.symm, hc.2.2.1.trans ht0, hc.2.2.2.trans ht1⟩
  · rintro ⟨hz, hz'⟩ i t hp
    have hp' : ChainLink.curve i.succ t = p.1 := congrArg Subtype.val hp
    fin_cases i
    · exact hz (by rw [← hp']; exact ChainLink.zCoord_curve_one t)
    · exact hz' (by rw [← hp']; exact ChainLink.zCoord_curve_two t)

/-- The disc `ξ ↦ (-√(1 - |ξ|²), ξ)` spanned by the first circle of the unlink, and the disc
`ξ ↦ (√(1 - |ξ|²/2), ξ/√2)` spanned by the second. -/
def disc (i : Fin 2) (ξ : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then !₂[-√(1 - ‖ξ‖ ^ 2), 0, ξ.re, ξ.im]
  else !₂[√(1 - ‖ξ‖ ^ 2 / 2), 0, √2 / 2 * ξ.re, √2 / 2 * ξ.im]

/-- The first disc. -/
theorem disc_zero (ξ : ℂ) : disc 0 ξ = !₂[-√(1 - ‖ξ‖ ^ 2), 0, ξ.re, ξ.im] := rfl

/-- The second disc. -/
theorem disc_one (ξ : ℂ) :
    disc 1 ξ = !₂[√(1 - ‖ξ‖ ^ 2 / 2), 0, √2 / 2 * ξ.re, √2 / 2 * ξ.im] := rfl

/-- **The two circles of the unlink bound disjoint discs.**  The two discs are continuous and
injective on the closed unit disc, which they map into the 3-sphere, their images are disjoint,
and on the unit circle they restrict to the two circles of the unlink. -/
theorem disc_spec :
    (∀ i, Continuous (disc i)) ∧
      (∀ i, ∀ ξ ∈ closedBall (0 : ℂ) 1, disc i ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (∀ i, Set.InjOn (disc i) (closedBall (0 : ℂ) 1)) ∧
      Disjoint (disc 0 '' closedBall (0 : ℂ) 1) (disc 1 '' closedBall (0 : ℂ) 1) ∧
      ∀ (i : Fin 2) (t : ℝ),
        disc i (Complex.exp (t * Complex.I)) = (unlink i t : EuclideanSpace ℝ (Fin 4)) := by
  have hsq : ∀ ξ : ℂ, ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := fun ξ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hle : ∀ ξ ∈ closedBall (0 : ℂ) 1, ‖ξ‖ ^ 2 ≤ 1 := fun ξ hξ => by
    have h1 : ‖ξ‖ ≤ 1 := by simpa using hξ
    have h0 := norm_nonneg ξ
    nlinarith
  have hr2 := ChainLink.sqrt_two_div_two_sq
  have hr := ChainLink.sqrt_two_div_two_pos
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 4), x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 →
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm]
    have h2 := EuclideanSpace.norm_sq_eq x
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
    have h3 : ‖x‖ ^ 2 = 1 := by rw [h2]; linarith
    have h0 := norm_nonneg x
    nlinarith
  refine ⟨fun i => ?_, fun i ξ hξ => ?_, fun i ξ hξ η hη h => ?_, ?_, fun i t => ?_⟩
  · have h1 : Continuous fun ξ : ℂ => -√(1 - ‖ξ‖ ^ 2) :=
      (Real.continuous_sqrt.comp (by fun_prop)).neg
    have h2 : Continuous fun ξ : ℂ => √(1 - ‖ξ‖ ^ 2 / 2) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have h3 : Continuous fun ξ : ℂ => ξ.re := Complex.continuous_re
    have h4 : Continuous fun ξ : ℂ => ξ.im := Complex.continuous_im
    fin_cases i
    · show Continuous fun ξ : ℂ => (!₂[-√(1 - ‖ξ‖ ^ 2), 0, ξ.re, ξ.im] : EuclideanSpace ℝ (Fin 4))
      fun_prop
    · show Continuous fun ξ : ℂ =>
        (!₂[√(1 - ‖ξ‖ ^ 2 / 2), 0, √2 / 2 * ξ.re, √2 / 2 * ξ.im] : EuclideanSpace ℝ (Fin 4))
      fun_prop
  · have h1 := hle ξ hξ
    have h2 := hsq ξ
    apply hnorm
    fin_cases i
    · have h3 : √(1 - ‖ξ‖ ^ 2) ^ 2 = 1 - ‖ξ‖ ^ 2 := Real.sq_sqrt (by linarith)
      simp only [Fin.zero_eta, disc_zero, Matrix.cons_val]
      nlinarith
    · have h3 : √(1 - ‖ξ‖ ^ 2 / 2) ^ 2 = 1 - ‖ξ‖ ^ 2 / 2 := Real.sq_sqrt (by linarith)
      simp only [Fin.mk_one, disc_one, Matrix.cons_val]
      nlinarith
  · obtain ⟨-, -, h2, h3⟩ := euclidean_four_ext_iff.1 h
    fin_cases i
    · simp only [Fin.zero_eta, disc_zero, Matrix.cons_val] at h2 h3
      exact Complex.ext h2 h3
    · simp only [Fin.mk_one, disc_one, Matrix.cons_val] at h2 h3
      exact Complex.ext (mul_left_cancel₀ hr.ne' h2) (mul_left_cancel₀ hr.ne' h3)
  · rw [Set.disjoint_left]
    rintro _ ⟨ξ, hξ, rfl⟩ ⟨η, hη, h⟩
    have h0 := (euclidean_four_ext_iff.1 h).1
    simp only [disc_zero, disc_one, Matrix.cons_val] at h0
    have h1 := hle η hη
    have h2 : 0 < √(1 - ‖η‖ ^ 2 / 2) := Real.sqrt_pos.2 (by linarith)
    have h3 := Real.sqrt_nonneg (1 - ‖ξ‖ ^ 2)
    linarith
  · have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hre : (Complex.exp (t * Complex.I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
    have him : (Complex.exp (t * Complex.I)).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
    fin_cases i
    · show disc 0 _ = ChainLink.curve 1 t
      rw [ChainLink.curve_one_eq, disc_zero, hn, hre, him]
      norm_num
    · show disc 1 _ = ChainLink.curve 2 t
      have h1 : √(1 - (1 : ℝ) ^ 2 / 2) = √2 / 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) hr.le, ← sq, hr2]
        norm_num
      rw [ChainLink.curve_two_eq, disc_one, hn, hre, him, h1]

/-- The inclusion of the complement of the chain of three circles in the complement of the
unlink, its second and third circle. -/
def ofChain : C(ChainLink.chainLink.complement, unlink.complement) where
  toFun p := ⟨p.1, by
    obtain ⟨-, hz, hz'⟩ := (ChainLink.mem_complement_iff p.1).1 p.2
    exact (mem_complement_iff p.1).2 ⟨hz, hz'⟩⟩
  continuous_toFun := by
    exact Continuous.subtype_mk continuous_subtype_val _

/-- The projection of the complement of the unlink to the plane without `0` and `1`: the point
`(z, w)` goes to `z / max(|w|, 1/2)`. -/
def toPlane : C(unlink.complement, twicePuncturedPlane) where
  toFun p := ⟨zCoord p.1.1 / ((max ‖wCoord p.1.1‖ (1 / 2) : ℝ) : ℂ), by
    obtain ⟨hz, hz'⟩ := (mem_complement_iff p.1).1 p.2
    have hm : (0 : ℝ) < max ‖wCoord p.1.1‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have hm' : ((max ‖wCoord p.1.1‖ (1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    refine mem_twicePuncturedPlane.2 ⟨div_ne_zero hz hm', fun h => hz' ?_⟩
    have h1 : zCoord p.1.1 = ((max ‖wCoord p.1.1‖ (1 / 2) : ℝ) : ℂ) := by
      rw [div_eq_iff hm', one_mul] at h
      exact h
    have h2 : ‖zCoord p.1.1‖ = max ‖wCoord p.1.1‖ (1 / 2) := by
      conv_lhs => rw [h1]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    have h3 := ChainLink.norm_zCoord_sq_add p.1
    rw [h2] at h3
    have h4 : max ‖wCoord p.1.1‖ (1 / 2) = √2 / 2 := by
      rcases le_total (1 / 2 : ℝ) ‖wCoord p.1.1‖ with hle | hle
      · rw [max_eq_left hle] at h3 ⊢
        have h5 : (‖wCoord p.1.1‖ - √2 / 2) * (‖wCoord p.1.1‖ + √2 / 2) = 0 := by
          have := ChainLink.sqrt_two_div_two_sq
          ring_nf
          ring_nf at this h3
          linarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith
        · linarith [norm_nonneg (wCoord p.1.1), ChainLink.sqrt_two_div_two_pos]
      · rw [max_eq_right hle] at h3
        have := norm_nonneg (wCoord p.1.1)
        nlinarith
    rw [h1, h4]⟩
  continuous_toFun := by
    have hz : Continuous fun p : unlink.complement => zCoord p.1.1 :=
      differentiable_zCoord.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hw : Continuous fun p : unlink.complement => wCoord p.1.1 :=
      differentiable_wCoord.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine Continuous.subtype_mk ?_ _
    exact hz.div (Complex.continuous_ofReal.comp (hw.norm.max continuous_const)) fun p =>
      Complex.ofReal_ne_zero.2 (lt_max_of_lt_right (by norm_num)).ne'

/-- The projection of the point `(z, w)` is `z / max(|w|, 1/2)`. -/
theorem coe_toPlane (p : unlink.complement) :
    (toPlane p : ℂ) = zCoord p.1.1 / ((max ‖wCoord p.1.1‖ (1 / 2) : ℝ) : ℂ) := rfl

/-- A map from the plane without `0` and `1` to the complement of the unlink: the point `ζ` goes
to `(ζ, 1) / √(|ζ|² + 1)`, a point of the complement of the chain. -/
def lift : C(twicePuncturedPlane, unlink.complement) :=
  ofChain.comp ((ChainLink.homeomorph : C(twicePuncturedPlane × Circle,
    ChainLink.chainLink.complement)).comp (FundamentalGroup.sliceLeft 1))

/-- The lift of `ζ` is the point `(ζ, 1) / √(|ζ|² + 1)`. -/
theorem coe_lift (ζ : twicePuncturedPlane) :
    (((lift ζ : unlink.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = ChainLink.point ζ 1 := by
  show ChainLink.point ζ ((1 : Circle) : ℂ) = _
  rw [Circle.coe_one]

/-- The projection sends the lift of a point `ζ` with `|ζ| ≤ 3/2` back to `ζ`. -/
theorem toPlane_lift (ζ : twicePuncturedPlane) (h : ‖(ζ : ℂ)‖ ≤ 3 / 2) :
    toPlane (lift ζ) = ζ := by
  apply Subtype.ext
  have hN := ChainLink.sqrt_pos_of_ne_zero (coe_ne_zero ζ) 1
  have hN2 : √(‖(ζ : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    rw [norm_one]
    have := norm_nonneg (ζ : ℂ)
    nlinarith
  have hw : ‖wCoord (ChainLink.point ζ 1)‖ = (√(‖(ζ : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2))⁻¹ := by
    rw [ChainLink.wCoord_point, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hN)]
  have hmax : max (√(‖(ζ : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2))⁻¹ (1 / 2) =
      (√(‖(ζ : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2))⁻¹ := by
    apply max_eq_left
    rw [one_div]
    exact inv_anti₀ hN hN2
  rw [coe_toPlane, coe_lift, hw, hmax, ChainLink.zCoord_point,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (inv_pos.2 hN).ne')]

/-- The base point of the complement of the unlink: the lift of the point `1/2`, the point
`(1, 2) / √5`. -/
def base : unlink.complement := lift pantsBase

end Knot.TwoUnlink
