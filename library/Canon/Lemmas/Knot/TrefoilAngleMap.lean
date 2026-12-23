/-
A fibration of the complement of the trefoil that is the angle of the disc coordinate near the
knot.
-/
import Canon.Lemmas.Knot.TrefoilTubeAngle
import Canon.Lemmas.Knot.MilnorFibreCharts
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# The angle map of the trefoil

Let `T` be the zero-framed tube of the trefoil `T(2, 3)` and `f = Z₁ ^ 2 - Z₂ ^ 3`.  The Milnor
map `f / |f|` differs from `(t, w) ↦ -i w / |w|` on the tube by an angle in `(-π/2, π/2)`
(`Knot.TorusKnotTube.re_coreFun_div_pos`).  Cut off to zero outside the tube this angle is
invariant under the weighted rotations, so subtracting it gives a map of the complement to the
circle that is again equivariant and is exactly `-i w / |w|` for `‖w‖ ≤ 3/2`.

## Main results

* `Knot.TrefoilAngle.continuous_angleMap`, `Knot.TrefoilAngle.angleMap_flow`: the map is
  continuous and equivariant.
* `Knot.TrefoilAngle.coe_angleMap_tube`: its values near the knot.
* `Knot.TrefoilAngle.angleMap_eq_milnorMap_flow`: it is the Milnor map after a change of the time
  along the weighted rotations.
-/

open scoped Manifold ContDiff
open Set Metric Topology Real Knot.TorusKnotTube

noncomputable section

namespace Knot.TrefoilAngle

open Knot.OpenBook Knot.Milnor

/-- The tube of the trefoil `T(2, 3)` twisted `-6` times with respect to the Clifford torus. -/
abbrev trefoilTube (h : Int.gcd 2 3 = 1) : Tube (torusKnot 2 3 h) := tube 2 3 h (-(2 * 3))

/-- The cut-off: `1` up to the radius `3/2`, `0` from the radius `2` on. -/
def profile (r : ℝ) : ℝ := min 1 (max 0 (4 - 2 * r))

/-- The angle by which the Milnor map is ahead of `-i w / |w|` at the point `(t, w)` of the tube,
cut off outside the radius `2`. -/
def tubeShift (x : ℝ × ℂ) : ℝ :=
  profile ‖x.2‖ *
    Complex.arg (coreFun 2 3 (bend 2 3 (-(2 * 3)) x) / (-Complex.I * bend 2 3 (-(2 * 3)) x))

/-- The cut-off angle as a function on the 3-sphere, zero off the tube. -/
def shift (h : Int.gcd 2 3 = 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  open Classical in if hx : ∃ p, trefoilTube h 0 p = x then tubeShift hx.choose else 0

/-- The disc coordinate does not vanish off the core. -/
theorem bend_ne_zero {x : ℝ × ℂ} (hx : x.2 ≠ 0) : bend 2 3 (-(2 * 3)) x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_bend]
  exact (div_pos (mul_pos (eps_pos 2 3) (norm_pos_iff.2 hx)) (SphereTube.rho_pos x)).ne'

/-- The cut-off angle is continuous off the core. -/
theorem continuousAt_tubeShift {x : ℝ × ℂ} (hx : x.2 ≠ 0) : ContinuousAt tubeShift x := by
  have hb : Continuous (bend 2 3 (-(2 * 3))) := (contDiff_bend _ _ _).continuous
  have hc : Continuous (coreFun 2 3) := (contDiff_coreFun 2 3).continuous
  have hq : ContinuousAt (fun y : ℝ × ℂ =>
      coreFun 2 3 (bend 2 3 (-(2 * 3)) y) / (-Complex.I * bend 2 3 (-(2 * 3)) y)) x :=
    (hc.comp hb).continuousAt.div (continuous_const.mul hb).continuousAt
      (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (bend_ne_zero hx))
  have hs : coreFun 2 3 (bend 2 3 (-(2 * 3)) x) / (-Complex.I * bend 2 3 (-(2 * 3)) x) ∈
      Complex.slitPlane :=
    Or.inl (re_coreFun_div_pos (bend_ne_zero hx) (norm_bend_lt _ _ _ _))
  have hp : Continuous fun y : ℝ × ℂ => profile ‖y.2‖ := by unfold profile; fun_prop
  exact hp.continuousAt.mul (ContinuousAt.comp' (g := Complex.arg) (Complex.continuousAt_arg hs) hq)

/-- The cut-off angle is periodic. -/
theorem tubeShift_add_int_mul (t : ℝ) (w : ℂ) (k : ℤ) :
    tubeShift (t + k * (2 * π), w) = tubeShift (t, w) := by
  have h : Function.Periodic (fun s : ℝ => tubeShift (s, w)) (2 * π) := fun s => by
    simp only [tubeShift, bend_add_two_pi]
  exact h.int_mul k t

/-- The values of the cut-off angle on the tube. -/
theorem shift_tube (h : Int.gcd 2 3 = 1) (t : ℝ) (w : ℂ) :
    shift h (trefoilTube h 0 (t, w)) = tubeShift (t, w) := by
  have hex : ∃ p, trefoilTube h 0 p = trefoilTube h 0 (t, w) := ⟨_, rfl⟩
  obtain ⟨-, hw, k, hk⟩ := (trefoilTube h).injective (s := hex.choose.1) (w := hex.choose.2)
    hex.choose_spec
  rw [shift, dif_pos hex]
  calc tubeShift hex.choose = tubeShift (t + k * (2 * π), w) :=
        congrArg tubeShift (Prod.ext (by linarith) hw)
    _ = tubeShift (t, w) := tubeShift_add_int_mul t w k

/-- Outside the radius `2` the cut-off angle vanishes. -/
theorem shift_eq_zero (h : Int.gcd 2 3 = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ trefoilTube h 0 '' (univ ×ˢ closedBall (0 : ℂ) 2)) : shift h x = 0 := by
  by_cases hex : ∃ p, trefoilTube h 0 p = x
  · obtain ⟨⟨t, w⟩, rfl⟩ := hex
    have hw : 2 < ‖w‖ := by
      by_contra hw
      exact hx ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hw)⟩, rfl⟩
    rw [shift_tube, tubeShift, profile, max_eq_left (by linarith), min_eq_right zero_le_one,
      zero_mul]
  · rw [shift, dif_neg hex]

/-- The image of the trefoil is the zero set of `Z₁ ^ 2 - Z₂ ^ 3`. -/
theorem carrier_eq_zeroSet (h : Int.gcd 2 3 = 1) : (torusKnot 2 3 h).carrier = zeroSet 2 3 :=
  carrier_torusKnot (p := 2) (q := 3) (by norm_num) h

/-- A point of the tube lies on the knot exactly when its disc coordinate vanishes. -/
theorem tube_mem_zeroSet_iff (h : Int.gcd 2 3 = 1) {t : ℝ} {w : ℂ} :
    trefoilTube h 0 (t, w) ∈ zeroSet 2 3 ↔ w = 0 := by
  rw [← carrier_eq_zeroSet h]
  constructor
  · intro hx
    obtain ⟨i, s, hs⟩ : ∃ i s, torusKnot 2 3 h i s = trefoilTube h 0 (t, w) := by
      simpa [Link.carrier] using hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [← (trefoilTube h).core 0 s] at hs
    exact ((trefoilTube h).disc_eq_of_apply_eq hs).symm
  · rintro rfl
    rw [(trefoilTube h).core]
    simp [Link.carrier]

/-- The cut-off angle is continuous off the knot. -/
theorem continuousAt_shift (h : Int.gcd 2 3 = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ zeroSet 2 3) : ContinuousAt (shift h) x := by
  by_cases hex : ∃ p, trefoilTube h 0 p = x
  · obtain ⟨⟨t, w⟩, rfl⟩ := hex
    have hw : w ≠ 0 := fun h0 => hx ((tube_mem_zeroSet_iff h).2 h0)
    refine Filter.Tendsto.mono_left ?_ (((trefoilTube h).isOpenMap 0).nhds_le (t, w))
    rw [Filter.tendsto_map'_iff, shift_tube]
    have h2 : shift h ∘ trefoilTube h 0 = tubeShift := funext fun p => shift_tube h p.1 p.2
    rw [h2]
    exact continuousAt_tubeShift (x := (t, w)) hw
  · have hC : IsClosed (trefoilTube h 0 '' (univ ×ˢ closedBall (0 : ℂ) 2)) :=
      ((trefoilTube h).isCompact_image_closedBall 0 2).isClosed
    have hxC : x ∈ (trefoilTube h 0 '' (univ ×ˢ closedBall (0 : ℂ) 2))ᶜ := by
      rintro ⟨p, -, hp⟩
      exact hex ⟨p, hp⟩
    exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds hxC)
      fun y hy => (shift_eq_zero h hy).symm)

/-- `Z₁ ^ 2 - Z₂ ^ 3` is the function `milnorFun 2 3`. -/
theorem poly_two_three (x : EuclideanSpace ℝ (Fin 4)) : poly 2 3 x = milnorFun 2 3 x := by
  have h1 : z₁ x = ⟨x 0, x 1⟩ := by apply Complex.ext <;> simp [z₁]
  have h2 : z₂ x = ⟨x 2, x 3⟩ := by apply Complex.ext <;> simp [z₂]
  rw [poly, h1, h2, milnorFun, signedPow, signedPow]
  norm_num

/-- The weighted rotations keep the disc coordinate of the Clifford coordinates. -/
theorem bend_rotate (s t : ℝ) (w : ℂ) :
    bend 2 3 (-(2 * 3)) (t + s, (Circle.exp (6 * s) : ℂ) * w) = bend 2 3 (-(2 * 3)) (t, w) := by
  have hρ : SphereTube.rho (t + s, (Circle.exp (6 * s) : ℂ) * w) = SphereTube.rho (t, w) := by
    simp only [SphereTube.rho, norm_mul, Circle.norm_coe, one_mul]
  unfold bend SphereTube.twist
  rw [hρ, Circle.coe_exp, ← mul_assoc (Complex.exp _) (Complex.exp _) w, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The weighted rotation by `s` moves the point `(t, w)` of the tube to `(t + s, e^{6is} w)`. -/
theorem rotate_tube (h : Int.gcd 2 3 = 1) (s t : ℝ) (w : ℂ) :
    rotate 2 3 s (trefoilTube h 0 (t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (trefoilTube h 0 (t + s, (Circle.exp (6 * s) : ℂ) * w) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  show rotate 2 3 s (tubeFun 2 3 (-(2 * 3)) (t, w)) =
    tubeFun 2 3 (-(2 * 3)) (t + s, (Circle.exp (6 * s) : ℂ) * w)
  unfold tubeFun
  rw [bend_rotate]
  have key : ∀ r₁ r₂ θ ψ : ℝ, rotate 2 3 s (torusPoint r₁ r₂ θ ψ) =
      torusPoint r₁ r₂ (θ + 3 * s) (ψ + 2 * s) := by
    intro r₁ r₂ θ ψ
    unfold rotate
    rw [euclidean_four_ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [pt, z₁, z₂, torusPoint, Circle.coe_exp, Complex.exp_re, Complex.exp_im,
        cos_add, sin_add, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  rw [key]
  simp only
  congr 1 <;> push_cast <;> ring

/-- The cut-off angle is invariant under the weighted rotations. -/
theorem shift_flow (h : Int.gcd 2 3 = 1) (s : ℝ) (x : ↥((zeroSet 2 3)ᶜ)) :
    shift h (Milnor.flow 2 3 s x).1 = shift h x.1 := by
  have move : ∀ (u : ℝ) (y : ↥((zeroSet 2 3)ᶜ)) (t : ℝ) (w : ℂ),
      trefoilTube h 0 (t, w) = y.1 →
        trefoilTube h 0 (t + u, (Circle.exp (6 * u) : ℂ) * w) = (Milnor.flow 2 3 u y).1 := by
    intro u y t w hy
    apply Subtype.ext
    rw [← rotate_tube, hy]
    rfl
  by_cases hex : ∃ p, trefoilTube h 0 p = x.1
  · obtain ⟨⟨t, w⟩, hp⟩ := hex
    rw [← hp, ← move s x t w hp, shift_tube, shift_tube, tubeShift, tubeShift]
    simp only [norm_mul, Circle.norm_coe, one_mul]
    rw [bend_rotate]
  · rw [shift, shift, dif_neg hex, dif_neg]
    rintro ⟨⟨t, w⟩, hp⟩
    refine hex ⟨(t + -s, (Circle.exp (6 * -s) : ℂ) * w), ?_⟩
    rw [move (-s) _ t w hp, ← Milnor.flow_add, neg_add_cancel, Milnor.flow_zero]

/-- The angle map: the Milnor map turned back by the cut-off angle. -/
def angleMap (h : Int.gcd 2 3 = 1) (x : ↥((zeroSet 2 3)ᶜ)) : Circle :=
  Circle.exp (-shift h x.1) * milnorMap 2 3 x

/-- The angle map is continuous. -/
theorem continuous_angleMap (h : Int.gcd 2 3 = 1) : Continuous (angleMap h) := by
  have h1 : Continuous fun x : ↥((zeroSet 2 3)ᶜ) => shift h x.1 :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_shift h x.2).comp continuous_subtype_val.continuousAt
  exact (Circle.exp.continuous.comp h1.neg).mul (continuous_milnorMap 2 3)

/-- The angle map is equivariant: the weighted rotation by `s` turns it by `6 s`. -/
theorem angleMap_flow (h : Int.gcd 2 3 = 1) (s : ℝ) (x : ↥((zeroSet 2 3)ᶜ)) :
    angleMap h (Milnor.flow 2 3 s x) = Circle.exp (6 * s) * angleMap h x := by
  rw [angleMap, angleMap, shift_flow, milnorMap_flow]
  norm_num
  exact mul_left_comm _ _ _

/-- The angle map is the Milnor map at the point moved along the flow by the cut-off angle. -/
theorem angleMap_eq_milnorMap_flow (h : Int.gcd 2 3 = 1) (x : ↥((zeroSet 2 3)ᶜ)) :
    angleMap h x = milnorMap 2 3 (Milnor.flow 2 3 (-shift h x.1 / 6) x) := by
  rw [angleMap, milnorMap_flow]
  congr 2
  push_cast
  ring

/-- **The angle map near the knot.**  At the point `(t, w)` of the tube, `0 < ‖w‖ ≤ 3/2`, the
angle map is `-i w / ‖w‖`. -/
theorem coe_angleMap_tube (h : Int.gcd 2 3 = 1) {x : ↥((zeroSet 2 3)ᶜ)} {t : ℝ} {w : ℂ}
    (hx : trefoilTube h 0 (t, w) = x.1) (hw : ‖w‖ ≤ 3 / 2) :
    (angleMap h x : ℂ) = -Complex.I * w / ‖w‖ := by
  have hw0 : w ≠ 0 := fun h0 => x.2 (hx ▸ (tube_mem_zeroSet_iff h).2 h0)
  set ζ := bend 2 3 (-(2 * 3)) (t, w) with hζ
  set Q := coreFun 2 3 ζ / (-Complex.I * ζ) with hQ
  have hζ0 : -Complex.I * ζ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (bend_ne_zero (x := (t, w)) hw0)
  have hQ0 : Q ≠ 0 := fun h0 => by
    have := re_coreFun_div_pos (bend_ne_zero (x := (t, w)) hw0) (norm_bend_lt 2 3 _ (t, w))
    rw [← hζ, ← hQ, h0] at this
    simp at this
  have hshift : shift h x.1 = Complex.arg Q := by
    rw [← hx, shift_tube, tubeShift, profile, max_eq_right (by linarith), min_eq_left (by linarith),
      one_mul]
  -- the value of the polynomial
  set r : ℝ := ‖Q‖ * (eps 2 3 / SphereTube.rho (t, w)) * ‖w‖ with hr
  have hrpos : 0 < r := by
    have := norm_pos_iff.2 hQ0
    have := eps_pos 2 3
    have := SphereTube.rho_pos (t, w)
    have := norm_pos_iff.2 hw0
    positivity
  have hval : poly 2 3 (x : EuclideanSpace ℝ (Fin 4)) =
      (r : ℂ) * (Complex.exp (Complex.arg Q * Complex.I) * (-Complex.I * w / ‖w‖)) := by
    rw [poly_two_three, ← hx]
    show milnorFun 2 3 (tubeFun 2 3 (-(2 * 3)) (t, w)) = _
    rw [milnorFun_tubeFun, ← hζ, show coreFun 2 3 ζ = Q * (-Complex.I * ζ) by
      rw [hQ, div_mul_cancel₀ _ hζ0]]
    have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
    have hexp : Complex.exp (((2 : ℤ) : ℂ) * ((3 : ℤ) : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (((-(2 * 3) : ℤ) : ℂ) * (t : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    have hcancel : (‖w‖ : ℂ) * (-Complex.I * w / ‖w‖) = -Complex.I * w := mul_div_cancel₀ _ hn
    have hζv : ζ = ((eps 2 3 / SphereTube.rho (t, w) : ℝ) : ℂ) *
        (Complex.exp (((-(2 * 3) : ℤ) : ℂ) * (t : ℂ) * Complex.I) * w) := by
      rw [hζ, bend, SphereTube.twist]
    clear_value Q
    rw [hζv, hr]
    set c : ℝ := eps 2 3 / SphereTube.rho (t, w)
    set u : ℂ := -Complex.I * w / ‖w‖
    push_cast at hexp ⊢
    linear_combination (Q * (c : ℂ) * (-Complex.I * w)) * hexp -
      ((c : ℂ) * (-Complex.I * w)) * Complex.norm_mul_exp_arg_mul_I Q -
      ((‖Q‖ : ℂ) * (c : ℂ) * Complex.exp (Complex.arg Q * Complex.I)) * hcancel
  have hnorm : ‖poly 2 3 (x : EuclideanSpace ℝ (Fin 4))‖ = r := by
    rw [hval, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_div, norm_mul, norm_neg,
      Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
      norm_norm, one_mul, one_mul, div_self (norm_ne_zero_iff.2 hw0), mul_one]
  rw [angleMap, Circle.coe_mul, coe_milnorMap, hnorm, hval, hshift, Circle.coe_exp,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hrpos.ne'), ← mul_assoc, ← Complex.exp_add]
  push_cast
  rw [neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

end Knot.TrefoilAngle
