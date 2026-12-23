/-
Winding numbers of functions along the unit circle of the plane.
-/
import Canon.Kuperberg.FramedDiagram
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding numbers along the unit circle

A function without zeros on the unit circle has the winding number `w` if it is a positive
function times the exponential of an imaginary function times the power with the exponent `w`.

## Main results

* `FurtherProofs.KuperbergFramed.HasWinding`: the notion.
* `FurtherProofs.KuperbergFramed.HasWinding.of_isAngle`: the winding number from the angle.
* `FurtherProofs.KuperbergFramed.HasWinding.homotopy`: homotopic functions.
* `FurtherProofs.KuperbergFramed.HasWinding.of_linear`: functions which differ by linear maps of
  positive determinant.
-/

open Set Filter Kuperberg
open scoped Topology ComplexConjugate Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The function `f` of the plane turns `w` times along the unit circle. -/
def HasWinding (f : ℂ → ℂ) (w : ℤ) : Prop :=
  ∃ g : ℂ → ℝ, ContinuousOn g (Metric.sphere 0 1) ∧
    ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z = ‖f z‖ * (Complex.exp (g z * Complex.I) * z ^ w)

/-- Continuous functions on the circle are functions of the plane which are continuous on it. -/
theorem exists_continuousOn_sphere {E : Type*} [TopologicalSpace E] (G : C(Circle, E)) :
    ∃ g : ℂ → E, ContinuousOn g (Metric.sphere 0 1) ∧ ∀ z : Circle, g z = G z := by
  refine ⟨Function.extend (fun z : Circle => (z : ℂ)) G fun _ => G 1, ?_, fun z =>
    Circle.coe_injective.extend_apply _ _ z⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (G.continuous.comp (continuous_subtype_val.subtype_mk fun z => z.2)).congr fun z => ?_
  exact (Circle.coe_injective.extend_apply G _ (⟨z, z.2⟩ : Circle)).symm

/-- Periodic functions are functions on the circle. -/
theorem exists_circle_of_periodic {b : ℝ → ℝ} (hb : Continuous b) (h : ∀ s, b (s + 2 * π) = b s) :
    ∃ G : C(Circle, ℝ), ∀ s, G (Circle.exp s) = b s := by
  have hper : Function.Periodic b (2 * π) := h
  have hG : ∀ s, b (Complex.arg (Circle.exp s)) = b s := fun s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
    rw [hm]
    exact hper.int_mul m s
  have hq : Topology.IsQuotientMap Circle.exp :=
    isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective
  exact ⟨⟨fun z => b (Complex.arg z), hq.continuous_iff.2 (hb.congr fun s => (hG s).symm)⟩, hG⟩

/-- **The winding number from an angle.** -/
theorem HasWinding.of_isAngle {f : ℂ → ℂ} {w : ℤ} {a : ℝ → ℝ} (ha : Continuous a)
    (hper : ∀ s, a (s + 2 * π) = a s + w)
    (h : ∀ s : ℝ, IsAngle (f (Circle.exp s)).re (f (Circle.exp s)).im (a s)) : HasWinding f w := by
  obtain ⟨G, hG⟩ := exists_circle_of_periodic (b := fun s => 2 * π * a s - w * s) (by fun_prop)
    fun s => by
      simp only [hper]
      ring
  obtain ⟨g, hg, hgG⟩ := exists_continuousOn_sphere G
  refine ⟨g, hg, fun z hz => ?_⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨z, hz⟩
  have hz' : z = (Circle.exp s : ℂ) := congrArg Subtype.val hs.symm
  rw [hz', hgG, hG]
  obtain ⟨h1, h2⟩ := h s
  set p := f (Circle.exp s) with hp
  set r := p.re * Real.cos (2 * π * a s) + p.im * Real.sin (2 * π * a s) with hr
  have hcs := Real.cos_sq_add_sin_sq (2 * π * a s)
  have h3 : p = r * Complex.exp ((2 * π * a s : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero]
      linear_combination (-p.re) * hcs + Real.sin (2 * π * a s) * h1
    · simp only [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, zero_add]
      linear_combination (-p.im) * hcs - Real.cos (2 * π * a s) * h1
  have h4 : ‖p‖ = r := by
    conv_lhs => rw [h3]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h2.le]
  rw [h4, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
  refine h3.trans (congrArg (fun c => (r : ℂ) * Complex.exp c) ?_)
  push_cast
  ring

/-- **The angle from the winding number.** -/
theorem HasWinding.exists_isAngle {f : ℂ → ℂ} {w : ℤ} (h : HasWinding f w)
    (h0 : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0) :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + w) ∧
      ∀ s : ℝ, IsAngle (f (Circle.exp s)).re (f (Circle.exp s)).im (a s) := by
  obtain ⟨g, hg, hgw⟩ := h
  have hmem : ∀ z : Circle, (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun z => z.2
  have hgc : Continuous fun s : ℝ => g (Circle.exp s) :=
    hg.comp_continuous (f := fun s : ℝ => (Circle.exp s : ℂ)) (by fun_prop) fun s => hmem _
  refine ⟨fun s => (g (Circle.exp s) + w * s) / (2 * π),
    (hgc.add (continuous_const.mul continuous_id)).div_const _, fun s => ?_, fun s => ?_⟩
  · have h1 : Circle.exp (s + 2 * π) = Circle.exp s := by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    simp only [h1]
    field_simp
    ring
  · have hp := norm_pos_iff.2 (h0 _ (hmem (Circle.exp s)))
    have h1 := hgw _ (hmem (Circle.exp s))
    have e : 2 * π * ((g (Circle.exp s) + w * s) / (2 * π)) = g (Circle.exp s) + w * s := by
      field_simp
    have h2 : f (Circle.exp s) = (‖f (Circle.exp s)‖ : ℂ) *
        Complex.exp ((g (Circle.exp s) + w * s : ℝ) * Complex.I) := by
      rw [Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add, ← Circle.coe_exp] at h1
      refine h1.trans (congrArg (fun c => (‖f (Circle.exp s)‖ : ℂ) * Complex.exp c) ?_)
      push_cast
      ring
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h3
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h4
    have h5 := Real.cos_sq_add_sin_sq (g (Circle.exp s) + w * s)
    unfold IsAngle
    rw [e, h3, h4]
    constructor
    · ring
    · have h6 : ‖f (Circle.exp s)‖ * Real.cos (g (Circle.exp s) + w * s) *
          Real.cos (g (Circle.exp s) + w * s) + ‖f (Circle.exp s)‖ *
          Real.sin (g (Circle.exp s) + w * s) * Real.sin (g (Circle.exp s) + w * s) =
            ‖f (Circle.exp s)‖ := by
        linear_combination ‖f (Circle.exp s)‖ * h5
      rwa [h6]

/-- **Homotopic functions** have the same winding number. -/
theorem HasWinding.homotopy {H : unitInterval → ℂ → ℂ} {w : ℤ}
    (hc : ContinuousOn (fun q : unitInterval × ℂ => H q.1 q.2) (univ ×ˢ Metric.sphere 0 1))
    (h0 : ∀ t, ∀ z ∈ Metric.sphere (0 : ℂ) 1, H t z ≠ 0) (h : HasWinding (H 0) w) :
    HasWinding (H 1) w := by
  have hmem : ∀ z : Circle, (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun z => z.2
  have hcc : ∀ {f : unitInterval × Circle → unitInterval × ℂ}, Continuous f →
      (∀ q, (f q).2 ∈ Metric.sphere (0 : ℂ) 1) → Continuous fun q => H (f q).1 (f q).2 :=
    fun hf hm => hc.comp_continuous hf fun q => ⟨mem_univ _, hm q⟩
  let K : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨H q.1 q.2 / H 0 q.2, div_ne_zero (h0 _ _ (hmem _)) (h0 _ _ (hmem _))⟩,
      ((hcc (f := fun q => (q.1, (q.2 : ℂ))) (by fun_prop) fun q => hmem _).div
        (hcc (f := fun q => (0, (q.2 : ℂ))) (by fun_prop) fun q => hmem _)
        fun q => h0 _ _ (hmem _)).subtype_mk _⟩
  let f₀ : C(Circle, ℂ) := .const _ 0
  have K0 : ∀ z, K (0, z) = (⟨_, Complex.exp_ne_zero (f₀ z)⟩ : {z : ℂ // z ≠ 0}) :=
    fun z => Subtype.ext (by simp [K, f₀, div_self (h0 0 _ (hmem z))])
  let L := Complex.isCoveringMap_exp.liftHomotopy K f₀ K0
  have hL : ∀ q, Complex.exp (L q) = K q := fun q =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts K f₀ K0) q)
  obtain ⟨l, hl, hlL⟩ := exists_continuousOn_sphere
    (⟨fun z => L (1, z), L.continuous.comp (by fun_prop)⟩ : C(Circle, ℂ))
  obtain ⟨g, hg, hgw⟩ := h
  refine ⟨fun z => g z + (l z).im, hg.add (Complex.continuous_im.comp_continuousOn hl),
    fun z hz => ?_⟩
  have h1 : H 1 z = H 0 z * Complex.exp (l z) := by
    rw [show l z = L (1, ⟨z, hz⟩) from hlL ⟨z, hz⟩, hL]
    exact (mul_div_cancel₀ _ (h0 0 z hz)).symm
  have h2 : Complex.exp (l z) = ‖Complex.exp (l z)‖ * Complex.exp ((l z).im * Complex.I) := by
    rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have h3 : Complex.exp ((g z + (l z).im : ℝ) * Complex.I) =
      Complex.exp (g z * Complex.I) * Complex.exp ((l z).im * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [h3, h1, norm_mul]
  conv_lhs => rw [hgw z hz, h2]
  push_cast
  ring

/-- Multiplication by a constant. -/
theorem HasWinding.const_mul {f : ℂ → ℂ} {w : ℤ} (h : HasWinding f w) (c : ℂ) :
    HasWinding (fun z => c * f z) w := by
  obtain ⟨g, hg, hgw⟩ := h
  refine ⟨fun z => Complex.arg c + g z, continuousOn_const.add hg, fun z hz => ?_⟩
  have h1 : Complex.exp ((Complex.arg c + g z : ℝ) * Complex.I) =
      Complex.exp (Complex.arg c * Complex.I) * Complex.exp (g z * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  simp only [h1, norm_mul]
  conv_lhs => rw [hgw z hz, ← Complex.norm_mul_exp_arg_mul_I c]
  push_cast
  ring

/-- Multiplication by a positive function. -/
theorem HasWinding.pos_mul {f : ℂ → ℂ} {w : ℤ} (h : HasWinding f w) {c : ℂ → ℝ}
    (hc : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ c z) : HasWinding (fun z => c z * f z) w := by
  obtain ⟨g, hg, hgw⟩ := h
  refine ⟨g, hg, fun z hz => ?_⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc z hz)]
  conv_lhs => rw [hgw z hz]
  push_cast
  ring

/-- The winding number depends on the values on the circle. -/
theorem HasWinding.congr {f f' : ℂ → ℂ} {w : ℤ} (h : HasWinding f w)
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f' z = f z) : HasWinding f' w := by
  obtain ⟨g, hg, hgw⟩ := h
  exact ⟨g, hg, fun z hz => by rw [hf z hz]; exact hgw z hz⟩

/-- **Linear maps of positive determinant** which depend continuously on the point of the disc do
not change the winding number. -/
theorem HasWinding.of_linear {m α β : ℂ → ℂ} {w : ℤ}
    (h : HasWinding (fun z => α z * m z + β z * conj (m z)) w)
    (hm : ContinuousOn m (Metric.sphere 0 1)) (hα : ContinuousOn α (Metric.closedBall 0 1))
    (hβ : ContinuousOn β (Metric.sphere 0 1)) (hm0 : ∀ z ∈ Metric.sphere (0 : ℂ) 1, m z ≠ 0)
    (hαβ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖β z‖ < ‖α z‖)
    (hα0 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, α z ≠ 0) : HasWinding m w := by
  have hsb : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall
  have hsnd : MapsTo (fun q : unitInterval × ℂ => q.2) (univ ×ˢ Metric.sphere 0 1)
    (Metric.sphere 0 1) := fun q hq => hq.2
  have hmq := hm.comp continuousOn_snd hsnd
  have h1 : HasWinding (fun z => α z * m z) w := by
    refine (HasWinding.homotopy (H := fun t z => α z * m z + (1 - (t : ℝ) : ℂ) *
      (β z * conj (m z))) ?_ (fun t z hz h0 => ?_) (h.congr fun z hz => by simp)).congr
        fun z hz => by simp
    · exact (((hα.mono hsb).comp continuousOn_snd hsnd).mul hmq).add (ContinuousOn.mul (by fun_prop)
        ((hβ.comp continuousOn_snd hsnd).mul (Complex.continuous_conj.comp_continuousOn hmq)))
    · have h2 : ‖α z * m z‖ = ‖(1 - (t : ℝ) : ℂ) * (β z * conj (m z))‖ := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      have h3 : ‖(1 - (t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        constructor <;> linarith [t.2.1, t.2.2]
      have h4 : 0 < ‖m z‖ := norm_pos_iff.2 (hm0 z hz)
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj] at h2
      have h5 := hαβ z hz
      have h6 : ‖(1 - (t : ℝ) : ℂ)‖ * (‖β z‖ * ‖m z‖) ≤ ‖β z‖ * ‖m z‖ :=
        mul_le_of_le_one_left (by positivity) h3
      nlinarith
  have h2 : HasWinding (fun z => α 0 * m z) w := by
    have hmem : ∀ t : unitInterval, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        (1 - (t : ℝ) : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := fun t z hz => by
      rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 hz, mul_one,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    refine (HasWinding.homotopy (H := fun t z => α ((1 - (t : ℝ) : ℂ) * z) * m z) ?_
      (fun t z hz => mul_ne_zero (hα0 _ (hmem t z hz)) (hm0 z hz)) (h1.congr fun z hz => by
        simp)).congr fun z hz => by simp
    exact (hα.comp (by fun_prop) fun q hq => hmem q.1 q.2 hq.2).mul hmq
  have h3 := hα0 0 (by simp)
  exact (h2.const_mul (α 0)⁻¹).congr fun z hz => (inv_mul_cancel_left₀ h3 _).symm

end FurtherProofs.KuperbergFramed

end
