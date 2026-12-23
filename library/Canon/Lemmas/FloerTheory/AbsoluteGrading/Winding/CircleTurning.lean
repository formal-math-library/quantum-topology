/-
The turns of closed curves against a quartic section.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.FieldTurns

/-!
# The turns of a closed curve against a quartic section

A function without zeros on the circle has a whole number of turns, additive in products, unchanged
by homotopies and zero when the function keeps to the right half plane.  The turns of a curve
against a section of the fourth power of the tangent lines are those of the ratio of the fourth
power of the velocity to the section.  They are also those of the ratio for any field that points
to the left of the curve, which the logarithm along a family reads.

## Main definitions

* `FloerTheory.AbsoluteGrading.loopTurns f`: the turns of a function on the circle.
* `FloerTheory.AbsoluteGrading.circleTurning σ c`: four times the winding of a curve against `σ`.

## Main results

* `FloerTheory.AbsoluteGrading.loopTurns_eq_of_homotopy`: homotopy invariance.
* `FloerTheory.AbsoluteGrading.increment_fieldRatio_circle`: the logarithm of a transverse field.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {f f' : Circle → ℂ}

/-- The number of turns of a function on the circle without zeros. -/
def loopTurns (f : Circle → ℂ) : ℤ :=
  round (increment (fun t => f (Circle.exp t)) 0 (2 * π) / (2 * π * Complex.I)).re

/-- The function read on the angles is continuous. -/
theorem continuous_angle (hc : Continuous f) : Continuous fun t => f (Circle.exp t) :=
  hc.comp Circle.exp.continuous

/-- **The turns are the increment round the circle**, from any angle. -/
theorem loopTurns_mul_two_pi (hc : Continuous f) (h0 : ∀ t, f t ≠ 0) (b : ℝ) :
    (loopTurns f : ℂ) * (2 * π * Complex.I) =
      increment (fun t => f (Circle.exp t)) b (b + 2 * π) := by
  set F : ℝ → ℂ := fun t => f (Circle.exp t) with hF
  have hper : ∀ t, F (t + 2 * π) = F t := fun t => by
    simp only [hF, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (increment F 0 (2 * π)) = 1 by
    rw [exp_increment (continuous_angle hc).continuousOn fun t _ => h0 _]
    simp only [Circle.exp_two_pi, Circle.exp_zero, div_self (h0 _)])
  have hb : increment F b (b + 2 * π) = increment F 0 (2 * π) := by
    have e₁ := increment_add_turns (continuous_angle hc) (fun t => h0 _) hper 0 b 1
    have e₂ := increment_add (p := -(|b| + 2 * π)) (q := |b| + 2 * π) (a := (0 : ℝ)) (b := b)
      (c := b + 2 * π) (continuous_angle hc).continuousOn (fun t _ => h0 _)
      (abs_le.1 (by simp [Real.pi_pos.le, add_nonneg]))
      (abs_le.1 (by linarith [Real.pi_pos]))
      (abs_le.1 ((abs_add_le _ _).trans (by rw [abs_of_pos Real.two_pi_pos])))
    simp only [Int.cast_one, one_mul, zero_add] at e₁
    linear_combination e₂ + e₁
  rw [loopTurns, hb, hm, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
    round_intCast]

/-- **Turns add** in products. -/
theorem loopTurns_mul (hc : Continuous f) (h0 : ∀ t, f t ≠ 0) (hc' : Continuous f')
    (h0' : ∀ t, f' t ≠ 0) : loopTurns (f * f') = loopTurns f + loopTurns f' := by
  have e := loopTurns_mul_two_pi (hc.mul hc') (fun t => mul_ne_zero (h0 t) (h0' t)) 0
  simp only [Pi.mul_apply] at e
  rw [increment_mul (continuous_angle hc).continuousOn (fun t _ => h0 _)
    (continuous_angle hc').continuousOn fun t _ => h0' _, ← loopTurns_mul_two_pi hc h0,
    ← loopTurns_mul_two_pi hc' h0', ← add_mul] at e
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero e

/-- **A function in the right half plane** has no turns. -/
theorem loopTurns_eq_zero_of_re_pos (hc : Continuous f) (h : ∀ t, 0 < (f t).re) :
    loopTurns f = 0 := by
  have h0 : ∀ t, f t ≠ 0 := fun t e => (h t).ne' (by rw [e, Complex.zero_re])
  have e := loopTurns_mul_two_pi hc h0 0
  rw [zero_add, increment_eq (L := fun t => Complex.log (f (Circle.exp t)))
    (ContinuousOn.clog (continuous_angle hc).continuousOn fun t _ => Or.inl (h _))
    fun t _ => Complex.exp_log (h0 _), Circle.exp_two_pi, Circle.exp_zero, sub_self,
    mul_eq_zero, or_iff_left Complex.two_pi_I_ne_zero] at e
  exact_mod_cast e

/-- A constant has no turns. -/
theorem loopTurns_const {z : ℂ} (hz : z ≠ 0) : loopTurns (fun _ => z) = 0 := by
  have e := loopTurns_mul_two_pi (f := fun _ => z) continuous_const (fun _ => hz) 0
  rw [zero_add, increment_eq (L := fun _ => Complex.log z) continuousOn_const
    fun t _ => Complex.exp_log hz, sub_self, mul_eq_zero,
    or_iff_left Complex.two_pi_I_ne_zero] at e
  exact_mod_cast e

/-- **Turns are unchanged by homotopies** through functions without zeros. -/
theorem loopTurns_eq_of_homotopy {H : ℝ × Circle → ℂ} (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H (s, t) ≠ 0) :
    loopTurns (fun t => H (0, t)) = loopTurns fun t => H (1, t) := by
  set F : ℝ × ℝ → ℂ := fun p => H (p.1, Circle.exp p.2) with hF
  have hcF : ContinuousOn F (uIcc 0 1 ×ˢ uIcc 0 (2 * π)) := hH.comp
    (continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd)).continuousOn
    fun p hp => ⟨uIcc_of_le (zero_le_one (α := ℝ)) ▸ hp.1, mem_univ _⟩
  have e := rectIncrement_eq_zero hcF fun p hp =>
    h0 _ (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hp.1) _
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, Continuous fun t => H (s, t) := fun s hs =>
    hH.comp_continuous (continuous_const.prodMk continuous_id) fun t => ⟨hs, mem_univ _⟩
  have e₀ := loopTurns_mul_two_pi (hc 0 ⟨le_rfl, zero_le_one⟩) (h0 0 ⟨le_rfl, zero_le_one⟩) 0
  have e₁ := loopTurns_mul_two_pi (hc 1 ⟨zero_le_one, le_rfl⟩) (h0 1 ⟨zero_le_one, le_rfl⟩) 0
  rw [zero_add] at e₀ e₁
  rw [rectIncrement, show (fun x => F (x, 2 * π)) = fun x => F (x, 0) by
    simp [hF], show (fun t => F (1, t)) = fun t => H (1, Circle.exp t) from rfl,
    show (fun t => F (0, t)) = fun t => H (0, Circle.exp t) from rfl, ← e₀, ← e₁] at e
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  linear_combination -e

/-! ### Curves on a surface -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The ratio of the fourth power of the velocity of a curve to the section. -/
def velocityRatio (σ : S → ℂ) (c : Circle → S) (t : Circle) : ℂ :=
  velocity c t ^ 4 / σ (c t)

/-- **The turns of a curve against a section**, four times its winding. -/
def circleTurning (σ : S → ℂ) (c : Circle → S) : ℤ :=
  loopTurns (velocityRatio σ c)

/-- The ratio has no zero. -/
theorem velocityRatio_ne_zero {σ : S → ℂ} {c : Circle → S} (hv : ∀ t, velocity c t ≠ 0)
    (hσ0 : ∀ t, σ (c t) ≠ 0) (t : Circle) : velocityRatio σ c t ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (hv t)) (hσ0 t)

variable [RiemannSurface S] {V σ : S → ℂ} {c : Circle → S}

/-- The ratio is continuous. -/
theorem continuous_velocityRatio
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (hσ0 : ∀ t, σ (c t) ≠ 0) :
    Continuous (velocityRatio σ c) := by
  have hcc : Continuous c := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    exact hc.continuous
  refine continuous_iff_continuousAt.2 fun t => ?_
  set x := c t
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hs := mem_chart_source ℂ x
  have hd : ∀ p ∈ (chartAt ℂ x).source,
      deriv (chartAt ℂ x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hm (mem_chart_source ℂ _) hp
  have hnear : ∀ᶠ s in 𝓝 t, c s ∈ (chartAt ℂ x).source :=
    hcc.continuousAt.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds hs)
  refine ((((continuousAt_coordVelocity hc hs).pow 4).div
    (((hσ _ hm).continuousAt ((chartAt ℂ x).open_source.mem_nhds hs)).comp hcc.continuousAt)
    (mul_ne_zero (pow_ne_zero _ (hd x hs)) (hσ0 t))).congr ?_)
  filter_upwards [hnear] with s hsx
  simp only [Pi.div_apply, Pi.pow_apply, velocityRatio, Function.comp_apply, quarticComponent,
    coordVelocity_eq hc hsx, component, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (hd _ hsx))

/-- The quotient of a field and the velocity is continuous. -/
theorem continuous_field_div_velocity (hV : IsContinuousField V)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ t, velocity c t ≠ 0) : Continuous fun t => V (c t) / velocity c t := by
  have hcc : Continuous c := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    exact hc.continuous
  refine continuous_iff_continuousAt.2 fun t => ?_
  set x := c t
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hs := mem_chart_source ℂ x
  have hd : ∀ p ∈ (chartAt ℂ x).source,
      deriv (chartAt ℂ x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hm (mem_chart_source ℂ _) hp
  have hnear : ∀ᶠ s in 𝓝 t, c s ∈ (chartAt ℂ x).source :=
    hcc.continuousAt.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds hs)
  refine ((((hV _ hm).continuousAt ((chartAt ℂ x).open_source.mem_nhds hs)).comp
    hcc.continuousAt).div (continuousAt_coordVelocity hc hs) ?_).congr ?_
  · rw [coordVelocity_eq hc hs, component]
    exact mul_ne_zero (hd x hs) (hv t)
  filter_upwards [hnear] with s hsx
  simp only [Pi.div_apply, Function.comp_apply, coordVelocity_eq hc hsx, component]
  exact mul_div_mul_left _ _ (hd _ hsx)

/-- **A field to the left of a curve** reads its turns: the increment of the ratio round the curve
is that of the velocity. -/
theorem increment_fieldRatio_circle (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hleft : ∀ t, 0 < (conj (velocity c t) * V (c t)).im) (hσ0 : ∀ t, σ (c t) ≠ 0) (b : ℝ) :
    increment (fieldRatio V σ c) b (b + 2 * π) =
      (circleTurning σ c : ℂ) * (2 * π * Complex.I) := by
  have hv : ∀ t, velocity c t ≠ 0 := fun t e => by simpa [e] using hleft t
  have hV0 : ∀ t, V (c t) ≠ 0 := fun t e => by simpa [e] using hleft t
  set w : Circle → ℂ := fun t => -Complex.I * (V (c t) / velocity c t) with hw
  have hwc : Continuous w := continuous_const.mul (continuous_field_div_velocity hV hc hv)
  have hwre : ∀ t, 0 < (w t).re := fun t => by
    have e : V (c t) / velocity c t =
        conj (velocity c t) * V (c t) / (Complex.normSq (velocity c t) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self,
        mul_div_mul_left _ _ ((map_ne_zero _).2 (hv t))]
    rw [show (w t).re = (V (c t) / velocity c t).im by simp [hw], e, Complex.div_ofReal_im]
    exact div_pos (hleft t) (Complex.normSq_pos.2 (hv t))
  have hw0 : ∀ t, w t ≠ 0 := fun t e => (hwre t).ne' (by rw [e, Complex.zero_re])
  have hrc := continuous_velocityRatio hσ hc hσ0
  have hr0 := velocityRatio_ne_zero hv hσ0
  have hfield : fieldRatio V σ c = fun t => (w * w * (w * w) * velocityRatio σ c) (Circle.exp t) :=
    funext fun t => by
      have := hv (Circle.exp t)
      simp only [fieldRatio, Pi.mul_apply, hw, velocityRatio]
      field_simp
      ring_nf
      simp [Complex.I_pow_four]
  rw [hfield, ← loopTurns_mul_two_pi (((hwc.mul hwc).mul (hwc.mul hwc)).mul hrc)
      (fun t => mul_ne_zero (mul_ne_zero (mul_ne_zero (hw0 t) (hw0 t))
        (mul_ne_zero (hw0 t) (hw0 t))) (hr0 t)),
    loopTurns_mul ((hwc.mul hwc).mul (hwc.mul hwc))
      (fun t => mul_ne_zero (mul_ne_zero (hw0 t) (hw0 t)) (mul_ne_zero (hw0 t) (hw0 t))) hrc hr0,
    loopTurns_mul (hwc.mul hwc) (fun t => mul_ne_zero (hw0 t) (hw0 t)) (hwc.mul hwc)
      fun t => mul_ne_zero (hw0 t) (hw0 t), loopTurns_mul hwc hw0 hwc hw0,
    loopTurns_eq_zero_of_re_pos hwc hwre, circleTurning]
  simp

/-- **A change of the section** changes the turns by those of the quotient. -/
theorem circleTurning_sub {σ' : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hσ' : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ' φ) φ.source)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ t, velocity c t ≠ 0) (hσ0 : ∀ t, σ (c t) ≠ 0) (hσ0' : ∀ t, σ' (c t) ≠ 0) :
    circleTurning σ c - circleTurning σ' c = loopTurns fun t => σ' (c t) / σ (c t) := by
  set q : Circle → ℂ := fun t => σ' (c t) / σ (c t) with hq
  have hq0 : ∀ t, q t ≠ 0 := fun t => div_ne_zero (hσ0' t) (hσ0 t)
  have hqc : Continuous q := by
    refine ((continuous_velocityRatio hσ hc hσ0).div (continuous_velocityRatio hσ' hc hσ0')
      (velocityRatio_ne_zero hv hσ0')).congr fun t => ?_
    have := hv t
    simp only [hq, Pi.div_apply, velocityRatio]
    field_simp
  have h : velocityRatio σ c = velocityRatio σ' c * q := funext fun t => by
    have := hσ0' t
    simp only [Pi.mul_apply, velocityRatio, hq]
    field_simp
  rw [circleTurning, circleTurning, h, loopTurns_mul (continuous_velocityRatio hσ' hc hσ0')
    (velocityRatio_ne_zero hv hσ0') hqc hq0, add_sub_cancel_left]

end FloerTheory.AbsoluteGrading
