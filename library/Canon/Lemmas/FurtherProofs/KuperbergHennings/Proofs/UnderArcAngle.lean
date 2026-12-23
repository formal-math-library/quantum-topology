/-
The direction of the arcs of a planar open book.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UnderArc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The direction of the arcs of a planar open book

The image of a vertical line beside a slot under the monodromy of a framed pure braid is vertical
far from the slots and near the slot.  In between its direction makes as many full turns as the
framing of the slot says.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsArcAngle w κ d k α`: the function `α` is the angle of the
  direction of the image of a line.

## Main results

* `FurtherProofs.KuperbergHennings.exists_underArc_angle`: the angle exists.
* `FurtherProofs.KuperbergHennings.IsArcAngle.eq_of_near`: the angle near the slot.
-/

open scoped ContDiff Topology
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-! ### Angles -/

/-- An angle which points to the upper half-plane stays in one half-turn. -/
theorem mem_Icc_of_sin_nonneg {θ : ℝ → ℝ} {a b : ℝ} (hθ : ContinuousOn θ (Icc a b))
    (h : ∀ t ∈ Icc a b, 0 ≤ Real.sin (θ t)) {m : ℤ}
    (ha : θ a ∈ Icc (m * (2 * Real.pi)) (m * (2 * Real.pi) + Real.pi)) {t : ℝ} (ht : t ∈ Icc a b) :
    θ t ∈ Icc (m * (2 * Real.pi)) (m * (2 * Real.pi) + Real.pi) := by
  have hpi := Real.pi_pos
  have hat : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hneg : ∀ y, 0 < y → y < Real.pi → Real.sin (m * (2 * Real.pi) + Real.pi + y) < 0 ∧
      Real.sin (m * (2 * Real.pi) - y) < 0 := fun y h0 h1 => by
    rw [show (m : ℝ) * (2 * Real.pi) + Real.pi + y = y + Real.pi + m * (2 * Real.pi) by ring,
      show (m : ℝ) * (2 * Real.pi) - y = -y + m * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_neg]
    have := Real.sin_pos_of_pos_of_lt_pi h0 h1
    constructor <;> linarith
  constructor
  · by_contra hcon
    rw [not_le] at hcon
    set y := min (m * (2 * Real.pi) - θ t) (Real.pi / 2)
    have hy : 0 < y := lt_min (by linarith) (by linarith)
    have hy' : y < Real.pi := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨t', ht', he⟩ := intermediate_value_Icc' ht.1 (hθ.mono hat)
      (show m * (2 * Real.pi) - y ∈ Icc (θ t) (θ a) from
        ⟨by linarith [min_le_left (m * (2 * Real.pi) - θ t) (Real.pi / 2)], by linarith [ha.1]⟩)
    have := h t' (hat ht')
    rw [he] at this
    linarith [(hneg y hy hy').2]
  · by_contra hcon
    rw [not_le] at hcon
    set y := min (θ t - (m * (2 * Real.pi) + Real.pi)) (Real.pi / 2)
    have hy : 0 < y := lt_min (by linarith) (by linarith)
    have hy' : y < Real.pi := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨t', ht', he⟩ := intermediate_value_Icc ht.1 (hθ.mono hat)
      (show m * (2 * Real.pi) + Real.pi + y ∈ Icc (θ a) (θ t) from
        ⟨by linarith [ha.2], by
          linarith [min_le_left (θ t - (m * (2 * Real.pi) + Real.pi)) (Real.pi / 2)]⟩)
    have := h t' (hat ht')
    rw [he] at this
    linarith [(hneg y hy hy').1]

/-- An angle in a half-turn is determined by its cosine. -/
theorem eq_of_cos_eq {x y : ℝ} {m : ℤ}
    (h : x ∈ Icc (m * (2 * Real.pi)) (m * (2 * Real.pi) + Real.pi)) (hy : y ∈ Icc 0 Real.pi)
    (hc : Real.cos x = Real.cos y) : x = m * (2 * Real.pi) + y := by
  have h1 := Real.injOn_cos
    (show x - m * (2 * Real.pi) ∈ Icc 0 Real.pi from ⟨by linarith [h.1], by linarith [h.2]⟩) hy
    (by rw [Real.cos_sub_int_mul_two_pi, hc])
  linarith

/-- The end of a half-turn. -/
theorem eq_of_sin_eq_zero {x : ℝ} {m : ℤ}
    (h : x ∈ Icc (m * (2 * Real.pi)) (m * (2 * Real.pi) + Real.pi)) (hs : Real.sin x = 0)
    (hc : Real.cos x < 0) : x = m * (2 * Real.pi) + Real.pi := by
  refine eq_of_cos_eq h ⟨Real.pi_pos.le, le_rfl⟩ ?_
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : (Real.cos x + 1) * (Real.cos x - 1) = 0 := by
    rw [hs] at h1
    linarith
  linarith [(mul_eq_zero.1 h2).resolve_right (by linarith), Real.cos_pi]

/-- Two angles of the same directions which agree at the start of an interval agree. -/
theorem eq_of_cos_eq_of_sin_eq {θ φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hθ : ContinuousOn θ (Icc a b))
    (hφ : ContinuousOn φ (Icc a b)) (hc : ∀ t ∈ Icc a b, Real.cos (θ t) = Real.cos (φ t))
    (hs : ∀ t ∈ Icc a b, Real.sin (θ t) = Real.sin (φ t)) (ha : θ a = φ a) : θ b = φ b := by
  have hpi := Real.pi_pos
  have h0 : ∀ t ∈ Icc a b, Real.sin (θ t - φ t) = 0 := fun t ht => by
    rw [Real.sin_sub, hc t ht, hs t ht]
    ring
  have h1 := (mem_Icc_of_sin_nonneg (θ := fun t => θ t - φ t) (m := 0) (hθ.sub hφ)
    (fun t ht => (h0 t ht).ge) (by simp [ha, hpi.le]) ⟨hab, le_rfl⟩).1
  have h2 := (mem_Icc_of_sin_nonneg (θ := fun t => φ t - θ t) (m := 0) (hφ.sub hθ)
    (fun t ht => by rw [← neg_sub, Real.sin_neg, h0 t ht, neg_zero]) (by simp [ha, hpi.le])
    ⟨hab, le_rfl⟩).1
  simp only [Int.cast_zero, zero_mul, sub_nonneg] at h1 h2
  exact le_antisymm h2 h1

/-- The angle of a vector in polar coordinates. -/
theorem cos_eq_and_sin_eq {r r' x y : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hc : r * Real.cos x = r' * Real.cos y) (hs : r * Real.sin x = r' * Real.sin y) :
    Real.cos x = Real.cos y ∧ Real.sin x = Real.sin y := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  have h3 : r = r' := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    linear_combination r * Real.cos x * hc + r' * Real.cos y * hc + r * Real.sin x * hs +
      r' * Real.sin y * hs - r ^ 2 * h1 + r' ^ 2 * h2
  rw [h3] at hc hs
  exact ⟨mul_left_cancel₀ hr'.ne' hc, mul_left_cancel₀ hr'.ne' hs⟩

/-! ### The angle of an arc -/

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **The angle of the direction of the image of a line beside the slot `k`.**  It is a quarter
turn far from the slots, and near the slot a quarter turn less `κ k` full turns. -/
theorem exists_underArc_angle (κ : Fin n → ℤ) (k : Fin n) (d : ℝ) :
    ∃ α : ℝ → ℝ, Continuous α ∧
      (∀ s, deriv (underArc w κ (k.val + d)) s =
        ‖deriv (underArc w κ (k.val + d)) s‖ * Complex.exp (α s * I)) ∧
      (∀ s, 1 < |s| → α s = Real.pi / 2) ∧
      ∀ s : ℝ, ‖(d : ℂ) + s * I‖ < 1 / 15 → α s = Real.pi / 2 - 2 * Real.pi * κ k := by
  let v : ℝ × ℝ → ℂ := fun x => fderiv ℝ (pageFlow w κ x.1) (((k.val + d : ℝ) : ℂ) + x.2 * I) I
  have hv0 : ∀ x, v x / I ≠ 0 := fun x =>
    div_ne_zero (fderiv_pageFlow_ne_zero _ _ Complex.I_ne_zero) Complex.I_ne_zero
  have hv : Continuous v := by
    have h : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℂ => pageFlow w κ y.1.1 y.2 :=
      contDiff_pageFlow (contDiff_fst.comp contDiff_fst) contDiff_snd
    exact (ContDiff.fderiv_apply (f := fun x : ℝ × ℝ => pageFlow w κ x.1) (m := 1) (n := 0)
      (h.of_le (WithTop.coe_le_coe.2 le_top))
      ((contDiff_column contDiff_const contDiff_snd).of_le (by simp)) contDiff_const
      (by norm_num)).continuous
  let H : C(unitInterval × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨v (x.1, x.2) / I, hv0 _⟩, by
      refine Continuous.subtype_mk (Continuous.div_const ?_ _) _
      exact hv.comp (by fun_prop)⟩
  have hfar : ∀ (t s : ℝ), 1 < |s| → v (t, s) = I := fun t s hs => by
    have he : pageFlow w κ t =ᶠ[𝓝 (((k.val + d : ℝ) : ℂ) + s * I)] id := by
      have hc : ContinuousAt (fun p : ℂ => |p.im|) (((k.val + d : ℝ) : ℂ) + s * I) := by fun_prop
      filter_upwards [hc.eventually_const_lt (by simpa using hs)] with p hp
      exact pageFlow_of_one_le hp.le
    simp only [v]
    rw [he.fderiv_eq, fderiv_id]
    rfl
  have hnear : ∀ (t s : ℝ), ‖(d : ℂ) + s * I‖ < 1 / 15 →
      v (t, s) = Complex.exp (((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I) * I := fun t s hs => by
    have he : pageFlow w κ t =ᶠ[𝓝 (((k.val + d : ℝ) : ℂ) + s * I)] fun p =>
        Braid.strand w k (w.length * t) +
          Complex.exp (((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I) * (p - k.val) := by
      have hc : ContinuousAt (fun p : ℂ => ‖p - k.val‖) (((k.val + d : ℝ) : ℂ) + s * I) := by
        fun_prop
      have hs' : ‖((k.val + d : ℝ) : ℂ) + s * I - k.val‖ < 1 / 15 := by
        rwa [show ((k.val + d : ℝ) : ℂ) + s * I - k.val = d + s * I by push_cast; ring]
      filter_upwards [hc.eventually_lt_const hs'] with p hp
      rw [← pageFlow_near k t hp.le, add_sub_cancel]
    have hd : HasFDerivAt (fun p : ℂ => Braid.strand w k (w.length * t) +
        Complex.exp (((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I) * (p - k.val)) _
        (((k.val + d : ℝ) : ℂ) + s * I) :=
      (((hasFDerivAt_id (𝕜 := ℝ) _).sub_const (k.val : ℂ)).const_mul
        (Complex.exp (((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I))).const_add _
    simp only [v]
    rw [he.fderiv_eq, hd.fderiv]
    rfl
  have H0 : ∀ s, H (0, s) =
      ⟨_, Complex.exp_ne_zero ((ContinuousMap.const _ 0 : C(ℝ, ℂ)) s)⟩ := fun s => by
    refine Subtype.ext ?_
    have h0 : pageFlow w κ 0 = id := funext (pageFlow_zero w κ)
    simp [H, v, h0]
  let Λ := Complex.isCoveringMap_exp.liftHomotopy H _ H0
  have hΛ : ∀ x, Complex.exp (Λ x) = H x := fun x =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H _ H0) x)
  have hΛ0 : ∀ p, Λ (0, p) = 0 := fun p =>
    Complex.isCoveringMap_exp.liftHomotopy_zero H _ H0 p
  have huniq : ∀ (p : ℝ) (L : C(unitInterval, ℂ)), L 0 = 0 →
      (∀ t, Complex.exp (L t) = H (t, p)) → Λ (1, p) = L 1 := fun p L hL0 hL =>
    congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => Λ (t, p)) (g₂ := L)
      (by fun_prop) L.continuous (funext fun t => Subtype.ext ((hΛ _).trans (hL t).symm)) 0
        ((hΛ0 p).trans hL0.symm)) 1
  refine ⟨fun s => Real.pi / 2 + (Λ (1, s)).im, by fun_prop, fun s => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · have h1 := hΛ (1, s)
    have h2 : ((H (1, s) : {z : ℂ // z ≠ 0}) : ℂ) = deriv (underArc w κ (k.val + d)) s / I := by
      rw [deriv_underArc]
      rfl
    rw [h2, eq_div_iff Complex.I_ne_zero] at h1
    have h3 : Complex.exp (Λ (1, s)) =
        (Real.exp (Λ (1, s)).re : ℂ) * Complex.exp ((Λ (1, s)).im * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [← h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp, h3]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    ring
  · have h1 := huniq s 0 rfl fun t => by
      simp only [H, ContinuousMap.coe_mk, hfar _ s hs, div_self Complex.I_ne_zero]
      simp
    simp [h1]
  · have h1 := huniq s ⟨fun t => ((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I, by fun_prop⟩ (by simp)
      fun t => by
        simp only [H, ContinuousMap.coe_mk, hnear _ s hs, mul_div_cancel_right₀ _ Complex.I_ne_zero]
    simp only [h1, ContinuousMap.coe_mk, Complex.im_ofReal_mul, Complex.I_im, Icc.coe_one]
    ring

variable {κ : Fin n → ℤ} {d : ℝ} {k : Fin n} {α : ℝ → ℝ}

variable (w κ d k α) in
/-- The function `α` is the angle of the direction of the image of the line beside the slot `k`. It
is a quarter turn far from the slots. -/
def IsArcAngle : Prop :=
  Continuous α ∧ (∀ s, deriv (underArc w κ (k.val + d)) s =
    ‖deriv (underArc w κ (k.val + d)) s‖ * Complex.exp (α s * I)) ∧
    ∀ s, 1 < |s| → α s = Real.pi / 2

/-- The angle of the image of a line near the slot. -/
theorem IsArcAngle.eq_of_near (h : IsArcAngle w κ d k α) {s : ℝ} (hs : s ≤ 2)
    (h1 : ‖(d : ℂ) + s * I‖ < 1 / 15) : α s = Real.pi / 2 - 2 * Real.pi * κ k := by
  obtain ⟨β, hβ, hβ1, hβ2, hβ3⟩ := exists_underArc_angle (w := w) κ k d
  have he : ∀ t, Complex.exp (α t * I) = Complex.exp (β t * I) := fun t =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (deriv_underArc_ne_zero _ t)))
      ((h.2.1 t).symm.trans (hβ1 t))
  rw [← hβ3 s h1]
  have h2 : (1 : ℝ) < |2| := by norm_num
  have := eq_of_cos_eq_of_sin_eq (θ := fun t => α (-t)) (φ := fun t => β (-t)) (a := -2) (b := -s)
    (by linarith) (h.1.comp continuous_neg).continuousOn (hβ.comp continuous_neg).continuousOn
    (fun t _ => by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (he (-t)))
    (fun t _ => by simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im (he (-t)))
    (by simp only [neg_neg, h.2.2 2 h2, hβ2 2 h2])
  simpa using this

end FurtherProofs.KuperbergHennings

end
