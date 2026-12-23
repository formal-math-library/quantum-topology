/-
Two maps of the circle which describe a detour through a handle.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleMissesPoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A detour through a handle

A curve through two joined handles differs from a parallel of the first one by a closed curve which
runs once along the second handle, and its frames turn once.  In coordinates both are given by a map
of the circle of odd degree.

## Main results

* `Circle.degree_eq_of_forall_ne`: maps of the circle whose quotient misses a point.
* `HandleCalculus.Gompf.exists_detour`: the two maps of a detour.
-/

open Set Function
open scoped Real

noncomputable section

/-- Two maps of the circle whose quotient misses a point have the same degree. -/
theorem Circle.degree_eq_of_forall_ne {f g : C(Circle, Circle)} (c : Circle)
    (h : ∀ z, f z ≠ c * g z) : Circle.degree f = Circle.degree g := by
  have h1 := Circle.degree_zpow_mul_zpow f g 1 (-1)
  rw [Circle.degree_eq_zero_iff_nullhomotopic.2] at h1
  · linarith
  · refine Circle.nullhomotopic_of_forall_ne _ c fun z hz => h z ?_
    simpa [mul_inv_eq_iff_eq_mul] using hz

namespace HandleCalculus.Gompf

/-- The sine of twice the angle of slope `x` is a positive multiple of `x`. -/
private theorem exists_sin_two_mul_arctan (x : ℝ) :
    ∃ k > 0, Real.sin (2 * Real.arctan x) = k * x :=
  ⟨2 / √(1 + x ^ 2) * Real.cos (Real.arctan x), mul_pos (by positivity) (Real.cos_arctan_pos x), by
    rw [Real.sin_two_mul, Real.sin_arctan]
    ring⟩

/-- The squares of the coordinates. -/
private theorem sq_add_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rwa [Complex.normSq_apply, ← sq, ← sq] at h

private theorem exp_im (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem exp_re (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The way along the circle of the handle. -/
private theorem exists_way {ρ : ℝ} (hρ : 0 < ρ) : ∃ a : C(Circle, Circle), Circle.degree a = 1 ∧
    (∀ z : Circle, (z : ℂ).re ≤ 0 → a z = Circle.exp (-2 * Real.arctan (ρ * (z : ℂ).im))) ∧
      ∀ z : Circle, 0 ≤ (z : ℂ).re → a z = Circle.exp (π + 2 * Real.arctan ((z : ℂ).im / ρ)) := by
  have h0 : ∀ z : Circle, (z : ℂ).re = 0 → Circle.exp (-2 * Real.arctan (ρ * (z : ℂ).im)) =
      Circle.exp (π + 2 * Real.arctan ((z : ℂ).im / ρ)) := fun z hz => by
    have h1 := Real.arctan_inv_of_pos hρ
    have h2 := sq_add_sq z
    rw [hz, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at h2
    rcases h2 with h | h
    · rw [h, mul_one, one_div, h1, show π + 2 * (π / 2 - Real.arctan ρ) =
        -2 * Real.arctan ρ + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · rw [h, mul_neg_one, neg_div, one_div, Real.arctan_neg, Real.arctan_neg, h1]
      congr 1
      ring
  have hre : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  let a : C(Circle, Circle) := ⟨fun z => if (z : ℂ).re ≤ 0 then
    Circle.exp (-2 * Real.arctan (ρ * (z : ℂ).im)) else
      Circle.exp (π + 2 * Real.arctan ((z : ℂ).im / ρ)),
    Continuous.if_le (by fun_prop) (by fun_prop) hre continuous_const h0⟩
  have h1 : ∀ z : Circle, (z : ℂ).re ≤ 0 → a z = Circle.exp (-2 * Real.arctan (ρ * (z : ℂ).im)) :=
    fun z hz => if_pos hz
  have h2 : ∀ z : Circle, 0 ≤ (z : ℂ).re →
      a z = Circle.exp (π + 2 * Real.arctan ((z : ℂ).im / ρ)) := fun z hz => by
    rcases hz.eq_or_lt with h | h
    · exact (h1 z h.ge).trans (h0 z h.symm)
    · exact if_neg h.not_ge
  refine ⟨a, (Circle.degree_eq_of_forall_ne 1 fun z hz => ?_).trans Circle.degree_id, h1, h2⟩
  rw [one_mul, ContinuousMap.id_apply] at hz
  have hz' : (z : ℂ).im = 0 := by
    rcases le_total (z : ℂ).re 0 with h | h
    · obtain ⟨k, hk, hk'⟩ := exists_sin_two_mul_arctan (ρ * (z : ℂ).im)
      have h3 := congrArg (fun w : Circle => (w : ℂ).im) ((h1 z h).symm.trans hz)
      simp only [exp_im, neg_mul, Real.sin_neg, hk'] at h3
      have : (1 + k * ρ) * (z : ℂ).im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    · obtain ⟨k, hk, hk'⟩ := exists_sin_two_mul_arctan ((z : ℂ).im / ρ)
      have h3 := congrArg (fun w : Circle => (w : ℂ).im) ((h2 z h).symm.trans hz)
      simp only [exp_im, add_comm π, Real.sin_add_pi, hk'] at h3
      have : (1 + k / ρ) * (z : ℂ).im = 0 := by
        rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
        linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rcases le_total (z : ℂ).re 0 with h | h
  · have h3 := congrArg (fun w : Circle => (w : ℂ).re) ((h1 z h).symm.trans hz)
    simp only [hz', mul_zero, Real.arctan_zero, exp_re, Real.cos_zero] at h3
    linarith
  · have h3 := congrArg (fun w : Circle => (w : ℂ).re) ((h2 z h).symm.trans hz)
    simp only [hz', zero_div, mul_zero, Real.arctan_zero, add_zero, exp_re, Real.cos_pi] at h3
    linarith

/-- The turn of the frames. -/
private theorem exists_frameTurn {ρ : ℝ} (hρ : 0 < ρ) : ∃ τ : C(Circle, Circle),
    Circle.degree τ = -1 ∧ (∀ z : Circle, (z : ℂ).re ≤ 0 → (τ z : ℂ) = -1) ∧
      ∀ z : Circle, 0 ≤ (z : ℂ).re → ∃ c : ℝ, 0 < c ∧
        c * (τ z : ℂ).re = 2 * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) / (ρ ^ 2 + (z : ℂ).im ^ 2) ∧
        c * (τ z : ℂ).im = -4 * (z : ℂ).re * (z : ℂ).im / (ρ ^ 2 + (z : ℂ).re ^ 2) := by
  have hre : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  let x : Circle → ℝ := fun z => 2 * ((z : ℂ).re * |(z : ℂ).re| - (z : ℂ).im ^ 2) /
    (ρ ^ 2 + (z : ℂ).im ^ 2)
  let y : Circle → ℝ := fun z => -4 * max (z : ℂ).re 0 * (z : ℂ).im / (ρ ^ 2 + (z : ℂ).re ^ 2)
  let v : Circle → ℂ := fun z => ⟨x z, y z⟩
  have hx : Continuous x := Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity
  have hy : Continuous y := Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity
  have hv : Continuous v := Complex.equivRealProdCLM.symm.continuous.comp (hx.prodMk hy)
  have hneg : ∀ z : Circle, (z : ℂ).re ≤ 0 → x z = -(2 / (ρ ^ 2 + (z : ℂ).im ^ 2)) ∧ y z = 0 :=
    fun z hz => by
      have h := sq_add_sq z
      refine ⟨?_, by simp [y, max_eq_right hz]⟩
      simp only [x, abs_of_nonpos hz]
      rw [← neg_div]
      congr 1
      linarith
  have hpos : ∀ z : Circle, 0 ≤ (z : ℂ).re →
      x z = 2 * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) / (ρ ^ 2 + (z : ℂ).im ^ 2) ∧
        y z = -4 * (z : ℂ).re * (z : ℂ).im / (ρ ^ 2 + (z : ℂ).re ^ 2) := fun z hz => by
    simp only [x, y, abs_of_nonneg hz, max_eq_left hz, sq, and_self]
  -- the direction is never opposite to the conjugate
  have key : ∀ (z : Circle) (c : ℝ), 0 ≤ c → x z = -(c * (z : ℂ).re) → y z = c * (z : ℂ).im →
      False := fun z c hc hxz hyz => by
    have h := sq_add_sq z
    by_cases h0 : (z : ℂ).im = 0
    · rw [h0, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h
      rcases h with h | h
      · have := (hpos z (by rw [h]; norm_num)).1
        rw [hxz, h, h0] at this
        have h2 : 0 < 2 * ((1 : ℝ) ^ 2 - 0 ^ 2) / (ρ ^ 2 + 0 ^ 2) := by norm_num; positivity
        linarith
      · have := (hneg z (by rw [h]; norm_num)).1
        rw [hxz, h] at this
        have h2 : 0 < 2 / (ρ ^ 2 + (z : ℂ).im ^ 2) := by positivity
        linarith
    · rcases le_total (z : ℂ).re 0 with h1 | h1
      · have h2 := (hneg z h1).2
        rw [hyz, mul_eq_zero, or_iff_left h0] at h2
        have h3 := (hneg z h1).1
        rw [hxz, h2] at h3
        have h4 : 0 < 2 / (ρ ^ 2 + (z : ℂ).im ^ 2) := by positivity
        linarith
      · have h2 : (c + 4 * (z : ℂ).re / (ρ ^ 2 + (z : ℂ).re ^ 2)) * (z : ℂ).im = 0 := by
          rw [add_mul, ← hyz, (hpos z h1).2]
          ring
        have h3 : 0 ≤ 4 * (z : ℂ).re / (ρ ^ 2 + (z : ℂ).re ^ 2) := by positivity
        have h4 : 4 * (z : ℂ).re / (ρ ^ 2 + (z : ℂ).re ^ 2) = 0 := by
          linarith [(mul_eq_zero.1 h2).resolve_right h0]
        have h5 : (z : ℂ).re = 0 := by
          have : ρ ^ 2 + (z : ℂ).re ^ 2 ≠ 0 := by positivity
          simpa [this] using h4
        have h6 := (hneg z h5.le).1
        rw [hxz, h5, mul_zero] at h6
        have h7 : 0 < 2 / (ρ ^ 2 + (z : ℂ).im ^ 2) := by positivity
        linarith
  have hv0 : ∀ z, v z ≠ 0 := fun z hz => key z 0 le_rfl
    (by simpa using congrArg Complex.re hz) (by simpa using congrArg Complex.im hz)
  have hm : ∀ z, v z / ‖v z‖ ∈ Submonoid.unitSphere ℂ := fun z => mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hv0 z))]
  let τ : C(Circle, Circle) := ⟨fun z => ⟨v z / ‖v z‖, hm z⟩, Continuous.subtype_mk
    (hv.div (Complex.continuous_ofReal.comp hv.norm) fun z => by simpa using hv0 z) hm⟩
  have hτ : ∀ z, ‖v z‖ * (τ z : ℂ).re = x z ∧ ‖v z‖ * (τ z : ℂ).im = y z := fun z => by
    have h : (‖v z‖ : ℂ) * τ z = v z := mul_div_cancel₀ _ (by simpa using hv0 z)
    rw [← Complex.re_ofReal_mul, ← Complex.im_ofReal_mul, h]
    exact ⟨rfl, rfl⟩
  refine ⟨τ, (Circle.degree_eq_of_forall_ne (-1) fun z hz => ?_).trans (Circle.degree_zpow (-1)),
    fun z hz => ?_, fun z hz => ⟨‖v z‖, norm_pos_iff.2 (hv0 z), ?_⟩⟩
  · have h : (τ z : ℂ) = -(starRingEnd ℂ) z := by
      rw [hz, ContinuousMap.coe_mk, zpow_neg_one, neg_one_mul, Circle.coe_neg,
        Circle.coe_inv_eq_conj]
    refine key z ‖v z‖ (norm_nonneg _) ?_ ?_
    · rw [← (hτ z).1, h]
      simp
    · rw [← (hτ z).2, h]
      simp
  · obtain ⟨h1, h2⟩ := hτ z
    have h3 := norm_pos_iff.2 (hv0 z)
    rw [(hneg z hz).2, mul_eq_zero, or_iff_right h3.ne'] at h2
    have h4 := sq_add_sq (τ z)
    rw [h2, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h4
    refine Complex.ext (h4.resolve_left fun h => ?_) (by simpa using h2)
    rw [h, mul_one, (hneg z hz).1] at h1
    have h5 : 0 < 2 / (ρ ^ 2 + (z : ℂ).im ^ 2) := by positivity
    linarith
  · rw [(hτ z).1, (hτ z).2]
    exact hpos z hz

/-- **A detour through a handle**: the map `a` runs once along the circle of the handle, and the
frames are turned by `τ`. -/
theorem exists_detour {ρ : ℝ} (hρ : 0 < ρ) : ∃ a τ : C(Circle, Circle),
    Odd (Circle.degree a) ∧ Odd (Circle.degree τ) ∧
      (∀ z : Circle, (z : ℂ).re ≤ 0 →
        a z = Circle.exp (-2 * Real.arctan (ρ * (z : ℂ).im)) ∧ (τ z : ℂ) = -1) ∧
      ∀ z : Circle, 0 ≤ (z : ℂ).re →
        a z = Circle.exp (π + 2 * Real.arctan ((z : ℂ).im / ρ)) ∧ ∃ c : ℝ, 0 < c ∧
          c * (τ z : ℂ).re = 2 * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) / (ρ ^ 2 + (z : ℂ).im ^ 2) ∧
          c * (τ z : ℂ).im = -4 * (z : ℂ).re * (z : ℂ).im / (ρ ^ 2 + (z : ℂ).re ^ 2) := by
  obtain ⟨a, ha, ha1, ha2⟩ := exists_way hρ
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_frameTurn hρ
  exact ⟨a, τ, ha ▸ odd_one, hτ ▸ odd_neg_one, fun z hz => ⟨ha1 z hz, hτ1 z hz⟩,
    fun z hz => ⟨ha2 z hz, hτ2 z hz⟩⟩

end HandleCalculus.Gompf
