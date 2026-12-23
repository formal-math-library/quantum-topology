/-
The area of the points of the hyperbolic plane spanned by finitely many forms.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Spans of boundary points have bounded area

A point `z` of the half-plane is the quadratic form `(‖z‖² s² + 2 x s t + t²) / y`, of determinant
one, and a point of the circle at infinity the square of a linear form.  The points that are
combinations with non-negative coefficients of `M` given squares lie in boundedly many ideal
triangles: three squares suffice for each, and a change of coordinates moves the triangle into the
standard one, whose area is finite.  So they have bounded area, wherever the given points are.

## Main definitions

* `Kleinian.AreaBound.pointForm`, `Kleinian.AreaBound.squareForm`: the forms.

## Main results

* `Kleinian.AreaBound.exists_volume_span_le`: the bound.
-/

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

noncomputable section

namespace Kleinian.AreaBound

/-- The form of a point of the half-plane, by its three coefficients. -/
def pointForm (z : ℍ) : Fin 3 → ℝ :=
  ![(z.re ^ 2 + z.im ^ 2) / z.im, z.re / z.im, 1 / z.im]

/-- The square of a linear form, by its three coefficients. -/
def squareForm (w : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![w 0 ^ 2, w 0 * w 1, w 1 ^ 2]

/-- The linear action on forms. -/
def formAct (g : SL(2, ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![g 0 0 ^ 2 * v 0 + 2 * (g 0 0 * g 0 1) * v 1 + g 0 1 ^ 2 * v 2,
    g 0 0 * g 1 0 * v 0 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * v 1 + g 0 1 * g 1 1 * v 2,
    g 1 0 ^ 2 * v 0 + 2 * (g 1 0 * g 1 1) * v 1 + g 1 1 ^ 2 * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

/-- The action on forms carries the square of a vector to that of its image. -/
theorem formAct_squareForm (g : SL(2, ℝ)) (w : Fin 2 → ℝ) :
    formAct g (squareForm w) =
      squareForm ![g 0 0 * w 0 + g 0 1 * w 1, g 1 0 * w 0 + g 1 1 * w 1] := by
  ext i
  fin_cases i <;> simp [formAct, squareForm] <;> ring

/-- The form of a point follows the Möbius action. -/
theorem pointForm_smul (g : SL(2, ℝ)) (z : ℍ) : pointForm (g • z) = formAct g (pointForm z) := by
  have hc := UpperHalfPlane.coe_specialLinearGroup_apply (R := ℝ) g z
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
  set d : ℂ := (g 1 0 : ℂ) * z + g 1 1
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  have hy := z.im_pos
  set n : ℝ := (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2
  have hn : Complex.normSq d = n := by
    simp [Complex.normSq_apply, d, n]
    ring
  have hn0 : 0 < n := by
    rcases eq_or_ne (g 1 0) 0 with h | h
    · have : g 1 1 ≠ 0 := fun h' => by simp [h, h'] at hdet
      simp only [n, h, zero_mul, zero_add]
      positivity
    · positivity
  have hre : (g • z).re =
      ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) / n := by
    rw [← UpperHalfPlane.coe_re, hc, Complex.div_re, hn, ← add_div]
    simp [d]
    ring
  have him : (g • z).im = z.im / n := by
    rw [← UpperHalfPlane.coe_im, hc, Complex.div_im, hn, ← sub_div]
    simp [d]
    congr 1
    linear_combination z.im * hdet
  ext i
  fin_cases i <;> simp [formAct, pointForm, hre, him] <;> field_simp
  · simp only [n]
    linear_combination
      (-(g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * z.im ^ 2) * hdet
  · ring
  · simp only [n]
    ring

/-- A rectangle of the half-plane has bounded area. -/
theorem volume_rectangle_le {e r a b : ℝ} (ha : 0 < a) :
    volume {z : ℍ | |z.re - e| ≤ r ∧ z.im ∈ Icc a b} ≤
      ENNReal.ofReal (1 / a ^ 2) * (ENNReal.ofReal (2 * r) * ENNReal.ofReal (b - a)) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  set T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Icc (e - r) (e + r) ×ˢ Icc a b)
  have hT : MeasurableSet T := by
    exact Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hsub : (↑) '' {z : ℍ | |z.re - e| ≤ r ∧ z.im ∈ Icc a b} ⊆ T := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    rw [abs_le] at h1
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, h2⟩
  refine (lintegral_mono_set hsub).trans ((setLIntegral_mono measurable_const
    fun z hz => ?_).trans (le_of_eq (setLIntegral_const T (ENNReal.ofReal (1 / a ^ 2)))) |>.trans
    (le_of_eq ?_))
  · have hz2 : a ≤ z.im := hz.2.1
    have hz0 : 0 < z.im := ha.trans_le hz2
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    simp [Real.norm_of_nonneg hz0.le]
    gcongr
  · congr 1
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    congr 2
    ring

/-- The standard triangles have finite area. -/
theorem exists_volume_standard_le :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ volume {z : ℍ | |z.re| ≤ 1 ∧ |z.re| ≤ z.re ^ 2 + z.im ^ 2} ≤ A := by
  set K : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (16 * (1 / 2) ^ n)
  have hK : ∑' n, K n ≠ ⊤ :=
    (summable_geometric_two.mul_left 16).tsum_ofReal_ne_top
  set top : ℕ → Set ℍ := fun n => {z | |z.re - 0| ≤ 1 ∧ z.im ∈ Icc (2 ^ n / 4) (2 ^ (n + 1) / 4)}
  set bot : ℝ → ℕ → Set ℍ := fun e n =>
    {z | |z.re - e| ≤ 2 * ((1 / 2) ^ n / 4) ^ 2 ∧
      z.im ∈ Icc ((1 / 2) ^ (n + 1) / 4) ((1 / 2) ^ n / 4)}
  have htop : ∀ n, volume (top n) ≤ K n := fun n => by
    refine (volume_rectangle_le (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div_pow]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    field_simp
    simp only [pow_succ]
    nlinarith
  have hbot : ∀ e n, volume (bot e n) ≤ K n := fun e n => by
    refine (volume_rectangle_le (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    field_simp
    simp only [pow_succ]
    nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) hp]
  refine ⟨∑' n, K n + (∑' n, K n + (∑' n, K n + ∑' n, K n)), by simp [hK],
    (measure_mono (t := (⋃ n, top n) ∪ ((⋃ n, bot (-1) n) ∪ ((⋃ n, bot 0 n) ∪ ⋃ n, bot 1 n)))
      fun z hz => ?_).trans ?_⟩
  · obtain ⟨hz1, hz2⟩ := hz
    have hy := z.im_pos
    rcases le_or_gt (1 / 4) z.im with h | h
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show 1 ≤ 4 * z.im by linarith)
        (one_lt_two (α := ℝ))
      refine Or.inl (mem_iUnion.2 ⟨n, ?_, ?_, ?_⟩)
      · rwa [sub_zero]
      · linarith
      · linarith
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (show 0 < 4 * z.im by linarith)
        (show 4 * z.im ≤ 1 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have him : z.im ∈ Icc ((1 / 2 : ℝ) ^ (n + 1) / 4) ((1 / 2) ^ n / 4) :=
        ⟨by linarith, by linarith⟩
      have hsq : z.im ^ 2 ≤ ((1 / 2 : ℝ) ^ n / 4) ^ 2 := by gcongr; linarith
      have hmem : ∀ e, |z.re - e| ≤ 2 * z.im ^ 2 → z ∈ ⋃ n, bot e n := fun e he =>
        mem_iUnion.2 ⟨n, he.trans (by linarith), him⟩
      refine Or.inr ?_
      rcases le_or_gt |z.re| (1 / 2) with hh | hh
      · refine Or.inr (Or.inl (hmem 0 ?_))
        rw [sub_zero]
        nlinarith [sq_abs z.re, abs_nonneg z.re]
      · have hb : 1 - |z.re| ≤ 2 * z.im ^ 2 := by nlinarith [sq_abs z.re]
        rcases le_total 0 z.re with hs | hs
        · refine Or.inr (Or.inr (hmem 1 ?_))
          rw [abs_of_nonneg hs] at hb hz1
          rw [abs_of_nonpos (by linarith)]
          linarith
        · refine Or.inl (hmem (-1) ?_)
          rw [abs_of_nonpos hs] at hb hz1
          rw [abs_of_nonneg (by linarith)]
          linarith
  · exact (measure_union_le _ _).trans (add_le_add
      ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum htop))
      ((measure_union_le _ _).trans (add_le_add
        ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hbot _)))
        ((measure_union_le _ _).trans (add_le_add
          ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hbot _)))
          ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hbot _))))))))

/-- Normalising the triangle of `u`, `v` and `w`. -/
theorem exists_normalisation (u v w : Fin 2 → ℝ) (hD : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    ∃ g : SL(2, ℝ), g 1 0 * u 0 + g 1 1 * u 1 = 0 ∧ g 0 0 * v 0 + g 0 1 * v 1 = 0 ∧
      ((g 0 0 * w 0 + g 0 1 * w 1) * (g 1 0 * w 0 + g 1 1 * w 1) = 0 ∨
        (g 0 0 * w 0 + g 0 1 * w 1) ^ 2 = (g 1 0 * w 0 + g 1 1 * w 1) ^ 2) := by
  set D := u 0 * v 1 - u 1 * v 0 with hDdef
  set α := v 1 * w 0 - v 0 * w 1
  set β := u 0 * w 1 - u 1 * w 0
  have key : ∀ s : ℝ, s ≠ 0 → ∃ g : SL(2, ℝ), g 1 0 * u 0 + g 1 1 * u 1 = 0 ∧
      g 0 0 * v 0 + g 0 1 * v 1 = 0 ∧ g 0 0 * w 0 + g 0 1 * w 1 = s * α ∧
      g 1 0 * w 0 + g 1 1 * w 1 = β / (s * D) := fun s hs => by
    refine ⟨⟨!![s * v 1, -(s * v 0); -(u 1 / (s * D)), u 0 / (s * D)], ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      field_simp
      rw [hDdef]
      ring
    all_goals simp [α, β]
    all_goals ring
  by_cases h : α * β = 0
  · obtain ⟨g, h1, h2, h3, h4⟩ := key 1 one_ne_zero
    refine ⟨g, h1, h2, Or.inl ?_⟩
    rw [h3, h4, one_mul, ← mul_div_assoc, h, zero_div]
  · obtain ⟨hα, hβ⟩ := mul_ne_zero_iff.1 h
    set s := √|β / (α * D)|
    have hpos : 0 < |β / (α * D)| := by positivity
    have hs : 0 < s := Real.sqrt_pos.2 hpos
    obtain ⟨g, h1, h2, h3, h4⟩ := key s hs.ne'
    refine ⟨g, h1, h2, Or.inr ?_⟩
    rw [h3, h4]
    have hss : (s ^ 2) ^ 2 = (β / (α * D)) ^ 2 := by
      rw [Real.sq_sqrt hpos.le, sq_abs]
    field_simp at hss ⊢
    linear_combination hss

/-- The points spanned by three boundary points have bounded area. -/
theorem exists_volume_triangle_le :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ u v w : Fin 2 → ℝ, volume {z : ℍ | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      pointForm z = a • squareForm u + b • squareForm v + c • squareForm w} ≤ A := by
  obtain ⟨A, hA, hstd⟩ := exists_volume_standard_le
  have key : ∀ u v w : Fin 2 → ℝ, u 0 * v 1 - u 1 * v 0 ≠ 0 →
      volume {z : ℍ | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
        pointForm z = a • squareForm u + b • squareForm v + c • squareForm w} ≤ A := by
    intro u v w hD
    obtain ⟨g, hu, hv, hw⟩ := exists_normalisation u v w hD
    refine le_trans (le_trans (measure_mono
      (t := (fun z : ℍ => g • z) ⁻¹' {z : ℍ | |z.re| ≤ 1 ∧ |z.re| ≤ z.re ^ 2 + z.im ^ 2}) ?_)
      (le_of_eq ?_)) hstd
    · rintro z ⟨a, b, c, ha, hb, hc, h⟩
      have h' := congrArg (formAct g) h
      rw [← pointForm_smul, map_add, map_add, map_smul, map_smul, map_smul, formAct_squareForm,
        formAct_squareForm, formAct_squareForm, hu, hv] at h'
      set p := g 0 0 * w 0 + g 0 1 * w 1
      set q := g 1 0 * w 0 + g 1 1 * w 1
      set z' := g • z
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      have h2 := congrFun h' 2
      simp [pointForm, squareForm] at h0 h1 h2
      have hy := z'.im_pos
      have hle1 : |z'.re| ≤ 1 ∧ |z'.re| ≤ z'.re ^ 2 + z'.im ^ 2 := by
        have hre : z'.re = c * (p * q) * z'.im := by
          rw [← h1]; field_simp
        rcases hw with hw | hw
        · rw [hre, hw]
          simp only [mul_zero, zero_mul, abs_zero, zero_le_one, true_and]
          positivity
        · have hpq : |p * q| = q ^ 2 := by
            rw [abs_mul, ← Real.sqrt_sq_eq_abs, hw, Real.sqrt_sq_eq_abs, abs_mul_abs_self, sq]
          rw [hre, abs_mul, abs_mul, abs_of_nonneg hc, hpq, abs_of_pos hy]
          constructor
          · rw [← le_div_iff₀ hy, one_div, h2]
            nlinarith [sq_nonneg (g 1 0 * v 0 + g 1 1 * v 1)]
          · rw [← hre, ← le_div_iff₀ hy, h0, hw]
            nlinarith [sq_nonneg (g 0 0 * u 0 + g 0 1 * u 1)]
      exact hle1
    · rw [show (fun z : ℍ => g • z) = fun z => (g : GL (Fin 2) ℝ) • z from rfl,
        measure_preimage_smul]
  refine ⟨A, hA, fun u v w => ?_⟩
  by_cases h1 : u 0 * v 1 - u 1 * v 0 ≠ 0
  · exact key u v w h1
  by_cases h2 : u 0 * w 1 - u 1 * w 0 ≠ 0
  · refine (measure_mono ?_).trans (key u w v h2)
    rintro z ⟨a, b, c, ha, hb, hc, h⟩
    exact ⟨a, c, b, ha, hc, hb, h.trans (by abel)⟩
  by_cases h3 : v 0 * w 1 - v 1 * w 0 ≠ 0
  · refine (measure_mono ?_).trans (key v w u h3)
    rintro z ⟨a, b, c, ha, hb, hc, h⟩
    exact ⟨b, c, a, hb, hc, ha, h.trans (by abel)⟩
  refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun z ⟨a, b, c, _, _, _, h⟩ => ?_)
    measure_empty) zero_le
  push Not at h1 h2 h3
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [pointForm, squareForm] at e0 e1 e2
  have hy := z.im_pos
  have hdisc : (z.re ^ 2 + z.im ^ 2) / z.im * z.im⁻¹ - (z.re / z.im) ^ 2 = 1 := by
    field_simp
    ring
  rw [e0, e1, e2] at hdisc
  exfalso
  have : (0 : ℝ) = 1 := by
    linear_combination hdisc - a * b * (u 0 * v 1 - u 1 * v 0) * h1
      - a * c * (u 0 * w 1 - u 1 * w 0) * h2 - b * c * (v 0 * w 1 - v 1 * w 0) * h3
  exact zero_ne_one this

/-- **The points spanned by boundedly many boundary points have bounded area.** -/
theorem exists_volume_span_le (ι : Type*) [Fintype ι] :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ w : ι → Fin 2 → ℝ, volume {z : ℍ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧
      pointForm z = ∑ i, c i • squareForm (w i)} ≤ A := by
  classical
  obtain ⟨A, hA, htri⟩ := exists_volume_triangle_le
  refine ⟨∑ _p : Option ι × Option ι × Option ι, A, ENNReal.sum_ne_top.2 fun _ _ => hA,
    fun w => ?_⟩
  -- three vectors suffice
  have reduce : ∀ n, ∀ (s : Finset ι) (c : ι → ℝ), s.card = n → (∀ i, 0 ≤ c i) →
      ∃ (t : Finset ι) (d : ι → ℝ), t.card ≤ 3 ∧ (∀ i, 0 ≤ d i) ∧
        ∑ i ∈ s, c i • squareForm (w i) = ∑ i ∈ t, d i • squareForm (w i) := by
    intro n
    induction n with
    | zero => exact fun s c hs hc => ⟨s, c, by omega, hc, rfl⟩
    | succ n ih =>
      intro s c hs hc
      rcases le_or_gt (n + 1) 3 with h | h
      · exact ⟨s, c, by omega, hc, rfl⟩
      obtain ⟨b, hb, i₁, hi₁, hbi⟩ : ∃ b : ι → ℝ,
          ∑ i ∈ s, b i • squareForm (w i) = 0 ∧ ∃ i ∈ s, 0 < b i := by
        have hdep : ¬ LinearIndependent ℝ fun i : s => squareForm (w i) := fun hli => by
          have := hli.fintype_card_le_finrank
          rw [Fintype.card_coe, Module.finrank_fin_fun] at this
          omega
        obtain ⟨b, hb, ⟨i, hi⟩, hne⟩ := Fintype.not_linearIndependent_iff.1 hdep
        set b' : ι → ℝ := fun j => if hj : j ∈ s then b ⟨j, hj⟩ else 0
        have hb' : ∑ j ∈ s, b' j • squareForm (w j) = 0 := by
          rw [← Finset.sum_coe_sort]
          convert hb using 2 with j
          simp [b', j.2]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨fun j => -b' j, by simp [hb'], i, hi, by simp [b', hi, hlt]⟩
        · exact ⟨b', hb', i, hi, by simp [b', hi, hgt]⟩
      -- remove the vector that reaches zero first
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (s.filter fun i => 0 < b i)
        (fun i => c i / b i) ⟨i₁, Finset.mem_filter.2 ⟨hi₁, hbi⟩⟩
      rw [Finset.mem_filter] at hi₀
      set d : ι → ℝ := fun i => if i ∈ s then c i - c i₀ / b i₀ * b i else 0
      have hd : ∀ i, 0 ≤ d i := fun i => by
        simp only [d]
        split
        next his =>
          rcases le_or_gt (b i) 0 with hbi' | hbi'
          · nlinarith [hc i, div_nonneg (hc i₀) hi₀.2.le]
          · have := hmin i (Finset.mem_filter.2 ⟨his, hbi'⟩)
            rw [le_div_iff₀ hbi'] at this
            linarith
        next => rfl
      have hd0 : d i₀ = 0 := by simp [d, hi₀.1, hi₀.2.ne']
      obtain ⟨t, d', ht, hd', hsum⟩ := ih (s.erase i₀) d
        (by rw [Finset.card_erase_of_mem hi₀.1]; omega) hd
      refine ⟨t, d', ht, hd', ?_⟩
      rw [← hsum, Finset.sum_erase _ (by simp [hd0])]
      calc ∑ i ∈ s, c i • squareForm (w i) =
          ∑ i ∈ s, (c i • squareForm (w i) - (c i₀ / b i₀) • b i • squareForm (w i)) := by
            rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hb, smul_zero, sub_zero]
        _ = ∑ i ∈ s, d i • squareForm (w i) := Finset.sum_congr rfl fun i hi => by
            simp only [d, if_pos hi, sub_smul, smul_smul]
  let vec : Option ι → Fin 2 → ℝ := fun o => o.elim 0 w
  refine (measure_mono (t := ⋃ p : Option ι × Option ι × Option ι, {z : ℍ | ∃ a b c : ℝ, 0 ≤ a ∧
    0 ≤ b ∧ 0 ≤ c ∧ pointForm z = a • squareForm (vec p.1) + b • squareForm (vec p.2.1) +
      c • squareForm (vec p.2.2)}) fun z hmem => ?_).trans
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ => htri _ _ _))
  obtain ⟨c, hc, hz⟩ := hmem
  obtain ⟨t, d, ht, hd, hsum⟩ := reduce _ Finset.univ c rfl hc
  rw [hsum] at hz
  have hzero : squareForm (0 : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> simp [squareForm]
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain ⟨x, y, k, hxy, hxk, hyk, rfl⟩ := Finset.card_eq_three.1 h
    refine mem_iUnion.2 ⟨(some x, some y, some k), d x, d y, d k, hd _, hd _, hd _, ?_⟩
    rw [hz, Finset.sum_insert (by simp [hxy, hxk]), Finset.sum_pair hyk, ← add_assoc]
    rfl
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with h | h
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
    refine mem_iUnion.2 ⟨(some x, some y, none), d x, d y, 0, hd _, hd _, le_rfl, ?_⟩
    simp [hz, Finset.sum_pair hxy, vec]
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with h | h
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    refine mem_iUnion.2 ⟨(some x, none, none), d x, 0, 0, hd _, le_rfl, le_rfl, ?_⟩
    simp [hz, vec]
  · obtain rfl := Finset.card_eq_zero.1 (by omega : t.card = 0)
    refine mem_iUnion.2 ⟨(none, none, none), 0, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩
    simp [hz]

end Kleinian.AreaBound
