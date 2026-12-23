/-
Functions on a wide strip behind a high wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideBounds

/-!
# Barriers

Where a wall of a wide strip is high, the operator of the strip controls its component of a function
up to a part that falls exponentially with the height.

## Main result

* `FloerAnalysis.exists_integral_barrier_le`
-/

open MeasureTheory Set Filter Complex Topology
open scoped BoundedContinuousFunction ComplexConjugate
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

/-- A weight on the left of `x₀` which falls so fast behind `x₁` that the term with the derivative
of a function is absorbed. -/
private theorem exists_barrier {w : ℝ → ℝ} (hw : Continuous w) (hw1 : ∀ s, 1 ≤ w s)
    {α x₁ x₀ : ℝ} (hα : α ≤ x₁) (hx : x₁ ≤ x₀) (hH : Real.exp (-∫ s in x₁..x₀, w s) ≤ 1 / 2) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s ≤ x₀, φ s ∈ Icc 0 1) ∧ ∀ {u u' B : ℝ → ℝ},
      (∀ s, HasDerivAt u (u' s) s) → Continuous u' → Continuous B → u α ≤ 0 →
      (∀ s, |u s| ≤ B s / 2) →
        3 / 8 * ∫ s in α..x₁, B s ≤
          Real.exp (-∫ s in x₁..x₀, w s) / 2 * (∫ s in x₁..x₀, w s * B s) +
            ∫ s in α..x₀, φ s * (u' s + 3 / 4 * (w s * B s)) := by
  set e : ℝ := Real.exp (-∫ s in x₁..x₀, w s) with he
  have he0 : 0 < e := Real.exp_pos _
  let h (s : ℝ) : ℝ := ∫ r in x₁..s, w r
  have hh (s : ℝ) : HasDerivAt h (w s) s :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun s => (hh s).continuousAt
  have hmono {s r : ℝ} (hsr : s ≤ r) : h s ≤ h r := by
    have h1 : h r - h s = ∫ x in s..r, w x :=
      intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
        (hw.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hsr fun x _ =>
      zero_le_one.trans (hw1 x)
    linarith
  have h0 : h x₁ = 0 := intervalIntegral.integral_same
  refine ⟨fun s => Real.exp (-h (max s x₁)) - e, by fun_prop, fun s hs => ⟨?_, ?_⟩,
    fun {u u' B} hu hu' hB hα0 huB => ?_⟩
  · exact sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg (hmono (max_le hs hx))))
  · have h1 : Real.exp (-h (max s x₁)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (h0.symm.le.trans (hmono (le_max_right s x₁))))
    linarith
  have hB0 (s : ℝ) : 0 ≤ B s := by linarith [abs_nonneg (u s), huB s]
  have hc : Continuous fun s => (Real.exp (-h (max s x₁)) - e) * (u' s + 3 / 4 * (w s * B s)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable α x₁)
    (hc.intervalIntegrable x₁ x₀)]
  have hleft : (1 - e) * u x₁ + 3 / 8 * ∫ s in α..x₁, B s ≤
      ∫ s in α..x₁, (Real.exp (-h (max s x₁)) - e) * (u' s + 3 / 4 * (w s * B s)) := by
    have h1 : ∫ s in α..x₁, ((1 - e) * u' s + 3 / 8 * B s) =
        (1 - e) * (u x₁ - u α) + 3 / 8 * ∫ s in α..x₁, B s := by
      rw [intervalIntegral.integral_add ((hu'.const_mul (1 - e)).intervalIntegrable _ _)
        ((hB.const_mul (3 / 8)).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu s)
          (hu'.intervalIntegrable _ _)]
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hα
      ((show Continuous fun s => (1 - e) * u' s + 3 / 8 * B s by fun_prop).intervalIntegrable α x₁)
      (hc.intervalIntegrable α x₁) fun s hs => by
        rw [max_eq_right hs.2, h0, neg_zero, Real.exp_zero]
        have h3 := hB0 s
        have h4 := mul_le_mul_of_nonneg_right (hw1 s) h3
        nlinarith
    have h3 : (1 - e) * u α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hα0
    linarith
  have hright : -((1 - e) * u x₁) - e / 2 * (∫ s in x₁..x₀, w s * B s) ≤
      ∫ s in x₁..x₀, (Real.exp (-h (max s x₁)) - e) * (u' s + 3 / 4 * (w s * B s)) := by
    have h1 (s : ℝ) : HasDerivAt (fun s => (Real.exp (-h s) - e) * u s)
        (Real.exp (-h s) * -w s * u s + (Real.exp (-h s) - e) * u' s) s :=
      (((hh s).neg.exp).sub_const e).mul (hu s)
    have h2 : Continuous fun s =>
        Real.exp (-h s) * -w s * u s + (Real.exp (-h s) - e) * u' s := by
      have h3 : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
      fun_prop
    have h3 : ∫ s in x₁..x₀, ((Real.exp (-h s) * -w s * u s + (Real.exp (-h s) - e) * u' s) -
        e / 2 * (w s * B s)) = -((1 - e) * u x₁) - e / 2 * ∫ s in x₁..x₀, w s * B s := by
      rw [intervalIntegral.integral_sub (h2.intervalIntegrable _ _)
        ((show Continuous fun s => e / 2 * (w s * B s) by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
          (h2.intervalIntegrable _ _), h0, neg_zero, Real.exp_zero]
      change (e - e) * _ - _ - _ = _
      ring
    rw [← h3]
    refine intervalIntegral.integral_mono_on hx
      ((show Continuous fun s => Real.exp (-h s) * -w s * u s + (Real.exp (-h s) - e) * u' s -
        e / 2 * (w s * B s) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun s hs => ?_
    rw [max_eq_left hs.1]
    have h4 : e ≤ Real.exp (-h s) := Real.exp_le_exp.2 (neg_le_neg (hmono hs.2))
    have h5 : 0 ≤ w s := zero_le_one.trans (hw1 s)
    have h6 := mul_le_mul_of_nonneg_left (neg_abs_le (u s) |>.trans' (neg_le_neg (huB s)))
      (mul_nonneg (Real.exp_pos (-h s)).le h5)
    have h7 := mul_nonneg (sub_nonneg.2 h4) (mul_nonneg h5 (hB0 s))
    nlinarith
  linarith

/-- Integrals over strips in the plane. -/
private theorem setIntegral_strip {f : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {x y : ℝ} (hxy : x ≤ y) : (Integrable fun t => ∫ s in x..y, f ⟨s, t⟩) ∧
      ∫ z in {z : ℂ | z.re ∈ Icc x y}, f z = ∫ t, ∫ s in x..y, f ⟨s, t⟩ ∧
        ∫ z in {z : ℂ | z.re ∈ Icc x y}, f z = ∫ s in Icc x y, ∫ t, f ⟨s, t⟩ := by
  have h1 : measurableEquivRealProd.symm ⁻¹' {z : ℂ | z.re ∈ Icc x y} = Icc x y ×ˢ univ := by
    ext p
    simp [measurableEquivRealProd]
  have h2 := volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding f {z : ℂ | z.re ∈ Icc x y}
  have h3 := (volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    measurableEquivRealProd.symm.measurableEmbedding).2 (hf.integrable_of_hasCompactSupport hfc)
  have h4 := h3.restrict (s := Icc x y ×ˢ univ)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h4
  have h5 (t : ℝ) : ∫ s in x..y, f ⟨s, t⟩ = ∫ s in Icc x y, f ⟨s, t⟩ := by
    rw [intervalIntegral.integral_of_le hxy, integral_Icc_eq_integral_Ioc]
  simp_rw [h5]
  rw [← h2, h1, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact ⟨h4.integral_prod_right, integral_prod_symm _ h4, integral_prod _ h4⟩

/-- Functions on a strip with a high wall are small behind the wall. -/
private theorem integral_barrier_le {b : ℂ → ℂ} (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b)
    {m : ℝ × ℝ → ℝ} (hm : Continuous m) {w : ℝ → ℝ} (hw : Continuous w) (hw1 : ∀ s, 1 ≤ w s)
    {α x₁ x₀ : ℝ} (hα : α ≤ x₁) (hx : x₁ ≤ x₀) (hH : Real.exp (-∫ s in x₁..x₀, w s) ≤ 1 / 2)
    (hwm : ∀ s ∈ Icc α x₀, ∀ t, w s ≤ m (s, t)) (h0 : ∀ t, (b ⟨α, t⟩).im = 0) :
    ∫ z in {z : ℂ | z.re ∈ Icc α x₁}, ‖b z‖ ^ 2 ≤
      4 * Real.exp (-∫ s in x₁..x₀, w s) *
          (∫ z in {z : ℂ | z.re ∈ Icc x₁ x₀}, w z.re * ‖b z‖ ^ 2) +
        8 * ∫ z in {z : ℂ | z.re ∈ Icc α x₀}, ‖fderiv ℝ b z I - I * fderiv ℝ b z 1 +
          I * (m (z.re, z.im) * conj (b z))‖ ^ 2 := by
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := exists_barrier hw hw1 hα hx hH
  have hfc := hb.continuous_fderiv one_ne_zero
  have hbc' := hb.continuous
  let G (z : ℂ) : ℂ := fderiv ℝ b z I - I * fderiv ℝ b z 1 + I * (m (z.re, z.im) * conj (b z))
  let D (z : ℂ) : ℝ := (fderiv ℝ b z I).re * (b z).im + (b z).re * (fderiv ℝ b z I).im
  have hG : Continuous G := by fun_prop
  have hD : Continuous D := by fun_prop
  have hout {z : ℂ} (hz : z ∉ tsupport b) : b z = 0 ∧ fderiv ℝ b z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hsupp {f : ℂ → ℝ} (hf : ∀ z ∉ tsupport b, f z = 0) : HasCompactSupport f :=
    HasCompactSupport.intro hbc hf
  have h1 := setIntegral_strip (f := fun z => ‖b z‖ ^ 2) (by fun_prop)
    (hsupp fun z hz => by simp [hout hz]) hα
  have h2 := setIntegral_strip (f := fun z => w z.re * ‖b z‖ ^ 2) (by fun_prop)
    (hsupp fun z hz => by simp [hout hz]) hx
  have h3 := setIntegral_strip (f := fun z => ‖G z‖ ^ 2) (by fun_prop)
    (hsupp fun z hz => by simp [G, hout hz]) (hα.trans hx)
  have h4 := setIntegral_strip (f := fun z => φ z.re * D z) (by fun_prop)
    (hsupp fun z hz => by simp [D, hout hz]) (hα.trans hx)
  have hs (s t : ℝ) : HasDerivAt (fun s => b ⟨s, t⟩) (fderiv ℝ b ⟨s, t⟩ 1) s := by
    have h : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
      simpa [mk_eq_add_mul_I] using (ofRealCLM.hasDerivAt (x := s)).add_const (t * I)
    exact (hb.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h
  have ht (s t : ℝ) : HasDerivAt (fun t => b ⟨s, t⟩) (fderiv ℝ b ⟨s, t⟩ I) t := by
    have h : HasDerivAt (fun t : ℝ => (⟨s, t⟩ : ℂ)) I t := by
      simpa [mk_eq_add_mul_I] using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (s : ℂ)
    exact (hb.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
  have hre {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
      HasDerivAt (fun x => (f x).re) f'.re x := reCLM.hasFDerivAt.comp_hasDerivAt x h
  have him {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
      HasDerivAt (fun x => (f x).im) f'.im x := imCLM.hasFDerivAt.comp_hasDerivAt x h
  have h5 : ∫ t, ∫ s in α..x₀, φ s * D ⟨s, t⟩ = 0 := by
    rw [← h4.2.1, h4.2.2]
    refine integral_eq_zero_of_ae (.of_forall fun s => ?_)
    have hl : IsClosedEmbedding fun t : ℝ => (⟨s, t⟩ : ℂ) :=
      (Isometry.of_dist_eq fun t t' => by simp [Complex.dist_eq_re_im, Real.dist_eq,
        Real.sqrt_sq_eq_abs]).isClosedEmbedding
    change ∫ t, φ s * D ⟨s, t⟩ = 0
    rw [integral_const_mul, integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun t => (b ⟨s, t⟩).re * (b ⟨s, t⟩).im) (fun t => (hre (ht s t)).mul (him (ht s t)))
      ?_ ?_, mul_zero]
    · exact (hD.comp hl.continuous).integrable_of_hasCompactSupport
        ((hsupp (f := D) fun z hz => by simp [D, hout hz]).comp_isClosedEmbedding hl)
    · exact ((show Continuous fun z => (b z).re * (b z).im by fun_prop).comp
        hl.continuous).integrable_of_hasCompactSupport
        ((hsupp (f := fun z => (b z).re * (b z).im) fun z hz => by
          simp [hout hz]).comp_isClosedEmbedding hl)
  have h6 (t : ℝ) : 3 / 8 * ∫ s in α..x₁, ‖b ⟨s, t⟩‖ ^ 2 ≤
      Real.exp (-∫ s in x₁..x₀, w s) / 2 * (∫ s in x₁..x₀, w s * ‖b ⟨s, t⟩‖ ^ 2) +
        ((∫ s in α..x₀, ‖G ⟨s, t⟩‖ ^ 2) - ∫ s in α..x₀, φ s * D ⟨s, t⟩) := by
    have hl : Continuous fun s : ℝ => (⟨s, t⟩ : ℂ) := by
      simp_rw [mk_eq_add_mul_I]
      fun_prop
    have hbl := hbc'.comp hl
    have hfl := hfc.comp hl
    have hGl := hG.comp hl
    have hDl := hD.comp hl
    simp only [Function.comp_def] at hbl hfl hGl hDl
    refine (hφ2 (u := fun s => ((b ⟨s, t⟩).im ^ 2 - (b ⟨s, t⟩).re ^ 2) / 2)
      (u' := fun s => (b ⟨s, t⟩).im * (fderiv ℝ b ⟨s, t⟩ 1).im -
        (b ⟨s, t⟩).re * (fderiv ℝ b ⟨s, t⟩ 1).re)
      (B := fun s => ‖b ⟨s, t⟩‖ ^ 2) (fun s => ?_) (by fun_prop) (by fun_prop) ?_
      fun s => ?_).trans (add_le_add_right ?_ _)
    · refine ((((him (hs s t)).pow 2).sub ((hre (hs s t)).pow 2)).div_const 2).congr_deriv ?_
      ring
    · simp only [h0]
      nlinarith [sq_nonneg (b ⟨α, t⟩).re]
    · rw [← normSq_eq_norm_sq, normSq_apply, abs_le]
      constructor <;> nlinarith [sq_nonneg (b ⟨s, t⟩).re, sq_nonneg (b ⟨s, t⟩).im]
    · rw [← intervalIntegral.integral_sub
        ((show Continuous fun s => ‖G ⟨s, t⟩‖ ^ 2 by fun_prop).intervalIntegrable _ _)
        ((show Continuous fun s => φ s * D ⟨s, t⟩ by fun_prop).intervalIntegrable _ _)]
      refine intervalIntegral.integral_mono_on (hα.trans hx)
        ((show Continuous fun s => φ s * ((b ⟨s, t⟩).im * (fderiv ℝ b ⟨s, t⟩ 1).im -
          (b ⟨s, t⟩).re * (fderiv ℝ b ⟨s, t⟩ 1).re + 3 / 4 * (w s * ‖b ⟨s, t⟩‖ ^ 2)) by
            fun_prop).intervalIntegrable _ _)
        ((show Continuous fun s => ‖G ⟨s, t⟩‖ ^ 2 - φ s * D ⟨s, t⟩ by
          fun_prop).intervalIntegrable _ _) fun s hs => ?_
      have h6 : (G ⟨s, t⟩).re = (fderiv ℝ b ⟨s, t⟩ I).re + (fderiv ℝ b ⟨s, t⟩ 1).im +
          m (s, t) * (b ⟨s, t⟩).im := by simp [G]
      have h7 : (G ⟨s, t⟩).im = (fderiv ℝ b ⟨s, t⟩ I).im - (fderiv ℝ b ⟨s, t⟩ 1).re +
          m (s, t) * (b ⟨s, t⟩).re := by simp [G]
      obtain ⟨h8, h9⟩ := hφ1 s hs.2
      have h10 := mul_le_mul_of_nonneg_right (hwm s hs t) (sq_nonneg ‖b ⟨s, t⟩‖)
      have h11 := mul_le_mul_of_nonneg_right (hw1 s) (sq_nonneg ‖b ⟨s, t⟩‖)
      have h12 : (b ⟨s, t⟩).im * (fderiv ℝ b ⟨s, t⟩ 1).im -
          (b ⟨s, t⟩).re * (fderiv ℝ b ⟨s, t⟩ 1).re + 3 / 4 * (w s * ‖b ⟨s, t⟩‖ ^ 2) +
            D ⟨s, t⟩ ≤ ‖G ⟨s, t⟩‖ ^ 2 := by
        have h13 := sq_nonneg ((b ⟨s, t⟩).im / 2 - (G ⟨s, t⟩).re)
        have h14 := sq_nonneg ((b ⟨s, t⟩).re / 2 - (G ⟨s, t⟩).im)
        have h15 : D ⟨s, t⟩ = (b ⟨s, t⟩).im * (G ⟨s, t⟩).re + (b ⟨s, t⟩).re * (G ⟨s, t⟩).im -
            m (s, t) * ‖b ⟨s, t⟩‖ ^ 2 - ((b ⟨s, t⟩).im * (fderiv ℝ b ⟨s, t⟩ 1).im -
              (b ⟨s, t⟩).re * (fderiv ℝ b ⟨s, t⟩ 1).re) := by
          rw [h6, h7, ← normSq_eq_norm_sq, normSq_apply]
          ring
        rw [← normSq_eq_norm_sq, normSq_apply] at h10 h11
        rw [h15, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        linarith
      have h13 := mul_le_mul_of_nonneg_left h12 h8
      have h14 := mul_le_of_le_one_left (sq_nonneg ‖G ⟨s, t⟩‖) h9
      linarith
  have h7 := integral_mono (h1.1.const_mul (3 / 8)) ((h2.1.const_mul
    (Real.exp (-∫ s in x₁..x₀, w s) / 2)).add (h3.1.sub h4.1)) h6
  rw [integral_const_mul, integral_add' (h2.1.const_mul _) (h3.1.sub h4.1),
    integral_sub' h3.1 h4.1, integral_const_mul, h5, sub_zero, ← h1.2.1, ← h2.2.1, ← h3.2.1] at h7
  have h8 : 0 ≤ ∫ z in {z : ℂ | z.re ∈ Icc x₁ x₀}, w z.re * ‖b z‖ ^ 2 :=
    integral_nonneg fun z => mul_nonneg (zero_le_one.trans (hw1 _)) (sq_nonneg _)
  have h9 : 0 ≤ ∫ z in {z : ℂ | z.re ∈ Icc α x₀}, ‖G z‖ ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  have h10 := mul_nonneg (Real.exp_pos (-∫ s in x₁..x₀, w s)).le h8
  linarith

/-- A component of the operator in the layers of the strip. -/
private theorem wideOperator_apply {d : ℕ}
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)} {z : ℂ}
    (ha : DifferentiableAt ℝ a z) (hz : z.re ∉ Icc 0 1) {j : Fin d} (hc : c j (z.re, z.im) = 0) :
    wideOperator S m c a z j = fderiv ℝ (fun z => a z j) z I -
      I * fderiv ℝ (fun z => a z j) z 1 + I * (m j (z.re, z.im) * conj (a z j)) := by
  have h1 : HasFDerivAt (fun z => a z j)
      (((EuclideanSpace.proj j : _ →L[ℂ] ℂ).restrictScalars ℝ) ∘L fderiv ℝ a z) z :=
    ((EuclideanSpace.proj j : _ →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp z ha.hasFDerivAt
  rw [h1.fderiv, wideOperator, wideField, indicator_of_notMem (show z ∉ {z : ℂ | z.re ∈ Icc 0 1}
    from hz), zero_add, wallField_apply]
  simp [wallMap_apply, hc]

/-- **Barriers**: behind a high wall a component of a function is small. -/
theorem exists_integral_barrier_le (d : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    ∃ L₀ > 0, ∀ ε > 0, ∃ h₀, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {a : ℂ → EuclideanSpace ℂ (Fin d)} {w : ℝ → ℝ} {x₀ x₁ : ℝ} {j : Fin d}, 0 < r → L ≤ L₀ →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A → IsStripTest α β a →
      Continuous w → (∀ s, 1 ≤ w s) →
        let E := ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2)
        (α ≤ x₁ → x₁ ≤ x₀ → x₀ < 0 → h₀ ≤ ∫ s in x₁..x₀, w s →
          (∀ s ∈ Icc α x₀, ∀ t, w s ≤ m j (s, t) ∧ c j (s, t) = 0) →
          ∫ z in {z : ℂ | z.re ∈ Icc α x₁}, ‖a z j‖ ^ 2 ≤
            ε * E + 8 * ∫ z in {z : ℂ | z.re ∈ Icc α x₀}, ‖wideOperator S m c a z j‖ ^ 2) ∧
        (x₁ ≤ β → x₀ ≤ x₁ → 1 < x₀ → h₀ ≤ ∫ s in x₀..x₁, w s →
          (∀ s ∈ Icc x₀ β, ∀ t, w s ≤ -m j (s, t) ∧ c j (s, t) = 0) →
          ∫ z in {z : ℂ | z.re ∈ Icc x₁ β}, ‖a z j‖ ^ 2 ≤
            ε * E + 8 * ∫ z in {z : ℂ | z.re ∈ Icc x₀ β}, ‖wideOperator S m c a z j‖ ^ 2) := by
  obtain ⟨C, L₀, hL₀, hC⟩ := exists_integral_wall_le d (A := A) hK hκ
  refine ⟨L₀, hL₀, fun ε hε => ?_⟩
  obtain ⟨h₀, h1, h2⟩ : ∃ h₀ : ℝ, Real.exp (-h₀) ≤ 1 / 2 ∧ 4 * Real.exp (-h₀) * |C| ≤ ε := by
    have h1 : Tendsto (fun h₀ : ℝ => Real.exp (-h₀)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 : Tendsto (fun h₀ : ℝ => 4 * Real.exp (-h₀) * |C|) atTop (𝓝 0) := by
      simpa using (h1.const_mul 4).mul_const |C|
    exact ((h1.eventually_le_const one_half_pos).and (h2.eventually_le_const hε)).exists
  refine ⟨h₀, fun {r L α β B m m' c c' S a w x₀ x₁ j} hr hL hα hβ hw hS ha hwc hw1 => ?_⟩
  intro E
  have hE := hC hr hL hα hβ hw hS ha
  have hE0 : 0 ≤ E := integral_nonneg fun z => by positivity
  have ha' : ContDiff ℝ 1 fun z => a z j :=
    ((EuclideanSpace.proj j : _ →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      (ha.contDiff.of_le (mod_cast le_top))
  have hac : HasCompactSupport fun z => a z j :=
    ha.hasCompactSupport.comp_left (g := fun v : EuclideanSpace ℂ (Fin d) => v j) rfl
  have hsub {y y' : ℝ} (hy : α ≤ y) (hy' : y' ≤ β)
      (h : ∀ s ∈ Icc y y', ∀ t, w s ≤ |m j (s, t)|) :
      ∫ z in {z : ℂ | z.re ∈ Icc y y'}, w z.re * ‖a z j‖ ^ 2 ≤ |C| * E := by
    have h3 : Integrable fun z : ℂ => ∑ i, |m i (z.re, z.im)| * ‖a z i‖ ^ 2 := by
      have h4 := ha.contDiff.continuous
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (.intro ha.hasCompactSupport fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    refine (integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (zero_le_one.trans (hw1 _))
      (sq_nonneg _)) h3.integrableOn ((ae_restrict_mem (measurableSet_Icc.preimage
        measurable_re)).mono fun z hz => ?_)).trans ((setIntegral_mono_set h3.integrableOn
          (.of_forall fun z => Finset.sum_nonneg fun i _ => by positivity) (LE.le.eventuallyLE
            fun z hz => Icc_subset_Icc hy hy' hz)).trans (hE.trans (mul_le_mul_of_nonneg_right
              (le_abs_self C) hE0)))
    exact (mul_le_mul_of_nonneg_right (h z.re hz z.im) (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => |m i (z.re, z.im)| * ‖a z i‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ j))
  have hlayer {z : ℂ} (hz : z.re ∉ Icc 0 1) (hc : c j (z.re, z.im) = 0) :=
    wideOperator_apply (S := S) (m := m) ((ha.contDiff.differentiable (by simp)) z) hz hc
  have hexp {H : ℝ} (hH : h₀ ≤ H) : Real.exp (-H) ≤ Real.exp (-h₀) :=
    Real.exp_le_exp.2 (neg_le_neg hH)
  have hfin {H X : ℝ} (hH : h₀ ≤ H) (hX : X ≤ |C| * E) : 4 * Real.exp (-H) * X ≤ ε * E := by
    refine (mul_le_mul_of_nonneg_left hX (by positivity)).trans ?_
    have h3 := mul_le_mul_of_nonneg_right (hexp hH) (mul_nonneg (abs_nonneg C) hE0)
    have h4 := mul_le_mul_of_nonneg_right h2 hE0
    linarith
  refine ⟨fun hx₁ hx hx₀ hH hm => ?_, fun hx₁ hx hx₀ hH hm => ?_⟩
  · refine (integral_barrier_le ha' hac (m j).continuous hwc hw1 hx₁ hx ((hexp hH).trans h1)
      (fun s hs t => (hm s hs t).1) fun t => ?_).trans (add_le_add (hfin hH (hsub hx₁ ?_
        fun s hs t => ?_)) (le_of_eq ?_))
    · exact conj_eq_iff_im.1 (congrArg (fun v : EuclideanSpace ℂ (Fin d) => v j) (ha.left t))
    · linarith [hβ.1]
    · exact (hm s ⟨hx₁.trans hs.1, hs.2⟩ t).1.trans (le_abs_self _)
    · refine congrArg (8 * ·) (setIntegral_congr_fun (measurableSet_Icc.preimage measurable_re)
        fun z hz => ?_)
      rw [hlayer (fun h => (hz.2.trans_lt hx₀).not_ge h.1) (hm _ hz _).2]
  · let σ : ℂ ≃ₗᵢ[ℝ] ℂ := conjLIE.trans (.neg ℝ)
    have hσ (f : ℂ → ℝ) (y y' : ℝ) : ∫ z in {z : ℂ | z.re ∈ Icc (-y') (-y)}, f (σ z) =
        ∫ z in {z : ℂ | z.re ∈ Icc y y'}, f z := by
      have h3 : {z : ℂ | z.re ∈ Icc (-y') (-y)} = σ ⁻¹' {z : ℂ | z.re ∈ Icc y y'} := by
        ext z
        simp [σ, neg_le, le_neg, and_comm]
      rw [h3]
      exact σ.measurePreserving.setIntegral_preimage_emb
        σ.toHomeomorph.isClosedEmbedding.measurableEmbedding f _
    have hb : ContDiff ℝ 1 fun z => conj (a (σ z) j) :=
      conjCLE.contDiff.comp (ha'.comp σ.contDiff)
    have hbc : HasCompactSupport fun z => conj (a (σ z) j) :=
      (hac.comp_homeomorph σ.toHomeomorph).comp_left (map_zero _)
    have hbd (z v : ℂ) : fderiv ℝ (fun z => conj (a (σ z) j)) z v =
        conj (fderiv ℝ (fun z => a z j) (σ z) (σ v)) := by
      have h3 : HasFDerivAt (fun z => conj (a (σ z) j)) _ z :=
        (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z
          ((ha'.differentiable one_ne_zero (σ z)).hasFDerivAt.comp z
            (σ.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).hasFDerivAt)
      rw [h3.fderiv]
      rfl
    have hI : ∫ s in (-x₁)..(-x₀), w (-s) = ∫ s in x₀..x₁, w s := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
    have h3 := integral_barrier_le hb hbc (m := fun p => -m j (-p.1, p.2)) (by fun_prop)
      (w := fun s => w (-s)) (by fun_prop) (fun s => hw1 _) (neg_le_neg hx₁) (neg_le_neg hx)
      (by rw [hI]; exact (hexp hH).trans h1)
      (fun s hs t => (hm (-s) ⟨le_neg_of_le_neg hs.2, neg_le_of_neg_le hs.1⟩ t).1) fun t => by
        have h4 : σ ⟨-β, t⟩ = ⟨β, t⟩ := by simp [σ, Complex.ext_iff]
        rw [h4, conj_im, neg_eq_zero]
        exact conj_eq_iff_im.1 (congrArg (fun v : EuclideanSpace ℂ (Fin d) => v j) (ha.right t))
    have h4 := hσ (fun z => ‖a z j‖ ^ 2) x₁ β
    have h5 := hσ (fun z => w z.re * ‖a z j‖ ^ 2) x₀ x₁
    have h6 := hσ (fun z => ‖wideOperator S m c a z j‖ ^ 2) x₀ β
    simp only [RCLike.norm_conj] at h3
    rw [h4, hI] at h3
    have hre (z : ℂ) : (σ z).re = -z.re := by simp [σ]
    have him (z : ℂ) : (σ z).im = z.im := by simp [σ]
    refine h3.trans (add_le_add (hfin hH (le_trans (le_of_eq ?_) (h5.trans_le (hsub ?_ hx₁
      fun s hs t => ?_)))) (le_of_eq (congrArg (8 * ·) ((setIntegral_congr_fun
        (measurableSet_Icc.preimage measurable_re) fun z hz => ?_).trans h6))))
    · simp only [hre]
    · linarith [hα.2]
    · exact (hm s ⟨hs.1, hs.2.trans hx₁⟩ t).1.trans (neg_le_abs _)
    · have h7 : (σ z).re ∈ Icc x₀ β := by
        rw [hre]
        exact ⟨le_neg_of_le_neg hz.2, neg_le_of_neg_le hz.1⟩
      have h8 : σ 1 = -1 := by simp [σ]
      have h9 : σ I = I := by simp [σ]
      have h10 := congrArg (‖conj ·‖) (hlayer (fun h => (hx₀.trans_le h7.1).not_ge h.2)
        (hm _ h7 (σ z).im).2)
      simp only [RCLike.norm_conj] at h10
      beta_reduce
      rw [h10, hbd, hbd, h8, h9, ← RCLike.norm_conj]
      congr 2
      simp [hre, him]
      ring

end FloerAnalysis
