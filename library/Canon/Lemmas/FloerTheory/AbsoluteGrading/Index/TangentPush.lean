/-
A small push keeps a point apart from a set tangent at it.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Separation

/-!
# Points and sets tangent at them

If a compact set has a tangent line at a point and the field of a push is transverse to it there,
pushes of the point and of the set to opposite sides by small times are apart.

## Main results

* `FloerTheory.AbsoluteGrading.eventually_pushApart_tangent`: one point and one set.
* `FloerTheory.AbsoluteGrading.eventually_pushApart_points`: finitely many points and sets.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.TransverseField HeegaardFloer
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {Φ : ℝ → S → S}
  {V : S → ℂ}

/-- **A point and a set tangent at it** are pushed apart to opposite sides at small times, if the
field is transverse to the tangent. -/
theorem eventually_pushApart_tangent (hΦ : IsPush Φ V) {A : Set S} (hA : IsCompact A) (p : S)
    (h : p ∈ A → ∃ w, IsTangentTo A p w ∧ (conj w * V p).im ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), PushApart Φ {p} A s := by
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ a ∈ A, a ∈ A → x.1 * x.2 ≤ 0 → ¬ (x.1 = 0 ∧ x.2 = 0) →
      Φ x.1 p ≠ Φ x.2 a := by
    refine hA.eventually_forall_of_forall_eventually fun a ha => ?_
    have hc1 : Continuous fun z : (ℝ × ℝ) × S => Φ z.1.1 p :=
      hΦ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)
    have hc2 : Continuous fun z : (ℝ × ℝ) × S => Φ z.1.2 z.2 :=
      hΦ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    by_cases hap : a = p
    swap
    · filter_upwards [(isOpen_ne_fun hc1 hc2).mem_nhds (x := ((0 : ℝ × ℝ), a))
        (by simpa [hΦ.apply_zero] using Ne.symm hap)] with z h _ _ _ using h
    subst hap
    obtain ⟨w, hw, hside⟩ := h ha
    set φ := chartAt ℂ a
    obtain ⟨W, G, hW, h0, hm, hG, he, hv⟩ := hΦ.exists_quotient φ
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) a)
    set c := (conj w * V a).im
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => hside (by simp [c, e])
    set C := 2 * (‖V a‖ + 1) / ‖w‖ with hC
    have hC0 : 0 ≤ C := by positivity
    set η := min (min 1 (‖w‖ / 2)) (|c| / (2 * ‖w‖ * (C + 1))) with hη
    have hc0 : 0 < |c| := abs_pos.2 hside
    have hη0 : 0 < η := by positivity
    have m0 : a ∈ φ.source := mem_chart_source ℂ a
    have g0 : G (0, a) = V a := (hv a m0).trans (component_chartAt V a)
    have hnear : ∀ {f : (ℝ × ℝ) × S → ℝ × S}, Continuous f → f ((0 : ℝ × ℝ), a) = (0, a) →
        ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), a), f z ∈ W ∧ ‖G (f z) - V a‖ ≤ η := by
      intro f hf hf0
      have h := ((hG.continuousAt (hW.mem_nhds (h0 a m0))).tendsto.sub_const (V a)).norm
      rw [g0, sub_self, norm_zero] at h
      exact (hf0 ▸ hf.tendsto _ : Tendsto f _ (𝓝 ((0 : ℝ), a))).eventually
        ((hW.eventually_mem (h0 a m0)).and
          ((h.eventually (eventually_lt_nhds hη0)).mono fun x hx => hx.le))
    have hline : ∀ᶠ z : (ℝ × ℝ) × S in 𝓝 ((0 : ℝ × ℝ), a), z.2 ∈ A →
        ∃ r : ℝ, ‖φ z.2 - φ a - r • w‖ ≤ η * |r| :=
      ((continuous_snd (X := ℝ × ℝ) (Y := S)).tendsto ((0 : ℝ × ℝ), a)).eventually
        (eventually_nhdsWithin_iff.1 (hw η hη0))
    filter_upwards [hnear (f := fun z => (z.1.1, a))
        ((continuous_fst.comp continuous_fst).prodMk continuous_const) rfl,
      hnear (f := fun z => (z.1.2, z.2))
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd) rfl, hline]
      with z ⟨z1, b1⟩ ⟨z2, b2⟩ hz hzA hsign hne heq
    set u := z.1.1
    set v := z.1.2
    obtain ⟨r, hr⟩ := hz hzA
    have e1 : φ (Φ u a) - φ a = u • G (u, a) := he _ z1
    have e2 : φ (Φ v z.2) - φ z.2 = v • G (v, z.2) := he _ z2
    set m := |u| + |v|
    have hm : |u - v| = m := by
      rcases mul_nonpos_iff.1 hsign with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp only [m, abs_of_nonneg h₁, abs_of_nonpos h₂]; rw [abs_of_nonneg
          (sub_nonneg.2 (h₂.trans h₁))]; exact
          rfl
      · simp only [m, abs_of_nonpos h₁, abs_of_nonneg h₂]; rw [abs_of_nonpos
          (sub_nonpos.2 (h₁.trans h₂))]; ring
    have hm0 : 0 < m := by
      rcases not_and_or.1 hne with h | h <;>
        linarith [abs_pos.2 h, abs_nonneg u, abs_nonneg v]
    have hmain : ‖(u - v) • V a - r • w‖ ≤ η * |r| + η * m := by
      rw [show (u - v) • V a - r • w =
          (φ z.2 - φ a - r • w) - (u • (G (u, a) - V a) - v • (G (v, z.2) - V a)) by
        have e : φ z.2 - φ a = u • G (u, a) - v • G (v, z.2) := by
          rw [← e1, ← e2, heq]; abel
        rw [e]; module]
      refine (norm_sub_le _ _).trans (add_le_add hr ((norm_sub_le _ _).trans ?_))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left b1 (abs_nonneg u)).trans_eq (mul_comm _ _))
        ((mul_le_mul_of_nonneg_left b2 (abs_nonneg v)).trans_eq (mul_comm _ _))
    have hr' : |r| ≤ C * m := by
      have e3 := norm_le_norm_add_norm_sub' (r • w) ((u - v) • V a)
      rw [norm_sub_rev] at e3
      simp only [norm_smul, Real.norm_eq_abs, hm] at e3
      have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have hη2 : η ≤ ‖w‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      rw [hC, div_mul_eq_mul_div, le_div_iff₀ hw0]
      nlinarith [abs_nonneg r, norm_nonneg (V a)]
    have him : |c| * m ≤ ‖w‖ * (η * |r| + η * m) := by
      have e : (conj w * ((u - v) • V a - r • w)).im = (u - v) * c := by
        simp [c, Complex.mul_im]
        ring
      have e3 := (Complex.abs_im_le_norm (conj w * ((u - v) • V a - r • w))).trans_eq
        (norm_mul _ _)
      rw [e, abs_mul, hm, Complex.norm_conj] at e3
      nlinarith [mul_le_mul_of_nonneg_left hmain (norm_nonneg w)]
    have hη3 : η * (2 * ‖w‖ * (C + 1)) ≤ |c| :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hr' (mul_nonneg hw0.le hη0.le)]
  obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs t t' ht ht' htt h0 x hx y hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [mem_singleton_iff.1 hx]
  exact hεx (y := (t, t')) (by simpa [Prod.dist_eq] using max_lt (ht.trans_lt hs) (ht'.trans_lt hs))
    y hy hy htt h0

/-- **Finitely many points and sets tangent at them** are pushed apart at all small times. -/
theorem eventually_pushApart_points (hΦ : IsPush Φ V) {W : Set S} (hW : W.Finite) {ι : Type*}
    [Finite ι] {A : ι → Set S} (hA : ∀ i, IsCompact (A i))
    (h : ∀ p ∈ W, ∀ i, p ∈ A i → ∃ w, IsTangentTo (A i) p w ∧ (conj w * V p).im ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, PushApart Φ W (A i) s := by
  filter_upwards [(eventually_all_finite hW).2 fun p hp =>
    eventually_all.2 fun i => eventually_pushApart_tangent hΦ (hA i) p (h p hp i)]
    with s hs i t t' ht ht' htt h0 x hx y hy
  exact hs x hx i t t' ht ht' htt h0 x rfl y hy

end FloerTheory.AbsoluteGrading
