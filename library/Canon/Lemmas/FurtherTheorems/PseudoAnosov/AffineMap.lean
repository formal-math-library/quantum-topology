/-
Properties of maps between flat covers which are linear in natural coordinates.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Affine
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.HeightLeaf
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# Maps which are linear in natural coordinates: properties

* `FurtherTheorems.PseudoAnosov.IsAffineAt.exists_natural`: the composite with a natural map.
* `FurtherTheorems.PseudoAnosov.IsAffineAt.continuousAt`: continuity.
* `FurtherTheorems.PseudoAnosov.IsAffineAt.isHSeg`, `IsAffineAt.isVSeg`: the images of segments.
* `FurtherTheorems.PseudoAnosov.IsAffineAt.rotate`: the foliations exchanged.
* `FurtherTheorems.PseudoAnosov.IsAffineAt.comp`: composition.
* `FurtherTheorems.PseudoAnosov.vdist_le_of_isAffineAt`: the vertical distance of images.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' D'' : FlatCover G X} {a b a' b' : ℝ} {T T' : X → X} {x : X}

/-- Changing the map at singular points does not matter. -/
theorem IsAffineAt.congr (h : IsAffineAt D D' a b T x)
    (hT : ∀ y, (∀ q, D'.point q ≠ some y) → T y = T' y) : IsAffineAt D D' a b T' x := by
  obtain ⟨r, hr, f, F, σ, hf, hf0, hF, hfF⟩ := h
  refine ⟨r, hr, f, F, σ, hf, hf0, hF, fun s hs t ht => ?_⟩
  rw [← hfF s hs t ht, hT]
  exact point_ne_of_isNatural hf ⟨by simpa using hs, by simpa using ht⟩

/-- **The composite with a natural map** is a natural map after a linear one. -/
theorem IsAffineAt.exists_natural (ha : 0 < a) (hb : 0 < b) (h : IsAffineAt D D' a b T x)
    {f : ℂ → X} {U : Set ℂ} (hf : IsNatural D'.charts f U) {z : ℂ} (hz : z ∈ U) (hfz : f z = x) :
    ∃ (F : ℂ → X) (σ : ℤˣ) (V : Set ℂ), V ∈ 𝓝 0 ∧ IsNatural D.charts F V ∧ ∀ᶠ w in 𝓝[U] z,
      T (f w) = F ((a * (w - z).re : ℝ) + ((σ : ℤ) * (b * (w - z).im) : ℝ) * I) := by
  obtain ⟨r, hr, f₀, F, σ, hf₀, hf0, hF, hfF⟩ := h
  have hQo : ∀ a b : ℝ, IsOpen (Ioo (-a) a ×ℂ Ioo (-b) b) := fun _ _ =>
    IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  have hQ : ∀ {a b : ℝ}, 0 < a → 0 < b → Ioo (-a) a ×ℂ Ioo (-b) b ∈ 𝓝 (0 : ℂ) := fun ha hb =>
    (hQo _ _).mem_nhds ⟨by simpa using ha, by simpa using hb⟩
  obtain ⟨τ, hτ⟩ := exists_affine_eq hf hf₀ (hQ hr hr) hz (hfz.trans hf0.symm)
  have hc : Continuous fun w : ℂ => ((τ : ℤ) : ℂ) * w + 0 := by fun_prop
  refine ⟨fun w => F (((τ : ℤ) : ℂ) * w + 0), σ, (fun w => ((τ : ℤ) : ℂ) * w + 0) ⁻¹'
    (Ioo (-(a * r)) (a * r) ×ℂ Ioo (-(b * r)) (b * r)), hc.continuousAt.preimage_mem_nhds ?_,
    hF.comp_affine τ 0 fun _ h => h, ?_⟩
  · rw [mul_zero, add_zero]
    exact hQ (mul_pos ha hr) (mul_pos hb hr)
  have hc' : Continuous fun w : ℂ => ((τ : ℤ) : ℂ) * (w - z) + 0 := by fun_prop
  filter_upwards [hτ, nhdsWithin_le_nhds (hc'.continuousAt.preimage_mem_nhds
    (by simpa only [sub_self, mul_zero, add_zero] using hQ hr hr))] with w hw hwQ
  have h1 := hfF _ hwQ.1 _ hwQ.2
  rw [re_add_im] at h1
  rw [hw, h1]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- A map which is linear in natural coordinates near a point is continuous at it. -/
theorem IsAffineAt.continuousAt (ha : 0 < a) (hb : 0 < b) (h : IsAffineAt D D' a b T x) :
    ContinuousAt T x := by
  obtain ⟨r, hr, f, -, -, hf, rfl, -⟩ := id h
  have hQo : IsOpen (Ioo (-r) r ×ℂ Ioo (-r) r) := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  have hQ : (0 : ℂ) ∈ Ioo (-r) r ×ℂ Ioo (-r) r := ⟨by simpa using hr, by simpa using hr⟩
  obtain ⟨F, σ, V, hV, hF, hev⟩ := h.exists_natural ha hb hf hQ rfl
  rw [hQo.nhdsWithin_eq hQ] at hev
  rw [ContinuousAt, ← map_nhds_eq D' hf hQo hQ, tendsto_map'_iff, hev.self_of_nhds]
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have hFc := (hF.continuousOn.continuousAt hV).tendsto
  have hL : Continuous fun w : ℂ =>
      ((a * (w - 0).re : ℝ) : ℂ) + ((σ : ℤ) * (b * (w - 0).im) : ℝ) * I := by fun_prop
  have hL0 := hL.tendsto 0
  simp only [sub_self, zero_re, zero_im, mul_zero, ofReal_zero, zero_mul, add_zero] at hL0 ⊢
  exact hFc.comp hL0

/-- **The image of a horizontal segment** is a horizontal segment. -/
theorem IsAffineAt.isHSeg (ha : 0 < a) (hb : 0 < b) {g : ℝ → X} {s s' : Set ℝ} (hg : D'.IsHSeg g s)
    (h : ∀ t ∈ s, IsAffineAt D D' a b T (g t)) (hs : MapsTo (· / a) s' s) :
    D.IsHSeg (fun t => T (g (t / a))) s' := by
  refine isHSeg_iff.2 fun t ht => ?_
  obtain ⟨F, σ, V, hV, hF, hev⟩ := (h _ (hs ht)).exists_natural ha hb hg
    (mem_image_of_mem ofReal (hs ht)) (by simp)
  rw [nhdsWithin_real, eventually_map] at hev
  obtain ⟨e, he, τ, c, hFe, hFev⟩ := hF 0 (mem_of_mem_nhds hV)
  rw [nhdsWithin_eq_nhds.2 hV] at hFev
  have hd : Tendsto (· / a) (𝓝[s'] t) (𝓝[s] (t / a)) :=
    (continuous_id.div_const a).continuousWithinAt.tendsto_nhdsWithin hs
  have hL : Tendsto (fun u : ℝ => ((u - t : ℝ) : ℂ)) (𝓝[s'] t) (𝓝 0) := by
    have h : Continuous fun u : ℝ => ((u - t : ℝ) : ℂ) := by fun_prop
    simpa using (h.tendsto t).mono_left nhdsWithin_le_nhds
  have key : ∀ᶠ u in 𝓝[s'] t, T (g (u / a)) = F ((u - t : ℝ) : ℂ) := (hd.eventually hev).mono
    fun u hu => by
      simpa [← sub_div, mul_div_cancel₀ _ ha.ne'] using hu
  refine ⟨e, he, τ, -(((τ : ℤ) : ℂ) * t) + c, ?_, ?_⟩
  · simpa [key.self_of_nhdsWithin ht] using hFe
  · filter_upwards [key, hL.eventually hFev] with u h1 h2
    rw [h1]
    exact ⟨h2.1, h2.2.trans (by push_cast; ring)⟩

/-- **The image of a vertical segment** is a vertical segment. -/
theorem IsAffineAt.isVSeg (ha : 0 < a) (hb : 0 < b) {g : ℝ → X} {s s' : Set ℝ} (hg : D'.IsVSeg g s)
    (h : ∀ t ∈ s, IsAffineAt D D' a b T (g t)) (hs : MapsTo (· / b) s' s) :
    D.IsVSeg (fun t => T (g (t / b))) s' := by
  refine isVSeg_iff.2 fun t ht => ?_
  obtain ⟨F, σ, V, hV, hF, hev⟩ := (h _ (hs ht)).exists_natural ha hb hg
    (mem_image_of_mem (fun u : ℝ => (u : ℂ) * I) (hs ht)) (by simp)
  rw [nhdsWithin_imaginary, eventually_map] at hev
  obtain ⟨e, he, τ, c, hFe, hFev⟩ := hF 0 (mem_of_mem_nhds hV)
  rw [nhdsWithin_eq_nhds.2 hV] at hFev
  have hd : Tendsto (· / b) (𝓝[s'] t) (𝓝[s] (t / b)) :=
    (continuous_id.div_const b).continuousWithinAt.tendsto_nhdsWithin hs
  have hL : Tendsto (fun u : ℝ => (((σ : ℤ) * (u - t) : ℝ) : ℂ) * I) (𝓝[s'] t) (𝓝 0) := by
    have h : Continuous fun u : ℝ => (((σ : ℤ) * (u - t) : ℝ) : ℂ) * I := by fun_prop
    simpa using (h.tendsto t).mono_left nhdsWithin_le_nhds
  have key : ∀ᶠ u in 𝓝[s'] t, T (g (u / b)) = F ((((σ : ℤ) * (u - t) : ℝ) : ℂ) * I) :=
    (hd.eventually hev).mono fun u hu => by
      simpa [← sub_div, mul_div_cancel₀ _ hb.ne'] using hu
  refine ⟨e, he, τ * σ, -(((τ * σ : ℤˣ) : ℤ) : ℂ) * (t * I) + c, ?_, ?_⟩
  · simpa [key.self_of_nhdsWithin ht] using hFe
  · filter_upwards [key, hL.eventually hFev] with u h1 h2
    rw [h1]
    exact ⟨h2.1, h2.2.trans (by push_cast; ring)⟩

/-- **The foliations exchanged.** -/
theorem IsAffineAt.rotate (h : IsAffineAt D D' a b T x) :
    IsAffineAt D.rotate D'.rotate b a T x := by
  obtain ⟨r, hr, f, F, σ, hf, hf0, hF, hfF⟩ := h
  refine ⟨r, hr, fun z => f (-I * z), fun z => F (-I * (((σ : ℤ) : ℂ) * z)), σ, ?_, by simpa, ?_,
    fun s hs t ht => ?_⟩
  · refine isNatural_turnChart.2 (.congr (hf.mono (image_subset_iff.2 fun z hz => ?_))
      fun z _ => ?_)
    · exact ⟨by simpa using hz.2, by simpa [neg_lt, and_comm] using hz.1⟩
    · simp [← mul_assoc]
  · refine isNatural_turnChart.2 (.congr (hF.comp_affine σ 0 (image_subset_iff.2 fun z hz => ?_))
      fun z _ => ?_)
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · exact ⟨by simpa using hz.2, by simpa [neg_lt, and_comm] using hz.1⟩
      · exact ⟨by simpa [neg_lt, and_comm] using hz.2, by simpa using hz.1⟩
    · congr 1
      linear_combination ((σ : ℤ) : ℂ) * z * I_sq
  · have h1 := hfF t ht (-s) (by simpa [neg_lt, and_comm] using hs)
    have h2 : -I * (s + t * I) = t + (-s : ℝ) * I := by
      push_cast
      linear_combination -(t : ℂ) * I_sq
    have h3 : -I * (((σ : ℤ) : ℂ) * ((b * s : ℝ) + ((σ : ℤ) * (a * t) : ℝ) * I)) =
        (a * t : ℝ) + ((σ : ℤ) * (b * -s) : ℝ) * I := by
      push_cast
      linear_combination (a : ℂ) * t * Surface.sign_mul_self σ -
        ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) * a * t * I_sq
    simp only [h2, h3, h1]

/-- **Composition.** -/
theorem IsAffineAt.comp (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : IsAffineAt D' D'' a b T x) (h' : IsAffineAt D D' a' b' T' (T x)) :
    IsAffineAt D D'' (a' * a) (b' * b) (T' ∘ T) x := by
  obtain ⟨r, hr, f, F, σ, hf, rfl, hF, hfF⟩ := h
  have hQo : IsOpen (Ioo (-(a * r)) (a * r) ×ℂ Ioo (-(b * r)) (b * r)) :=
    IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  have hQ : (0 : ℂ) ∈ Ioo (-(a * r)) (a * r) ×ℂ Ioo (-(b * r)) (b * r) :=
    ⟨by simpa using mul_pos ha hr, by simpa using mul_pos hb hr⟩
  have h0 : F 0 = T (f 0) := by simpa using (hfF 0 (by simpa using hr) 0 (by simpa using hr)).symm
  obtain ⟨F', σ', V, hV, hF', hev⟩ := h'.exists_natural ha' hb' hF hQ h0
  rw [hQo.nhdsWithin_eq hQ] at hev
  have hL : Continuous fun w : ℂ =>
      ((a * w.re : ℝ) : ℂ) + ((σ : ℤ) * (b * w.im) : ℝ) * I := by fun_prop
  have hL' : Continuous fun w : ℂ =>
      ((a' * a * w.re : ℝ) : ℂ) + (b' * b * w.im : ℝ) * I := by fun_prop
  have hL0 := hL.tendsto 0
  have hL0' := hL'.tendsto 0
  simp only [zero_re, zero_im, mul_zero, ofReal_zero, zero_mul, add_zero] at hL0 hL0'
  obtain ⟨δ, hδ, hN⟩ := exists_rectangle_subset ((hL0.eventually hev).and (hL0'.eventually hV))
  simp only [zero_re, zero_im, zero_sub, zero_add] at hN
  have hδr := min_le_left r δ
  have hδ' := min_le_right r δ
  refine ⟨min r δ, lt_min hr hδ, f, F', σ' * σ, hf.mono ?_, rfl, hF'.mono fun w hw => ?_,
    fun s hs t ht => ?_⟩
  · exact fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · have h1 : ∀ c > 0, ∀ u ∈ Ioo (-(c * min r δ)) (c * min r δ), u / c ∈ Ioo (-δ) δ :=
      fun c hc u hu => ⟨by rw [lt_div_iff₀ hc]; nlinarith [hu.1], by
        rw [div_lt_iff₀ hc]; nlinarith [hu.2]⟩
    have h2 := (hN (a := ⟨w.re / (a' * a), w.im / (b' * b)⟩)
      ⟨h1 _ (mul_pos ha' ha) _ hw.1, h1 _ (mul_pos hb' hb) _ hw.2⟩).2
    simp only [mul_div_cancel₀ _ (mul_pos ha' ha).ne', mul_div_cancel₀ _ (mul_pos hb' hb).ne',
      re_add_im] at h2
    exact h2
  · have h1 := (hN (a := ⟨s, t⟩) ⟨⟨by linarith [hs.1], hs.2.trans_le hδ'⟩,
      by linarith [ht.1], ht.2.trans_le hδ'⟩).1
    rw [Function.comp_apply, hfF s ⟨by linarith [hs.1], hs.2.trans_le hδr⟩ t
      ⟨by linarith [ht.1], ht.2.trans_le hδr⟩, h1]
    congr 1
    apply Complex.ext <;> simp <;> ring

/-- **The vertical distance of images** under a map linear in natural coordinates. -/
theorem vdist_le_of_isAffineAt (ha : 0 < a) (hb : 0 < b) {f : ℂ → X} {U : Set ℂ}
    (hf : IsNatural D'.charts f U) (hU : Convex ℝ U) (h : ∀ z ∈ U, IsAffineAt D D' a b T (f z))
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    vdist D (T (f z)) (T (f w)) ≤ b * |z.im - w.im| := by
  refine vdist_le fun u hu => ?_
  set p : ℝ → ℂ := fun t => w + (t : ℂ) * (z - w)
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U := fun t ht => by
    have := hU.add_smul_sub_mem hw hz ht
    rwa [real_smul] at this
  have hpc : Continuous p := by fun_prop
  have key := abs_sub_le_of_eventually (φ := fun t => u (T (f (p t)))) (C := b * |z.im - w.im|)
    zero_le_one fun t ht => ?_
  · simpa [p] using key
  obtain ⟨F, σ, V, hV, hF, hev⟩ := (h _ (hp t ht)).exists_natural ha hb hf (hp t ht) rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hpt : Tendsto p (𝓝[Icc 0 1] t) (𝓝[U] (p t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hpc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun s hs => hp s hs)
  have hL : Continuous fun v : ℂ =>
      ((a * (v - p t).re : ℝ) : ℂ) + ((σ : ℤ) * (b * (v - p t).im) : ℝ) * I := by fun_prop
  have hL0 := (hL.tendsto (p t)).mono_left (nhdsWithin_le_nhds (s := U))
  have h0 := hev.self_of_nhdsWithin (hp t ht)
  simp only [sub_self, zero_re, zero_im, mul_zero, ofReal_zero, zero_mul, add_zero] at h0 hL0
  filter_upwards [hpt.eventually hev,
    hpt.eventually (hL0.eventually (Metric.ball_mem_nhds 0 hε))] with s hs1 hs2
  rw [hs1, h0]
  refine (hu.abs_sub_le (hF.mono hball) (convex_ball _ _) (Metric.mem_ball_self hε) hs2).trans_eq ?_
  have h3 : (p s - p t).im = (z.im - w.im) * (s - t) := by
    simp only [p]; simp; ring
  rw [h3]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_mul, abs_of_pos hb, mul_assoc]

end FurtherTheorems.PseudoAnosov
