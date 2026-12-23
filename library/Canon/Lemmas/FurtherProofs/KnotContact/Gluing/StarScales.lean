/-
Discs that converge to a building of framed discs, compared with the maps glued from its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.Scales
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarMap

/-!
# Discs near a building

Discs that converge to a building of framed discs see the lower discs at the scales of the maps that
are glued from its discs; and on the necks the upper disc and the lower ones are near each other.

## Main results

* `KnotContact.Gluing.tendstoDisc_lower`: convergence to a lower disc.
* `KnotContact.Gluing.StarMap.tendsto_div_scale`: the scales of the lower discs.
* `KnotContact.Gluing.StarMap.exists_relDist_neck_le`: the discs on the necks.
-/

open Set Filter Topology

namespace KnotContact.Gluing

open Compactness (Cylinders Target TendstoDisc TendstoStar norm_snd_sub_le relDist relDist_le
  relDist_le_two_mul relDist_nonneg relDist_scaleFibre)

section

/-- Two covectors near a third one. -/
theorem relDist_le_four_mul {x y v : Phase} {η : ℝ} (hv : v.2 ≠ 0) (hη : η ≤ 1 / 4)
    (hx : relDist x v ≤ η) (hy : relDist y v ≤ η) : relDist x y ≤ 4 * η := by
  have hy0 : y.2 ≠ 0 := snd_ne_zero_of_relDist_le hv (hy.trans hη)
  have h1 := relDist_le hv hy0 x
  have h2 := relDist_le_two_mul hy0 hv (hy.trans (hη.trans (by norm_num)))
  have h3 := relDist_nonneg x v
  have h4 := relDist_nonneg v y
  nlinarith

variable {ι : Type*} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {a : ℕ → StarIndex p k' → ℝ}
  {u : ℕ → ℂ → Phase} {q t r : ℕ → Fin k → ℝ} {s : ℕ → ℝ}

/-- The discs near a building, zoomed in at a puncture where a disc hangs. -/
theorem tendstoDisc_lower (hp : Function.Injective p)
    (h : TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q t
      (fun m _ => Real.exp (s m)) r) (i : ι) :
    TendstoDisc (fun m => {z | z ∈ upperHalf ∧ t m (p i) * ‖z‖ ≤ r m (p i) ∧
        ∀ l, q m (p i) + t m (p i) * z ≠ a m (.inr ⟨i, l⟩)})
      (fun m l => (a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i))
      (fun m z => scaleFibre (Real.exp (s m)) (u m (q m (p i) + t m (p i) * z)))
      (E i).point (E i).map := by
  have h1 := h.lower (p i) (mem_range_self i)
  have hj : ∀ j : StarIndex p k', source p k' j = p i → ∃ l, j = .inr ⟨i, l⟩ := by
    rintro (j | ⟨i', l⟩) hj
    · exact absurd ⟨i, hj.symm⟩ j.2
    · obtain rfl := hp hj
      exact ⟨l, rfl⟩
  have hset (m : ℕ) : {z | z ∈ upperHalf ∧ t m (p i) * ‖z‖ ≤ r m (p i) ∧
      ∀ l, q m (p i) + t m (p i) * z ≠ a m (.inr ⟨i, l⟩)} = {z | z ∈ upperHalf ∧
        t m (p i) * ‖z‖ ≤ r m (p i) ∧ ∀ j, source p k' j = p i →
          q m (p i) + t m (p i) * z ≠ a m j} := by
    ext z
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h2 j hji => ?_,
      fun h2 l => h2 _ rfl⟩
    obtain ⟨l, rfl⟩ := hj j hji
    exact h2 l
  have hmap : lowerMap p E (p i) = (E i).map := hp.extend_apply _ _ _
  simp only [hset]
  refine ⟨fun l => h1.tendsto_point ⟨.inr ⟨i, l⟩, rfl⟩, fun t' ht' ε hε => ?_, ?_⟩
  · filter_upwards [h1.near t' ht' ε hε] with m hm z hz hzt
    rw [← hmap]
    refine hm z hz fun ⟨j, hji⟩ => ?_
    obtain ⟨l, rfl⟩ := hj j hji
    exact hzt l
  · obtain ⟨t', ht', h2⟩ := h1.near_point
    refine ⟨t', ht', fun ε hε => ?_⟩
    filter_upwards [h2 ε hε] with m hm l z hz hzt
    rw [← hmap]
    exact hm ⟨.inr ⟨i, l⟩, rfl⟩ z hz hzt

/-- The half discs that contain the lower discs are apart. -/
theorem exists_separation (hb : Function.Injective D.point)
    (h : TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q t
      (fun m _ => Real.exp (s m)) r) :
    ∃ c > 0, ∀ᶠ m in atTop, ∀ j, r m j ≤ c ∧ ∀ j', j' ≠ j → 2 * c ≤ |q m j - q m j'| := by
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (∀ j j', j' ≠ j → 2 * c < |D.point j - D.point j'|) ∧ 0 < c := by
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ j j', j' ≠ j → 2 * c < |D.point j - D.point j'| := by
      refine eventually_all.2 fun j => eventually_all.2 fun j' => ?_
      by_cases hj : j' = j
      · simp [hj]
      have h2 : 0 < |D.point j - D.point j'| := abs_pos.2 (sub_ne_zero.2 (hb.ne (Ne.symm hj)))
      filter_upwards [Ioo_mem_nhdsGT (half_pos h2)] with c hc _
      linarith [hc.2]
    exact (h1.and self_mem_nhdsWithin).exists
  refine ⟨c, hc0, eventually_all.2 fun j => .and ?_ (eventually_all.2 fun j' => ?_)⟩
  · by_cases hj : j ∈ range p
    · exact (h.tendsto_radius j hj).1.eventually_le_const hc0
    · exact .of_forall fun m => ((h.free (.inl ⟨j, hj⟩) hj m).2.trans_le hc0.le)
  · by_cases hj : j' = j
    · exact .of_forall fun _ h => absurd hj h
    · filter_upwards [((h.top.tendsto_point j).sub (h.top.tendsto_point j')).abs.eventually_const_lt
        (hc j j' hj)] with m hm _ using hm.le

/-- A sequence of covectors near multiples of one covector. -/
theorem tendsto_norm_div {α : Type*} {l : Filter α} {x : α → Phase} {c : α → ℝ} {v : Phase}
    (hv : v.2 ≠ 0) (hc : ∀ m, 0 < c m)
    (h : Tendsto (fun m => relDist (x m) (scaleFibre (c m) v)) l (𝓝 0)) :
    Tendsto (fun m => ‖(x m).2‖ / c m) l (𝓝 ‖v.2‖) := by
  have hv0 : 0 < ‖v.2‖ := norm_pos_iff.2 hv
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
    (by simpa using h.mul_const ‖v.2‖))
  have h1 := norm_snd_sub_le (y := scaleFibre (c m) v) (smul_ne_zero (hc m).ne' hv) (x m)
  have h2 : ‖(scaleFibre (c m) v).2‖ = c m * ‖v.2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (hc m).le]
  have h3 := (abs_norm_sub_norm_le (x m).2 (scaleFibre (c m) v).2).trans h1
  rw [h2] at h3
  rw [Real.dist_eq, show ‖(x m).2‖ / c m - ‖v.2‖ = (‖(x m).2‖ - c m * ‖v.2‖) / c m by
    field_simp [(hc m).ne'], abs_div, abs_of_pos (hc m), div_le_iff₀ (hc m)]
  linarith

end

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {a : ℕ → StarIndex p k' → ℝ}
  {u : ℕ → ℂ → Phase} {q t r : ℕ → Fin k → ℝ} {s : ℕ → ℝ} {𝒯 : Set Target} {L : Set Phase}
  {N : Phase → Phase} {V : Cylinders ν} {δ ε : ℝ} {e : Fin k → ν} {T : ℝ → Target}

/-- **The scales of the lower discs.**  Discs near a building see the lower discs at the scales of
the maps that are glued from its discs. -/
theorem StarMap.tendsto_div_scale (M : StarMap 𝒯 L N V δ ε D E p e T) (hε : 0 < ε)
    (hb : Function.Injective D.point) (hp : Function.Injective p)
    (h : TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q t
      (fun m _ => Real.exp (s m)) r) (i : ι) :
    Tendsto (fun m => t m (p i) / M.scale (s m) i) atTop (𝓝 1) := by
  have hpi : p i ∈ range p := mem_range_self i
  obtain ⟨hκ, hV⟩ := M.isConicMap i
  set W := V.map (e (p i)) with hW
  set κ := M.exponent i
  have hA : 0 < M.upper i := (M.hasNecks.pos i).1
  have hA' : 0 < M.lower i := (M.hasNecks.pos i).2
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hv : (W Complex.I).2 ≠ 0 := hV.fibre_ne_zero _ hI hI0
  have hr : ∀ m, 0 < r m (p i) := fun m => (h.pos m _ hpi).2.2
  have ht : ∀ m, 0 < t m (p i) := fun m => (h.pos m _ hpi).1
  obtain ⟨hr0, hrt⟩ := h.tendsto_radius _ hpi
  -- the points on the half circles
  let y : ℕ → ℂ := fun m => q m (p i) + r m (p i) * Complex.I
  have hn {c : ℝ} (hc : 0 < c) : ‖(c : ℂ) * Complex.I‖ = c := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hzero {f : ℕ → ℝ} (h0 : ∀ m, 0 ≤ f m) (hf : ∀ ε > 0, ∀ᶠ m in atTop, f m ≤ ε) :
      Tendsto f atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hf (ε / 2) (half_pos hε)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
    linarith
  have hsum {x y : ℕ → Phase} {c : ℕ → ℝ} (hc : ∀ m, 0 < c m)
      (h1 : ∀ ε > 0, ∀ᶠ m in atTop, relDist (x m) (y m) ≤ ε)
      (h2 : Tendsto (fun m => relDist (y m) (scaleFibre (c m) (W Complex.I))) atTop (𝓝 0)) :
      Tendsto (fun m => relDist (x m) (scaleFibre (c m) (W Complex.I))) atTop (𝓝 0) := by
    have h3 : ∀ m, (scaleFibre (c m) (W Complex.I)).2 ≠ 0 := fun m => smul_ne_zero (hc m).ne' hv
    refine squeeze_zero' (.of_forall fun m => relDist_nonneg _ _)
      ((h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).mono fun m hm =>
        relDist_le (snd_ne_zero_of_relDist_le (h3 m) hm) (h3 m) (x m)) ?_
    simpa using ((hzero (fun m => relDist_nonneg _ _) h1).mul (h2.const_add 1)).add h2
  -- seen from above
  have hup : Tendsto (fun m => relDist (u m (y m)) (scaleFibre (M.upper i * r m (p i) ^ κ)
      (W Complex.I))) atTop (𝓝 0) := by
    obtain ⟨c, hc, hsep⟩ := exists_separation hb h
    obtain ⟨t₀, ht₀, hpt⟩ := h.top.near_point
    refine hsum (y := fun m => D.map (D.point (p i) + r m (p i) * Complex.I))
      (fun m => mul_pos hA (Real.rpow_pos_of_pos (hr m) _)) (fun ε hε => ?_) ?_
    · filter_upwards [hpt ε hε, hsep, hr0.eventually_le_const ht₀] with m hm hc' hmt
      have h1 : y m - q m (p i) = r m (p i) * Complex.I := add_sub_cancel_left _ _
      have h2 := hm (p i) (y m) ⟨?_, fun j => ⟨fun hj => ?_, ?_⟩⟩ (by rwa [h1, hn (hr m)])
      · rwa [h1, add_comm] at h2
      · change 0 ≤ (q m (p i) + r m (p i) * Complex.I : ℂ).im
        simpa using (hr m).le
      · have := congrArg Complex.im hj
        simp [y, (hr m).ne'] at this
      · by_cases hj : j = p i
        · rw [hj, h1, hn (hr m)]
        · have h3 := (hc' (p i)).2 j hj
          have h4 := norm_sub_le (y m - q m j) (y m - q m (p i))
          rw [sub_sub_sub_cancel_left, h1, hn (hr m), ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at h4
          linarith [(hc' (p i)).1, (hc' j).1]
    · have h1 : Tendsto (fun m => M.size * r m (p i) ^ ε) atTop (𝓝 0) := by
        simpa [hε.ne'] using (hr0.rpow_const (.inr hε.le)).const_mul M.size
      refine squeeze_zero' (.of_forall fun m => relDist_nonneg _ _) ?_ h1
      filter_upwards [hr0.eventually_lt_const M.radius_pos.1] with m hm
      have h2 := (relDist_le_jetDist (norm_nonneg _)).trans (M.hasNecks.outer i
        (D.point (p i) + r m (p i) * Complex.I) ?_ ?_ ?_)
      · rwa [add_sub_cancel_left, hn (hr m), ← hW, hV.map_mul _ (hr m) _ hI hI0,
          scaleFibre_scaleFibre] at h2
      · change 0 ≤ (D.point (p i) + r m (p i) * Complex.I : ℂ).im
        simpa using (hr m).le
      · simp [(hr m).ne']
      · rwa [add_sub_cancel_left, hn (hr m)]
  -- seen from below
  have hlow : Tendsto (fun m => relDist (scaleFibre (Real.exp (s m)) (u m (y m)))
      (scaleFibre (M.lower i * (r m (p i) / t m (p i)) ^ κ) (W Complex.I))) atTop (𝓝 0) := by
    have hrt0 : ∀ m, 0 < r m (p i) / t m (p i) := fun m => div_pos (hr m) (ht m)
    refine hsum (y := fun m => (E i).map ((r m (p i) / t m (p i) : ℝ) * Complex.I))
      (fun m => mul_pos hA' (Real.rpow_pos_of_pos (hrt0 m) _)) (fun ε hε => ?_) ?_
    · obtain ⟨C, hC⟩ := Finite.exists_le fun l => |(E i).point l|
      filter_upwards [(tendstoDisc_lower hp h i).near 1 one_pos ε hε,
        hrt.eventually_ge_atTop (C + 1)] with m hm hmC
      have h1 : q m (p i) + t m (p i) * ((r m (p i) / t m (p i) : ℝ) * Complex.I) = y m := by
        have := Complex.ofReal_ne_zero.2 (ht m).ne'
        simp only [y]
        push_cast
        field_simp
      have h2 := hm ((r m (p i) / t m (p i) : ℝ) * Complex.I) ⟨?_, ?_, fun l hl => ?_⟩ fun l => ?_
      · rwa [h1] at h2
      · change 0 ≤ (((r m (p i) / t m (p i) : ℝ) : ℂ) * Complex.I).im
        simpa using (hrt0 m).le
      · rw [hn (hrt0 m), mul_div_cancel₀ _ (ht m).ne']
      · rw [h1] at hl
        have := congrArg Complex.im hl
        simp [y, (hr m).ne'] at this
      · have h3 := norm_sub_norm_le ((r m (p i) / t m (p i) : ℝ) * Complex.I) ((E i).point l)
        rw [hn (hrt0 m), Complex.norm_real, Real.norm_eq_abs] at h3
        linarith [hC l]
    · have h1 : Tendsto (fun m => M.size * (r m (p i) / t m (p i)) ^ (-ε)) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hε).comp hrt).const_mul M.size
      refine squeeze_zero' (.of_forall fun m => relDist_nonneg _ _) ?_ h1
      filter_upwards [hrt.eventually_gt_atTop M.size] with m hm
      have h2 := (relDist_le_jetDist (norm_nonneg _)).trans (M.hasNecks.inner i
        ((r m (p i) / t m (p i) : ℝ) * Complex.I) ?_ ?_)
      · rwa [hn (hrt0 m), ← hW, hV.map_mul _ (hrt0 m) _ hI hI0, scaleFibre_scaleFibre] at h2
      · change 0 ≤ (((r m (p i) / t m (p i) : ℝ) : ℂ) * Complex.I).im
        simpa using (hrt0 m).le
      · rwa [hn (hrt0 m)]
  -- the quotient of the two
  have hrt0 : ∀ m, 0 < r m (p i) / t m (p i) := fun m => div_pos (hr m) (ht m)
  have h1 := (tendsto_norm_div hv (fun m => mul_pos hA' (Real.rpow_pos_of_pos (hrt0 m) _)) hlow).div
    (tendsto_norm_div hv (fun m => mul_pos hA (Real.rpow_pos_of_pos (hr m) _)) hup)
    (norm_ne_zero_iff.2 hv)
  rw [div_self (norm_ne_zero_iff.2 hv)] at h1
  have h2 := h1.rpow_const (p := κ⁻¹) (.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [hup.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with m hm
  have hl := M.scale_pos (s m) i
  have h3 : 0 < ‖(u m (y m)).2‖ := norm_pos_iff.2 (snd_ne_zero_of_relDist_le (smul_ne_zero
    (mul_pos hA (Real.rpow_pos_of_pos (hr m) _)).ne' hv) hm)
  have h4 : Real.exp (s m) = M.lower i / (M.upper i * M.scale (s m) i ^ κ) := by
    rw [← inv_inj, ← Real.exp_neg, M.exp_neg (s m) i]
    field_simp
    rfl
  have h5 : ‖(scaleFibre (Real.exp (s m)) (u m (y m))).2‖ = Real.exp (s m) * ‖(u m (y m)).2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h6 : Real.exp (s m) * ‖(u m (y m)).2‖ / (M.lower i * (r m (p i) / t m (p i)) ^ κ) /
      (‖(u m (y m)).2‖ / (M.upper i * r m (p i) ^ κ)) = (t m (p i) / M.scale (s m) i) ^ κ := by
    have h7 := Real.rpow_pos_of_pos (hr m) κ
    have h8 := Real.rpow_pos_of_pos (ht m) κ
    have h9 := Real.rpow_pos_of_pos hl κ
    rw [h4, Real.div_rpow (hr m).le (ht m).le, Real.div_rpow (ht m).le hl.le]
    field_simp
  simp only [Pi.div_apply]
  rw [h5, h6, ← Real.rpow_mul (div_pos (ht m) hl).le, mul_inv_cancel₀ hκ.ne', Real.rpow_one]

/-- **The two discs on a neck** are near each other, at all scales. -/
theorem StarMap.exists_relDist_neck_le (M : StarMap 𝒯 L N V δ ε D E p e T) (hε : 0 < ε) (i : ι)
    {η : ℝ} (hη : 0 < η) :
    ∃ K τ : ℝ, 0 < K ∧ 0 < τ ∧ ∀ (s : ℝ), ∀ z ∈ upperHalf,
      K * M.scale s i ≤ ‖z - D.point (p i)‖ → ‖z - D.point (p i)‖ ≤ τ →
      relDist (D.map z)
        (scaleFibre (Real.exp (-s)) ((E i).map ((z - D.point (p i)) / M.scale s i))) ≤ η ∧
      relDist (scaleFibre (Real.exp (-s)) ((E i).map ((z - D.point (p i)) / M.scale s i)))
        (D.map z) ≤ η := by
  obtain ⟨-, hV⟩ := M.isConicMap i
  obtain ⟨hA, hA'⟩ := M.hasNecks.pos i
  have hη₁ : 0 < min (1 / 4) (η / 4) := by positivity
  set η₁ := min (1 / 4) (η / 4)
  have hsize : 0 ≤ M.size := (abs_nonneg _).trans (M.isNest.abs_le i)
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ⟩ : ∃ τ : ℝ, (τ < M.radius ∧ M.size * τ ^ ε ≤ η₁) ∧ 0 < τ := by
    have h1 : Tendsto (fun τ : ℝ => M.size * τ ^ ε) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun τ : ℝ => τ ^ ε) (𝓝 0) (𝓝 0) := by
        simpa [hε.ne'] using (Real.continuousAt_rpow_const 0 ε (.inr hε.le)).tendsto
      simpa using (h2.const_mul M.size).mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < M.radius :=
      mem_of_superset (Ioo_mem_nhdsGT M.radius_pos.1) fun τ h => h.2
    exact ((h3.and (h1.eventually_le_const hη₁)).and self_mem_nhdsWithin).exists
  obtain ⟨K, hK1, hK2, hK⟩ : ∃ K : ℝ, M.size < K ∧ M.size * K ^ (-ε) ≤ η₁ ∧ 0 < K := by
    have h1 : Tendsto (fun K : ℝ => M.size * K ^ (-ε)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hε).const_mul M.size
    exact ((eventually_gt_atTop _).and ((h1.eventually_le_const hη₁).and
      (eventually_gt_atTop 0))).exists
  refine ⟨K, τ, hK, hτ, fun s z hz hz1 hz2 => ?_⟩
  have hl := M.scale_pos s i
  have hl' : (M.scale s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hz0 : 0 < ‖z - D.point (p i)‖ := (mul_pos hK hl).trans_le hz1
  have hzx : z - D.point (p i) ≠ 0 := norm_pos_iff.1 hz0
  have hzu : z - D.point (p i) ∈ upperHalf := by
    have : 0 ≤ z.im := hz
    change 0 ≤ (z - D.point (p i)).im
    simpa using this
  have hζ : (z - D.point (p i)) / M.scale s i ∈ upperHalf := mapsTo_upperHalf_div hl hz
  have hζ0 : (z - D.point (p i)) / M.scale s i ≠ 0 := div_ne_zero hzx hl'
  have hζn : ‖(z - D.point (p i)) / M.scale s i‖ = ‖z - D.point (p i)‖ / M.scale s i := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hζK : K ≤ ‖(z - D.point (p i)) / M.scale s i‖ := by
    rwa [hζn, le_div_iff₀ hl]
  have h1 := ((relDist_le_jetDist (norm_nonneg _)).trans (M.hasNecks.outer i z hz
    (sub_ne_zero.1 hzx) (hz2.trans_lt hτ1))).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hz0.le hz2 hε.le) hsize).trans hτ2)
  have h2 : relDist (scaleFibre (Real.exp (-s)) ((E i).map ((z - D.point (p i)) / M.scale s i)))
      (scaleFibre (M.upper i) (V.map (e (p i)) (z - D.point (p i)))) ≤ η₁ := by
    have h3 := ((relDist_le_jetDist (norm_nonneg _)).trans (M.hasNecks.inner i _ hζ
      (hK1.trans_le hζK))).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hK hζK
        (neg_nonpos.2 hε.le)) hsize).trans hK2)
    have h4 : scaleFibre (M.upper i) (V.map (e (p i)) (z - D.point (p i))) =
        scaleFibre (Real.exp (-s)) (scaleFibre (M.lower i)
          (V.map (e (p i)) ((z - D.point (p i)) / M.scale s i))) := by
      have h5 := hV.map_mul _ hl _ hζ hζ0
      rw [mul_div_cancel₀ _ hl'] at h5
      rw [h5, scaleFibre_scaleFibre, scaleFibre_scaleFibre, M.exp_neg s i]
      congr 1
      field_simp
    rwa [h4, relDist_scaleFibre (Real.exp_pos _)]
  have hv : (scaleFibre (M.upper i) (V.map (e (p i)) (z - D.point (p i)))).2 ≠ 0 :=
    smul_ne_zero hA.ne' (hV.fibre_ne_zero _ hzu hzx)
  have h3 : 4 * η₁ ≤ η := by linarith [min_le_right (1 / 4) (η / 4)]
  exact ⟨(relDist_le_four_mul hv (min_le_left _ _) h1 h2).trans h3,
    (relDist_le_four_mul hv (min_le_left _ _) h2 h1).trans h3⟩

end KnotContact.Gluing
