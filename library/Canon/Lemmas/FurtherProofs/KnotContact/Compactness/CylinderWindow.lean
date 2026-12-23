/-
Relative distances of covectors, and cylinders that are close on one window.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise

/-!
# Cylinders that are close on a window

The relative distance of covectors does not change under scalings and satisfies a triangle
inequality up to a factor.  If two of the finitely many cylinders with the same action are close on
one half annulus, up to a translation and to a small motion of the centre, they are equal.

## Main results

* `KnotContact.Compactness.relDist_le`: the triangle inequality.
* `KnotContact.Compactness.IsSetting.exists_eq_of_near`: cylinders that are close on a window.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {x y z : Phase} {s t : ℝ}

theorem relDist_nonneg (x y : Phase) : 0 ≤ relDist x y := by
  unfold relDist
  positivity

/-- The relative distance of two multiples of one covector. -/
theorem relDist_scaleFibre_self (hx : x.2 ≠ 0) (s : ℝ) (ht : 0 < t) :
    relDist (scaleFibre s x) (scaleFibre t x) = |s / t - 1| := by
  have h : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h1 : s / t - 1 = (s - t) / t := by field_simp
  simp only [relDist, scaleFibre, sub_self, norm_zero, zero_add, ← sub_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, mul_inv, h1, abs_div]
  field_simp

theorem norm_snd_sub_le (hy : y.2 ≠ 0) (x : Phase) : ‖x.2 - y.2‖ ≤ relDist x y * ‖y.2‖ := by
  have h : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have h1 : ‖x.2 - y.2‖ = ‖y.2‖⁻¹ * ‖x.2 - y.2‖ * ‖y.2‖ := by field_simp
  rw [h1]
  gcongr
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem norm_snd_le (hy : y.2 ≠ 0) (x : Phase) : ‖x.2‖ ≤ (1 + relDist x y) * ‖y.2‖ := by
  have h1 := norm_add_le (x.2 - y.2) y.2
  rw [sub_add_cancel] at h1
  linarith [norm_snd_sub_le hy x]

/-- The triangle inequality of the relative distance. -/
theorem relDist_le (hy : y.2 ≠ 0) (hz : z.2 ≠ 0) (x : Phase) :
    relDist x z ≤ relDist x y * (1 + relDist y z) + relDist y z := by
  have hz0 : 0 < ‖z.2‖ := norm_pos_iff.2 hz
  have h1 : ‖x.1 - z.1‖ ≤ ‖x.1 - y.1‖ + ‖y.1 - z.1‖ := norm_sub_le_norm_sub_add_norm_sub ..
  have h2 : ‖x.2 - z.2‖ ≤ ‖x.2 - y.2‖ + ‖y.2 - z.2‖ := norm_sub_le_norm_sub_add_norm_sub ..
  have h3 : ‖z.2‖⁻¹ * ‖x.2 - y.2‖ ≤ ‖y.2‖⁻¹ * ‖x.2 - y.2‖ * (1 + relDist y z) := by
    have hy0 : 0 < ‖y.2‖ := norm_pos_iff.2 hy
    rw [inv_mul_le_iff₀ hz0]
    have h4 := mul_le_mul_of_nonneg_left (norm_snd_le hz y)
      (by positivity : 0 ≤ ‖y.2‖⁻¹ * ‖x.2 - y.2‖)
    refine (le_of_eq ?_).trans (h4.trans (le_of_eq ?_))
    · field_simp
    · ring
  have h4 : 0 ≤ ‖x.1 - y.1‖ * relDist y z := mul_nonneg (norm_nonneg _) (relDist_nonneg y z)
  have h5 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hz0.le)
  have h6 : relDist y z = ‖y.1 - z.1‖ + ‖z.2‖⁻¹ * ‖y.2 - z.2‖ := rfl
  have h7 : relDist x y = ‖x.1 - y.1‖ + ‖y.2‖⁻¹ * ‖x.2 - y.2‖ := rfl
  calc relDist x z = ‖x.1 - z.1‖ + ‖z.2‖⁻¹ * ‖x.2 - z.2‖ := rfl
    _ ≤ _ := by rw [h7, add_mul, mul_add] at *; linarith

/-- The relative distance is symmetric up to a factor two. -/
theorem relDist_le_two_mul (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) (h : relDist x y ≤ 1 / 2) :
    relDist y x ≤ 2 * relDist x y := by
  have hx0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have h1 : ‖y.2‖ ≤ 2 * ‖x.2‖ := by
    have h2 := norm_sub_norm_le y.2 x.2
    rw [norm_sub_rev] at h2
    nlinarith [norm_snd_sub_le hy x]
  have h2 : ‖x.2‖⁻¹ * ‖y.2 - x.2‖ ≤ 2 * (‖y.2‖⁻¹ * ‖x.2 - y.2‖) := by
    rw [norm_sub_rev, ← mul_assoc]
    gcongr
    rw [inv_le_comm₀ hx0 (by positivity), mul_inv, inv_inv]
    linarith
  have h3 : ‖y.1 - x.1‖ ≤ 2 * ‖x.1 - y.1‖ := by
    rw [norm_sub_rev]
    linarith [norm_nonneg (x.1 - y.1)]
  calc relDist y x = ‖y.1 - x.1‖ + ‖x.2‖⁻¹ * ‖y.2 - x.2‖ := rfl
    _ ≤ _ := by
      rw [show relDist x y = ‖x.1 - y.1‖ + ‖y.2‖⁻¹ * ‖x.2 - y.2‖ from rfl]
      linarith

/-- Covectors whose relative distance from `x` tends to zero tend to `x`. -/
theorem tendsto_of_relDist {α : Type*} {l : Filter α} {f : α → Phase} (hx : x.2 ≠ 0)
    (hf : ∀ᶠ k in l, (f k).2 ≠ 0) (h : Tendsto (fun k => relDist x (f k)) l (𝓝 0)) :
    Tendsto f l (𝓝 x) := by
  have h1 : ∀ᶠ k in l, ‖f k - x‖ ≤ (1 + 2 * ‖x.2‖) * (2 * relDist x (f k)) := by
    filter_upwards [hf, h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with k hk hk2
    have h2 := relDist_le_two_mul hx hk hk2
    have h3 := norm_snd_sub_le hx (f k)
    have h4 : ‖(f k).1 - x.1‖ ≤ relDist (f k) x := le_add_of_nonneg_right (by positivity)
    have h5 := relDist_nonneg x (f k)
    refine max_le (?_ : ‖(f k).1 - x.1‖ ≤ _) (?_ : ‖(f k).2 - x.2‖ ≤ _)
    · nlinarith [norm_nonneg x.2]
    · nlinarith [norm_nonneg x.2]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) h1 ?_)
  simpa using (h.const_mul 2).const_mul (1 + 2 * ‖x.2‖)

/-- A map without zeros in the fibres is uniformly continuous for the relative distance. -/
theorem exists_forall_relDist_le {w : ℂ → Phase} {K : Set ℂ} (hK : IsCompact K)
    (hw : ContinuousOn w K) (hw' : ∀ z ∈ K, (w z).2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ z' ∈ K, dist z' z < δ → relDist (w z') (w z) ≤ ε := by
  have hc : ContinuousOn (fun p : ℂ × ℂ => relDist (w p.1) (w p.2)) (K ×ˢ K) := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ => w p.1) (K ×ˢ K) :=
      hw.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℂ × ℂ => w p.2) (K ×ˢ K) :=
      hw.comp continuousOn_snd fun p hp => hp.2
    exact (h1.fst.sub h2.fst).norm.add ((h2.snd.norm.inv₀ fun p hp =>
      norm_ne_zero_iff.2 (hw' _ hp.2)).mul (h1.snd.sub h2.snd).norm)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    ((hK.prod hK).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ, hδ, fun z hz z' hz' hd => ?_⟩
  have h1 := h (z', z) ⟨hz', hz⟩ (z, z) ⟨hz, hz⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hd.le)
  have h2 : relDist (w z) (w z) = 0 := by simp [relDist]
  rw [Real.dist_eq, h2, sub_zero] at h1
  exact (le_abs_self _).trans h1

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

namespace IsSetting

theorem map_snd_ne_zero (h : IsSetting 𝒯 L R V) (i : ι) {w : ℂ} (hw : w ∈ upperHalf)
    (hw0 : w ≠ 0) : (V.map i w).2 ≠ 0 := by
  obtain ⟨T, -, hT, -⟩ := h.isBoundedCurve i
  exact hT.mapsTo ⟨hw0, hw⟩

theorem continuousOn_map (h : IsSetting 𝒯 L R V) (i : ι) :
    ContinuousOn (V.map i) ({0}ᶜ ∩ upperHalf) := by
  obtain ⟨T, -, hT, -⟩ := h.isBoundedCurve i
  exact hT.contDiffOn.continuousOn

/-- Two cylinders with one action, one a translate of the other on a half annulus, are equal. -/
theorem eq_of_eqOn (h : IsSetting 𝒯 L R V) {i j : ι} (hij : V.action i = V.action j) (hs : 0 < s)
    (heq : ∀ w ∈ upperHalf, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → V.map i w = scaleFibre s (V.map j w)) : i = j := by
  obtain ⟨κ, hκ⟩ := h.map_mul i
  obtain ⟨κ', hκ'⟩ := h.map_mul j
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have h2I : ((2 : ℝ) : ℂ) * Complex.I ∈ upperHalf := by simp [upperHalf]
  have hκκ' : κ = κ' := by
    have h1 := heq _ h2I (by simp) (by simp)
    rw [hκ 2 two_pos _ hI Complex.I_ne_zero, hκ' 2 two_pos _ hI Complex.I_ne_zero,
      heq _ hI (by simp) (by simp), scaleFibre_scaleFibre, scaleFibre_scaleFibre] at h1
    have h2 := smul_left_injective ℝ (h.map_snd_ne_zero j hI Complex.I_ne_zero)
      (congrArg Prod.snd h1)
    rw [mul_comm] at h2
    exact (Real.rpow_right_inj two_pos (by norm_num)).1 (mul_left_cancel₀ hs.ne' h2)
  refine h.eq_of_translate i j s hs hij fun w hw hw0 => ?_
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : w = (‖w‖ : ℝ) * ((‖w‖⁻¹ : ℝ) * w) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_mul]
  have h2 : ((‖w‖⁻¹ : ℝ) : ℂ) * w ∈ upperHalf := by
    show 0 ≤ (((‖w‖⁻¹ : ℝ) : ℂ) * w).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 hn.le) hw
  have h3 : ‖((‖w‖⁻¹ : ℝ) : ℂ) * w‖ = 1 := by
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h4 : ((‖w‖⁻¹ : ℝ) : ℂ) * w ≠ 0 := norm_ne_zero_iff.1 (h3 ▸ one_ne_zero)
  rw [h1, hκ _ hn _ h2 h4, hκ' _ hn _ h2 h4, heq _ h2 h3.ge (h3.le.trans one_le_two), hκκ',
    scaleFibre_scaleFibre, scaleFibre_scaleFibre, mul_comm]

/-- **Cylinders that are close on a window.**  Two cylinders with one action that are close on a
half annulus, up to a translation and a small motion of the centre, are equal. -/
theorem exists_eq_of_near (h : IsSetting 𝒯 L R V) :
    ∃ η > 0, ∀ i j, V.action i = V.action j → ∀ s b t : ℝ, 0 < s → 0 < t → |b| ≤ η * t →
      (∀ w ∈ upperHalf, t ≤ ‖w‖ → ‖w‖ ≤ 2 * t →
        relDist (V.map i w) (scaleFibre s (V.map j (w - b))) ≤ η) → i = j := by
  have := h.finite
  have key : ∀ i j, ∀ᶠ η in 𝓝[>] (0 : ℝ), V.action i = V.action j → ∀ s b t : ℝ, 0 < s → 0 < t →
      |b| ≤ η * t → (∀ w ∈ upperHalf, t ≤ ‖w‖ → ‖w‖ ≤ 2 * t →
        relDist (V.map i w) (scaleFibre s (V.map j (w - b))) ≤ η) → i = j := by
    intro i j
    by_contra hcon
    obtain ⟨η, hη, hηk⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    push Not at hηk
    choose hij s b t hs ht hb hst hne using hηk
    refine hne 0 ?_
    have hη0 : Tendsto η atTop (𝓝 0) := hη.mono_right nhdsWithin_le_nhds
    have hbt : Tendsto (fun k => b k / t k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) hη0
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht k)]
      exact (div_le_iff₀ (ht k)).2 (hb k)
    obtain ⟨κ, hκ⟩ := h.map_mul i
    obtain ⟨κ', hκ'⟩ := h.map_mul j
    set c : ℕ → ℝ := fun k => b k / t k
    set σ : ℕ → ℝ := fun k => (t k ^ κ)⁻¹ * (s k * t k ^ κ') with hσ
    have hσ0 : ∀ k, 0 < σ k := fun k => by have := hs k; have := ht k; positivity
    have hmem : ∀ w ∈ upperHalf, 1 ≤ ‖w‖ → ∀ᶠ k in atTop, w - c k ∈ {0}ᶜ ∩ upperHalf := by
      intro w hw hw1
      filter_upwards [hbt.norm.eventually_lt_const (norm_zero.trans_lt one_pos)] with k hk
      refine ⟨fun h0 => ?_, by simpa [upperHalf] using hw⟩
      rw [sub_eq_zero.1 h0, Complex.norm_real] at hw1
      exact hk.not_ge hw1
    have hconv : ∀ w ∈ upperHalf, 1 ≤ ‖w‖ →
        Tendsto (fun k => V.map j (w - c k)) atTop (𝓝 (V.map j w)) := by
      intro w hw hw1
      have h1 : Tendsto (fun k => w - c k) atTop (𝓝 w) := by
        simpa using tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 0).comp hbt)
      exact ((h.continuousOn_map j) w ⟨norm_pos_iff.1 (one_pos.trans_le hw1), hw⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h1, hmem w hw hw1⟩)
    have hlim : ∀ w ∈ upperHalf, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 →
        Tendsto (fun k => scaleFibre (σ k) (V.map j (w - c k))) atTop (𝓝 (V.map i w)) := by
      intro w hw hw1 hw2
      refine tendsto_of_relDist (h.map_snd_ne_zero i hw (norm_pos_iff.1 (one_pos.trans_le hw1)))
        ?_ (squeeze_zero' (Eventually.of_forall fun _ => relDist_nonneg _ _) ?_ hη0)
      · filter_upwards [hmem w hw hw1] with k hk
        exact smul_ne_zero (hσ0 k).ne' (h.map_snd_ne_zero j hk.2 hk.1)
      · filter_upwards [hmem w hw hw1] with k hk
        have htw : ‖(t k : ℂ) * w‖ = t k * ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht k)]
        have h1 := hst k (t k * w)
          (by simpa [upperHalf] using mul_nonneg (ht k).le hw)
          (htw ▸ le_mul_of_one_le_right (ht k).le hw1)
          (by rw [htw, mul_comm]; exact mul_le_mul_of_nonneg_right hw2 (ht k).le)
        have h2 : (t k : ℂ) * w - b k = t k * (w - c k) := by
          have : (t k : ℂ) ≠ 0 := by exact_mod_cast (ht k).ne'
          simp only [c, Complex.ofReal_div]
          field_simp
        have h3 : scaleFibre (s k * t k ^ κ') (V.map j (w - c k)) =
            scaleFibre (t k ^ κ) (scaleFibre (σ k) (V.map j (w - c k))) := by
          rw [scaleFibre_scaleFibre, hσ, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos (ht k) κ).ne']
        rwa [h2, hκ _ (ht k) _ hw (norm_pos_iff.1 (one_pos.trans_le hw1)),
          hκ' _ (ht k) _ hk.2 hk.1, scaleFibre_scaleFibre, h3,
          relDist_scaleFibre (Real.rpow_pos_of_pos (ht k) κ)] at h1
    have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
    have hjI := norm_pos_iff.2 (h.map_snd_ne_zero j hI Complex.I_ne_zero)
    have hσl : Tendsto σ atTop (𝓝 (‖(V.map i Complex.I).2‖ / ‖(V.map j Complex.I).2‖)) := by
      have h1 := (hlim _ hI (by simp) (by simp)).snd_nhds.norm.div
        (hconv _ hI (by simp)).snd_nhds.norm hjI.ne'
      refine h1.congr' ?_
      filter_upwards [hmem _ hI (by simp)] with k hk
      have h2 := norm_pos_iff.2 (h.map_snd_ne_zero j hk.2 hk.1)
      show ‖σ k • (V.map j (Complex.I - c k)).2‖ / ‖(V.map j (Complex.I - c k)).2‖ = σ k
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hσ0 k), mul_div_cancel_right₀ _ h2.ne']
    refine h.eq_of_eqOn (hij 0) (div_pos (norm_pos_iff.2
      (h.map_snd_ne_zero i hI Complex.I_ne_zero)) hjI) fun w hw hw1 hw2 =>
        tendsto_nhds_unique (hlim w hw hw1 hw2) ?_
    exact (hconv w hw hw1).fst_nhds.prodMk_nhds (hσl.smul (hconv w hw hw1).snd_nhds)
  obtain ⟨η, hη, hη0⟩ := ((eventually_all.2 fun i => eventually_all.2 (key i)).and
    self_mem_nhdsWithin).exists
  exact ⟨η, hη0, hη⟩

end IsSetting

end KnotContact.Compactness
