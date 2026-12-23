/-
Convergence at all points of discs that converge on compact parts of the open half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.BuildingEnergy

/-!
# Convergence at all points

Discs that converge on compact parts of the open half plane to the discs of a building of one or two
levels, and have the ends of the building, lose no energy.  So their punctures converge to those of
the building, and the discs converge at all points.

## Main results

* `KnotContact.Compactness.IsSetting.tendstoDisc`: convergence to one disc.
* `KnotContact.Compactness.IsSetting.exists_tendstoStar`: convergence to a building of two levels.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ₁ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {T' : Target} {u : ℕ → ℂ → Phase} {w : ℂ → Phase} {c : ι}

theorem TendstoDisc.mono {D D' : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {b : κ → ℝ}
    (h : TendstoDisc D a u b w) (hD : ∀ n, D' n ⊆ D n) : TendstoDisc D' a u b w where
  tendsto_point := h.tendsto_point
  near t ht ε hε := (h.near t ht ε hε).mono fun n hn z hz => hn z (hD n hz)
  near_point := h.near_point.imp fun _ ht => ⟨ht.1, fun ε hε =>
    (ht.2 ε hε).mono fun n hn i z hz => hn i z (hD n hz)⟩

/-- Points of the real line that are near their places, up to a permutation, and in the order of
their places, are near their own places. -/
theorem eventually_abs_sub_lt [Finite κ] {a p t : ℕ → κ → ℝ} (ha : ∀ n, Function.Injective (a n))
    (h : ∀ j k, ∃ ρ > 0, ∀ᶠ n in atTop, a n j < a n k → p n j + ρ * (t n j + t n k) ≤ p n k)
    (hp : ∀ j, ∀ ρ > 0, ∀ᶠ n in atTop, ∃ k, |a n k - p n j| < ρ * t n j) (j : κ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ n in atTop, |a n j - p n j| < ρ * t n j := by
  choose r hr h using h
  obtain ⟨r₀, hr₀, hr'⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : κ × κ => (0 : ℝ))
    (y := fun i => r i.1 i.2) fun i => hr i.1 i.2
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (h j),
    eventually_all.2 fun j => hp j (min ρ r₀) (lt_min hρ hr₀)] with n h1 h2
  choose σ hσ using h2
  have ht : ∀ j, 0 < t n j := fun j =>
    pos_of_mul_pos_right ((abs_nonneg _).trans_lt (hσ j)) (lt_min hρ hr₀).le
  let _ : LinearOrder κ := LinearOrder.lift' (a n) (ha n)
  have hmono : StrictMono σ := fun j k hjk => by
    have h3 := h1 j k hjk
    have h4 := abs_lt.1 (hσ j)
    have h5 := abs_lt.1 (hσ k)
    have h6 : min ρ r₀ * (t n j + t n k) ≤ r j k * (t n j + t n k) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith [hr' (j, k)]))
        (add_pos (ht j) (ht k)).le
    show a n (σ j) < a n (σ k)
    linarith
  have h3 := hσ j
  rw [le_antisymm hmono.apply_le hmono.le_apply] at h3
  exact h3.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (ht j).le)

/-- If there is little energy near a puncture of a limit, punctures converge to it. -/
theorem IsSetting.exists_puncture (h : IsSetting 𝒯 L R V) {ℓ : ℝ} (h0 : 0 ≤ ℓ)
    (hℓ : ∀ i, ℓ < |V.action i|) (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯) (hTT' : TendstoTarget T T')
    [Finite κ₁] {b : κ₁ → ℝ} {e : κ₁ → ι} (hw : IsEndDisc T' L R V b c e w) {p : ℕ → κ → ℝ}
    (hu : ∀ n, IsBoundedCurve (T n) L R upperHalf {z | ∀ j, z ≠ p n j} (u n))
    (hconv : ∀ z : ℂ, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z))) (i : κ₁) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hE : ∀ᶠ n in atTop, (T n).energy upperHalf (ball (b i : ℂ) ρ₀) (u n) ≤ ENNReal.ofReal ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n in atTop, ∃ j, |p n j - b i| < ρ := by
  obtain ⟨d, hd, hbd⟩ := exists_forall_le_of_injective hw.1
  have hsub : ball (b i : ℂ) (min ρ (min ρ₀ d)) ⊆ ball (b i : ℂ) ρ₀ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub' : ball (b i : ℂ) (min ρ (min ρ₀ d)) \ {(b i : ℂ)} ⊆ {z | ∀ j, z ≠ b j} := by
    rintro _ ⟨hz, hz'⟩ j rfl
    have h1 := (mem_ball_iff_norm.1 hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hbd i j fun hij => hz' (hij ▸ rfl)]
  have ha : Tendsto (T'.halfAction w (b i)) (𝓝[>] 0) (𝓝 (V.action (e i))) := by
    obtain ⟨-, Z, e', hZ, he, hw⟩ := hw
    exact he i ▸ hw.ends_action (b i) (Finset.mem_coe.1 (hZ ▸ mem_range_self i))
  filter_upwards [h.eventually_not_isBoundedCurve h0 hℓ hT hT' hTT' (lt_min hρ (lt_min hρ₀ hd))
    (hw.isBoundedCurve.toIsCurve.mono (isOpen_ball.sdiff isClosed_singleton) hsub') ha
    (fun z _ hz => hconv z hz) (hE.mono fun n hn =>
      (lintegral_mono_set (inter_subset_inter_left _ hsub)).trans hn)] with n hn
  by_contra! hcon
  refine hn ((hu n).mono isOpen_ball ?_)
  rintro _ hz j rfl
  have h1 := (mem_ball_iff_norm.1 hz).trans_le (min_le_left _ _)
  rw [← Complex.ofReal_sub, Complex.norm_real] at h1
  exact (hcon j).not_gt h1

namespace IsTwoLevel

variable {f : κ → κ₁} {A : Set κ₁} {a : ℕ → κ → ℝ} {e : κ → ι} {b : κ₁ → ℝ} {e₁ : κ₁ → ι}
  {T'' : κ₁ → Target} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase} {q t s : ℕ → κ₁ → ℝ}

/-- The places of the lower discs are near the punctures of the upper one. -/
theorem eventually_lt [Finite κ₁] (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s)
    {d : ℝ} (hd : 0 < d) : ∀ᶠ n in atTop, ∀ i ∈ A, |q n i - b i| < d ∧ √(t n i) < d := by
  refine (eventually_all_finite (toFinite A)).2 fun i hi => ?_
  have h1 := (Real.continuous_sqrt.tendsto _).comp (h.tendsto_unit i hi)
  rw [Real.sqrt_zero] at h1
  exact (Metric.tendsto_nhds.1 (h.tendsto_centre i hi) d hd).and (h1.eventually_lt_const hd)

theorem exists_near [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    {i : κ₁} (hi : i ∉ A) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n in atTop, ∃ k, |a n k - b i| < ρ := by
  obtain ⟨ℓ, hℓ, hℓ'⟩ := hS.exists_lt_abs_action
  obtain ⟨K₀, hK₀, hK₀', K, -, hE⟩ := h.exists_energy_le hS hℓ
  obtain ⟨m, hm, hmK⟩ := hK₀'.exists_forall_le' Complex.continuous_im.continuousOn hK₀
  obtain ⟨d, hd, hdb⟩ := exists_forall_le_of_injective h.isEndDisc_top.1
  refine hS.exists_puncture hℓ.le hℓ' h.mem h.mem_top h.tendsto_top h.isEndDisc_top
    (fun n => (h.isEndDisc n).isBoundedCurve) (fun z hz => h.conv.tendsto_at hz) i (lt_min hm hd)
      ?_ hρ
  filter_upwards [hE 1 le_rfl, h.eventually_lt hd] with n hn hn'
  rw [← (T n).energyMeasure_apply (u n) isOpen_ball.measurableSet]
  refine le_trans (measure_mono ?_) hn.1
  refine fun z hz => ⟨fun j hj => ?_, fun hz' => ?_⟩
  · have h1 := (mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _)
    have h2 := norm_add₃_le (a := -(z - b i)) (b := z - q n j) (c := ((q n j - b j : ℝ) : ℂ))
    have h3 : -(z - b i) + (z - q n j) + ((q n j - b j : ℝ) : ℂ) = b i - b j := by
      push_cast
      ring
    rw [h3, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [hdb j i fun hij => hi (hij ▸ hj), hn' j hj]
  · have h1 := (mem_ball_iff_norm.1 hz).trans_le (min_le_left _ _)
    have h2 := (le_abs_self _).trans (Complex.abs_im_le_norm (z - b i))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    exact (hmK z hz').not_gt (h2.trans_lt h1)

theorem affine_ne_iff {q t x : ℝ} (ht : 0 < t) {z : ℂ} :
    q + t * z ≠ x ↔ z ≠ ((x - q) / t : ℝ) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [Complex.ofReal_div, Complex.ofReal_sub, ne_eq, ne_eq, eq_div_iff ht', eq_sub_iff_add_eq',
    mul_comm]

theorem exists_near_lower [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    {j : κ} (hj : f j ∈ A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ k, |(a n k - q n (f j)) / t n (f j) - b' j| < ρ := by
  obtain ⟨ℓ, hℓ, hℓ'⟩ := hS.exists_lt_abs_action
  obtain ⟨K₀, -, -, K, hK, hE⟩ := h.exists_energy_le hS hℓ
  obtain ⟨m, hm, hmK⟩ :=
    (hK _ hj).2.exists_forall_le' Complex.continuous_im.continuousOn (hK _ hj).1
  refine hS.exists_puncture hℓ.le hℓ'
    (fun n => hS.isFamily.scale_mem _ (h.mem n) _ (inv_pos.2 (h.factor_pos n _ hj)))
      (h.mem_lower _ hj) (h.tendsto_lower _ hj) (h.isEndDisc_lower _ hj) (fun n => ?_)
        (fun z hz => (h.conv_lower _ hj).tendsto_at hz) ⟨j, rfl⟩ hm ?_ hρ
  · simpa only [affine_ne_iff (h.unit_pos n _ hj)] using h.isBoundedCurve_lower hS hj n
  · have hM : 0 < |b' j| + m := by positivity
    filter_upwards [hE 1 le_rfl, h.eventually_lt (inv_pos.2 hM)] with n hn hn'
    rw [← Target.energyMeasure_apply _ _ isOpen_ball.measurableSet,
      (T n).energyMeasure_comp_affine hS.isFamily (h.mem n) (h.isEndDisc n).isCurve
        (h.unit_pos n _ hj) (h.factor_pos n _ hj) isOpen_ball]
    refine le_trans (measure_mono ?_) (hn.2 _ hj)
    refine fun z hz => ⟨?_, fun hz' => ?_⟩
    · have ht := h.unit_pos n _ hj
      have h1 := norm_lt_of_mem_ball hz
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht, div_lt_iff₀ ht] at h1
      have h2 := (lt_inv_comm₀ (Real.sqrt_pos.2 ht) hM).1 (hn' _ hj).2
      rw [one_mul]
      refine h1.trans ((mul_lt_mul_of_pos_right h2 ht).trans_eq ?_)
      rw [inv_mul_eq_div, Real.div_sqrt]
    · have h1 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
      exact (hmK _ hz').not_gt ((le_abs_self _).trans_lt h1)

/-- **The punctures converge** to those of the building. -/
theorem tendsto_puncture [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    (j : κ) : (f j ∉ A → Tendsto (fun n => a n j) atTop (𝓝 (b (f j)))) ∧
      (f j ∈ A → Tendsto (fun n => (a n j - q n (f j)) / t n (f j)) atTop (𝓝 (b' j))) := by
  classical
  set p : ℕ → κ → ℝ := fun n j => if f j ∈ A then q n (f j) + t n (f j) * b' j else b (f j) with hp
  set U : ℕ → κ → ℝ := fun n j => if f j ∈ A then t n (f j) else 1 with hU
  have h0 : ∀ j, Tendsto (fun n => p n j) atTop (𝓝 (b (f j))) ∧ ∀ᶠ n in atTop, U n j ≤ 1 := by
    intro j
    by_cases hA : f j ∈ A
    · have h1 := (h.tendsto_centre _ hA).add ((h.tendsto_unit _ hA).mul_const (b' j))
      simp only [hp, hU, if_pos hA]
      exact ⟨by simpa using h1, (h.tendsto_unit _ hA).eventually_le_const one_pos⟩
    · simp [hp, hU, if_neg hA]
  have h1 : ∀ j k, ∃ ρ > 0, ∀ᶠ n in atTop,
      a n j < a n k → p n j + ρ * (U n j + U n k) ≤ p n k := by
    intro j k
    rcases lt_trichotomy (b (f j)) (b (f k)) with hjk | hjk | hjk
    · refine ⟨(b (f k) - b (f j)) / 4, by linarith, ?_⟩
      filter_upwards [(h0 j).2, (h0 k).2, (h0 j).1.eventually_lt_const
        (show b (f j) < b (f j) + (b (f k) - b (f j)) / 4 by linarith), (h0 k).1.eventually_const_lt
        (show b (f k) - (b (f k) - b (f j)) / 4 < b (f k) by linarith)] with n h1 h2 h3 h4 _
      nlinarith
    · have hjk' := h.isEndDisc_top.1 hjk
      by_cases hA : f j ∈ A
      · rcases lt_trichotomy (b' j) (b' k) with hb | hb | hb
        · refine ⟨(b' k - b' j) / 2, by linarith, Eventually.of_forall fun n _ => ?_⟩
          simp only [hp, hU, ← hjk', if_pos hA]
          linarith
        · have h2 : (⟨j, rfl⟩ : {k // f k = f j}) = ⟨k, hjk'.symm⟩ := (h.isEndDisc_lower _ hA).1 hb
          exact ⟨1, one_pos, Eventually.of_forall fun n hn =>
            (hn.ne (congrArg _ (congrArg Subtype.val h2))).elim⟩
        · exact ⟨1, one_pos, Eventually.of_forall fun n hn =>
            (hn.not_gt (h.lt n k j (Or.inr ⟨hjk'.symm, hb⟩))).elim⟩
      · exact ⟨1, one_pos, Eventually.of_forall fun n hn =>
          (hn.ne (congrArg _ ((h.existsUnique _ hA).unique rfl hjk'.symm))).elim⟩
    · exact ⟨1, one_pos, Eventually.of_forall fun n hn =>
        (hn.not_gt (h.lt n k j (Or.inl hjk))).elim⟩
  have hdiv : ∀ {j}, f j ∈ A → ∀ n k ρ, |a n k - (q n (f j) + t n (f j) * b' j)| <
      ρ * t n (f j) ↔ |(a n k - q n (f j)) / t n (f j) - b' j| < ρ := fun {j} hA n k ρ => by
    have ht := h.unit_pos n _ hA
    rw [← div_lt_iff₀ ht, ← abs_of_pos ht, ← abs_div, abs_of_pos ht, ← sub_sub, sub_div,
      mul_div_cancel_left₀ _ ht.ne']
  have h2 : ∀ j, ∀ ρ > 0, ∀ᶠ n in atTop, ∃ k, |a n k - p n j| < ρ * U n j := by
    intro j ρ hρ
    by_cases hA : f j ∈ A
    · simpa only [hp, hU, if_pos hA, hdiv hA] using h.exists_near_lower hS hA hρ
    · simpa only [hp, hU, if_neg hA, mul_one] using h.exists_near hS hA hρ
  have h3 := fun ρ => eventually_abs_sub_lt (fun n => (h.isEndDisc n).1) h1 h2 j (ρ := ρ)
  constructor <;> intro hA
  · simp only [hp, hU, if_neg hA, mul_one] at h3
    exact Metric.tendsto_nhds.2 h3
  · simp only [hp, hU, if_pos hA, hdiv hA] at h3
    exact Metric.tendsto_nhds.2 h3

theorem tendsto_apply [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    (j : κ) : Tendsto (fun n => a n j) atTop (𝓝 (b (f j))) := by
  by_cases hj : f j ∈ A
  · have h1 := (h.tendsto_centre _ hj).add
      ((h.tendsto_unit _ hj).mul ((h.tendsto_puncture hS j).2 hj))
    rw [zero_mul, add_zero] at h1
    refine h1.congr fun n => ?_
    rw [mul_div_cancel₀ _ (h.unit_pos n _ hj).ne', add_sub_cancel]
  · exact (h.tendsto_puncture hS j).1 hj

/-- The places at which levels are separated: those of the lower discs and the free punctures. -/
theorem exists_place (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) :
    ∃ q' : ℕ → κ₁ → ℝ, (∀ i ∈ A, ∀ n, q' n i = q n i) ∧ ∀ j, f j ∉ A → ∀ n, q' n (f j) = a n j := by
  classical
  choose g hg hg' using h.existsUnique
  exact ⟨fun n i => if hi : i ∈ A then q n i else a n (g i hi), fun i hi n => dif_pos hi,
    fun j hj n => (dif_neg hj).trans (congrArg _ (hg' _ hj j rfl).symm)⟩

theorem isOpen_levelDomain [Finite κ] (q r : ℕ → κ → ℝ) (δ : ℕ → ℝ) (Λ : ℝ) (n : ℕ) :
    IsOpen (levelDomain q r δ Λ n) := by
  refine (isOpen_lt (by fun_prop) continuous_const).and ?_
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne.and (isOpen_lt continuous_const (by fun_prop))

/-- The upper level. -/
theorem isLevel_top [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    {q' : ℕ → κ₁ → ℝ} (hq : ∀ i ∈ A, ∀ n, q' n i = q n i)
    (hq' : ∀ j, f j ∉ A → ∀ n, q' n (f j) = a n j) :
    IsLevel 𝒯 L R V T u q' (fun n => A.indicator fun i => √(t n i)) (fun _ => 0) T' b c e₁ w where
  mem := h.mem
  mem_limit := h.mem_top
  tendsto_target := h.tendsto_top
  isEndDisc := h.isEndDisc_top
  tendsto_point i := by
    by_cases hi : i ∈ A
    · simpa only [hq i hi] using h.tendsto_centre i hi
    · obtain ⟨j, rfl, -⟩ := h.existsUnique i hi
      simpa only [hq' j hi] using (h.tendsto_puncture hS j).1 hi
  tendsto_size i := by
    by_cases hi : i ∈ A
    · simpa [hi] using (h.tendsto_unit i hi).sqrt
    · simp [hi]
  tendsto_outer := tendsto_const_nhds
  outer_nonneg _ := le_rfl
  isBoundedCurve Λ hΛ := by
    have h1 : ∀ᶠ n in atTop, ∀ j, f j ∈ A → Λ * |a n j - q n (f j)| ≤ √(t n (f j)) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : f j ∈ A
      · have h2 := ((h.tendsto_unit _ hj).sqrt.mul ((h.tendsto_puncture hS j).2 hj).abs).const_mul Λ
        rw [Real.sqrt_zero, zero_mul, mul_zero] at h2
        filter_upwards [h2.eventually_le_const one_pos] with n hn _
        have ht := h.unit_pos n _ hj
        rwa [abs_div, abs_of_pos ht, mul_div_left_comm, Real.sqrt_div_self, ← mul_assoc,
          ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 ht)] at hn
      · exact Eventually.of_forall fun n hn => (hj hn).elim
    refine h1.mono fun n hn => (h.isEndDisc n).isBoundedCurve.mono (isOpen_levelDomain _ _ _ _ _) ?_
    rintro _ hz j rfl
    by_cases hj : f j ∈ A
    · have h2 := (hz.2 (f j)).2
      simp only [indicator_of_mem hj, hq _ hj, ← Complex.ofReal_sub, Complex.norm_real] at h2
      exact (hn j hj).not_gt h2
    · exact (hz.2 (f j)).1 (congrArg _ (hq' j hj n).symm)
  energy_le := by
    have := Fintype.ofFinite κ
    refine ⟨V.action c - ∑ j, V.action (e j), Eventually.of_forall fun n => ?_⟩
    rw [← (T n).energyMeasure_apply _ (isOpen_levelDomain _ _ _ _ _).measurableSet]
    exact (measure_mono (subset_univ _)).trans_eq
      ((h.isEndDisc n).energyMeasure_univ hS (h.mem n)).2
  energy_small ε hε := by
    obtain ⟨K₀, hK₀, hK₀', K, -, hE⟩ := h.exists_energy_le hS hε
    refine ⟨K₀, hK₀, hK₀', fun Λ hΛ => (hE Λ hΛ).mono fun n hn => ?_⟩
    rw [← (T n).energyMeasure_apply _
      ((isOpen_levelDomain _ _ _ _ _).sdiff hK₀'.isClosed).measurableSet]
    refine le_trans (measure_mono (sdiff_subset_sdiff_left ?_)) hn.1
    intro z hz i hi
    simpa [hi, hq i hi] using (hz.2 i).2
  tendsto z hz := h.conv.tendsto_at hz

/-- The lower levels. -/
theorem isLevel_lower [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    {i : κ₁} (hi : i ∈ A) :
    IsLevel 𝒯 L R V (fun n => (T n).scale (s n i)⁻¹)
      (fun n z => scaleFibre (s n i) (u n (q n i + t n i * z)))
      (fun n (j : {j // f j = i}) => (a n j - q n i) / t n i) (fun _ _ => 0) (fun n => √(t n i))
      (T'' i) (fun j => b' j) (e₁ i) (fun j => e j) (w' i) where
  mem n := hS.isFamily.scale_mem _ (h.mem n) _ (inv_pos.2 (h.factor_pos n i hi))
  mem_limit := h.mem_lower i hi
  tendsto_target := h.tendsto_lower i hi
  isEndDisc := h.isEndDisc_lower i hi
  tendsto_point := by
    rintro ⟨j, rfl⟩
    exact (h.tendsto_puncture hS j).2 hi
  tendsto_size _ := tendsto_const_nhds
  tendsto_outer := by simpa using (h.tendsto_unit i hi).sqrt
  outer_nonneg _ := Real.sqrt_nonneg _
  isBoundedCurve Λ hΛ := by
    have h1 : ∀ᶠ n in atTop, ∀ j, f j ≠ i → Λ * √(t n i) < |a n j - q n i| := by
      refine eventually_all.2 fun j => ?_
      rcases eq_or_ne (f j) i with hj | hj
      · exact Eventually.of_forall fun n hn => (hn hj).elim
      · have h2 := ((h.tendsto_apply hS j).sub (h.tendsto_centre i hi)).abs
        have h3 := (h.tendsto_unit i hi).sqrt.const_mul Λ
        rw [Real.sqrt_zero, mul_zero] at h3
        exact (h3.eventually_lt h2 (abs_pos.2 (sub_ne_zero.2 fun hb =>
          hj (h.isEndDisc_top.1 hb)))).mono fun n hn _ => hn
    refine h1.mono fun n hn => (h.isBoundedCurve_lower hS hi n).mono (isOpen_levelDomain _ _ _ _ _)
      fun z hz j => ?_
    have ht := h.unit_pos n i hi
    rcases eq_or_ne (f j) i with hj | hj
    · exact (affine_ne_iff ht).2 (hz.2 ⟨j, hj⟩).1
    · intro hzj
      have h2 := hz.1
      rw [← eq_sub_iff_add_eq', ← Complex.ofReal_sub] at hzj
      have h3 := congrArg norm hzj
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le] at h3
      refine (hn j hj).not_gt ?_
      rw [← Real.norm_eq_abs, ← h3]
      nlinarith [Real.mul_self_sqrt ht.le, Real.sqrt_pos.2 ht]
  energy_le := by
    have := Fintype.ofFinite κ
    refine ⟨V.action c - ∑ j, V.action (e j), Eventually.of_forall fun n => ?_⟩
    rw [← Target.energyMeasure_apply _ _ (isOpen_levelDomain _ _ _ _ _).measurableSet,
      (T n).energyMeasure_comp_affine hS.isFamily (h.mem n) (h.isEndDisc n).isCurve
        (h.unit_pos n i hi) (h.factor_pos n i hi) (isOpen_levelDomain _ _ _ _ _)]
    exact (measure_mono (subset_univ _)).trans_eq
      ((h.isEndDisc n).energyMeasure_univ hS (h.mem n)).2
  energy_small ε hε := by
    obtain ⟨K₀, -, -, K, hK, hE⟩ := h.exists_energy_le hS hε
    refine ⟨K i, (hK i hi).1, (hK i hi).2, fun Λ hΛ => (hE Λ hΛ).mono fun n hn => ?_⟩
    have ho := (isOpen_levelDomain (fun n (j : {j // f j = i}) => (a n j - q n i) / t n i)
      (fun _ _ => 0) (fun n => √(t n i)) Λ n).sdiff (hK i hi).2.isClosed
    rw [← Target.energyMeasure_apply _ _ ho.measurableSet,
      (T n).energyMeasure_comp_affine hS.isFamily (h.mem n) (h.isEndDisc n).isCurve
        (h.unit_pos n i hi) (h.factor_pos n i hi) ho]
    refine le_trans (measure_mono ?_) (hn.2 i hi)
    refine fun z hz => ⟨?_, hz.2⟩
    have ht := h.unit_pos n i hi
    have h1 := hz.1.1
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_div_left_comm,
      Real.sqrt_div_self, ← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.2 ht)] at h1
  tendsto z hz := (h.conv_lower i hi).tendsto_at hz

/-- The discs converge to the building at all points. -/
theorem tendstoStar [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    {q' : ℕ → κ₁ → ℝ} (hq : ∀ i ∈ A, ∀ n, q' n i = q n i)
    (hq' : ∀ j, f j ∉ A → ∀ n, q' n (f j) = a n j) :
    TendstoStar f A a u b w b' w' q' t s fun n => A.indicator fun i => √(t n i) where
  pos n i hi := ⟨h.unit_pos n i hi, h.factor_pos n i hi, by simpa [hi] using h.unit_pos n i hi⟩
  tendsto_radius i hi := by
    simp only [indicator_of_mem hi, Real.sqrt_div_self]
    have h1 := (h.tendsto_unit i hi).sqrt
    rw [Real.sqrt_zero] at h1
    exact ⟨h1, (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n =>
      Real.sqrt_pos.2 (h.unit_pos n i hi)⟩).inv_tendsto_nhdsGT_zero⟩
  existsUnique := h.existsUnique
  free j hj n := ⟨hq' j hj n, indicator_of_notMem hj _⟩
  top := ((h.isLevel_top hS hq hq').tendstoDisc hS).mono fun n z hz =>
    ⟨hz.1, by simp, hz.2⟩
  lower i hi := by
    simp only [hq i hi, indicator_of_mem hi]
    refine ((h.isLevel_lower hS hi).tendstoDisc hS).mono fun n z hz => ⟨hz.1, ?_, fun j =>
      ⟨(affine_ne_iff (h.unit_pos n i hi)).1 (hz.2.2 j j.2), norm_nonneg _⟩⟩
    refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 (h.unit_pos n i hi))
    rw [← mul_assoc, Real.mul_self_sqrt (h.unit_pos n i hi).le, mul_one]
    exact hz.2.1

end IsTwoLevel

/-- **Convergence to a building.**  Discs that converge on compact sets to the discs of a building,
and have the ends of the building, converge to it at all points. -/
theorem IsSetting.exists_tendstoStar (h : IsSetting 𝒯 L R V) {κ₁ : Type*} [Finite κ] [Finite κ₁]
    {f : κ → κ₁} {A : Set κ₁} {e : κ → ι} {e₁ : κ₁ → ι} {a : ℕ → κ → ℝ} {b : κ₁ → ℝ} {b' : κ → ℝ}
    {w' : κ₁ → ℂ → Phase} {T'' : κ₁ → Target} {q t s : ℕ → κ₁ → ℝ}
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (hw : T' ∈ 𝒯 ∧ IsEndDisc T' L R V b c e₁ w) (hT : TendstoTarget T T')
    (hw' : ∀ i ∈ A, T'' i ∈ 𝒯 ∧
      IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    (hT' : ∀ i ∈ A, TendstoTarget (fun n => (T n).scale (s n i)⁻¹) (T'' i))
    (hfree : ∀ i ∉ A, ∃! j, f j = i) (he : ∀ j, f j ∉ A → e j = e₁ (f j))
    (hord : ∀ n j k, (b (f j) < b (f k) ∨ f j = f k ∧ b' j < b' k) → a n j < a n k)
    (hconv : TendstoLocallyUniformlyOn u w atTop {z | 0 < z.im})
    (hpos : ∀ n, ∀ i ∈ A, 0 < t n i ∧ 0 < s n i)
    (hq : ∀ i ∈ A, Tendsto (fun n => q n i) atTop (𝓝 (b i)))
    (ht : ∀ i ∈ A, Tendsto (fun n => t n i) atTop (𝓝 0))
    (hconv' : ∀ i ∈ A, TendstoLocallyUniformlyOn
      (fun n z => scaleFibre (s n i) (u n (q n i + t n i * z))) (w' i) atTop {z | 0 < z.im}) :
    ∃ q' r : ℕ → κ₁ → ℝ, (∀ i ∈ A, ∀ n, q' n i = q n i) ∧
      TendstoStar f A a u b w b' w' q' t s r := by
  have h1 : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s :=
    ⟨fun n => (hu n).1, fun n => (hu n).2, hw.1, hw.2, hT, fun i hi => (hw' i hi).1,
      fun i hi => (hw' i hi).2, hT', hfree, he, hord, hconv, fun n i hi => (hpos n i hi).1,
      fun n i hi => (hpos n i hi).2, hq, ht, hconv'⟩
  obtain ⟨q', hq, hq'⟩ := h1.exists_place
  exact ⟨q', _, hq, h1.tendstoStar h hq hq'⟩

/-- **Convergence at all points.**  Discs with given cylinders at their ends that converge on
compact sets of the open half plane to such a disc converge to it at all points. -/
theorem IsSetting.tendstoDisc (h : IsSetting 𝒯 L R V) [Finite κ] {e : κ → ι} {a : ℕ → κ → ℝ}
    {b : κ → ℝ} (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (hw : T' ∈ 𝒯 ∧ IsEndDisc T' L R V b c e w) (hT : TendstoTarget T T')
    (hord : ∀ n i j, b i < b j → a n i < a n j)
    (hconv : TendstoLocallyUniformlyOn u w atTop {z | 0 < z.im}) :
    TendstoDisc (fun n => {z | z ∈ upperHalf ∧ ∀ i, z ≠ a n i}) a u b w := by
  obtain ⟨q, r, -, h1⟩ := h.exists_tendstoStar (f := id) (A := ∅) (b' := b) (w' := fun _ => w)
    (T'' := fun _ => T') (q := a) (t := a) (s := a) hu hw hT (by simp) (by simp) (by simp) (by simp)
    (fun n i j hij => hord n i j (hij.elim id And.right)) hconv (by simp) (by simp) (by simp)
    (by simp)
  obtain rfl : q = a := funext₂ fun n i => (h1.free i (notMem_empty _) n).1
  exact h1.top.mono fun n z hz => ⟨hz.1, fun i =>
    ⟨hz.2 i, ((h1.free i (notMem_empty _) n).2.trans_le (norm_nonneg _))⟩⟩

end KnotContact.Compactness
