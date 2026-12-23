/-
The levels of a building of two levels overlap.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StarPoints

/-!
# The levels of a building overlap

When discs converge to a building of two levels, half circles separate the levels.  On both sides of
these the upper disc and a lower one are near translates of the same cylinder, and where they meet
the translates agree.  So the radii of the half circles may be changed by a bounded factor.

## Main results

* `KnotContact.Compactness.TendstoStar.eventually_relDist_le`: the discs are near each other there.
* `KnotContact.Compactness.TendstoStar.mul_radius`
-/

open Set Filter Topology Bornology

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ₁ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T' : Target}
  {T'' : κ₁ → Target} {f : κ → κ₁} {A : Set κ₁} {e : κ → ι} {e₁ : κ₁ → ι} {a : ℕ → κ → ℝ}
  {u : ℕ → ℂ → Phase} {b : κ₁ → ℝ} {w : ℂ → Phase} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase}
  {q t s r : ℕ → κ₁ → ℝ} {c : ι}

/-- The punctures of a disc are finitely many. -/
theorem IsEndDisc.finite {T : Target} {b : κ → ℝ} {e : κ → ι} (hw : IsEndDisc T L R V b c e w) :
    Finite κ := by
  obtain ⟨hb, Z, -, hZ, -⟩ := hw
  have := (hZ ▸ Z.finite_toSet : (range b).Finite).to_subtype
  exact Finite.of_injective_finite_range hb

/-- Relative distances add up nearly. -/
theorem exists_relDist_trans {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ {x y z : Phase}, y.2 ≠ 0 → z.2 ≠ 0 →
    relDist x y ≤ δ → relDist y z ≤ δ → relDist x z ≤ ε := by
  refine ⟨min (ε / 3) 1, by positivity, fun {x y z} hy hz h1 h2 => (relDist_le hy hz x).trans ?_⟩
  have h3 := mul_le_mul h1 (add_le_add_right (h2.trans (min_le_right _ _)) 1)
    (add_nonneg zero_le_one (relDist_nonneg y z)) (by positivity)
  linarith [min_le_left (ε / 3) 1]

/-- Near a half circle and outside of it the curves are near the upper disc. -/
theorem TendstoStar.exists_relDist_le [Finite κ₁] (h : TendstoStar f A a u b w b' w' q t s r)
    (hb : Function.Injective b) : ∃ d > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, ∀ z ∈ upperHalf, z ≠ q n i →
      r n i ≤ ‖z - q n i‖ → ‖z - q n i‖ ≤ d → relDist (u n z) (w (z - q n i + b i)) ≤ ε := by
  obtain ⟨d, hd, h1⟩ : ∃ d > 0, ∀ i j, i ≠ j → 2 * d < |b i - b j| := by
    have h2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * d < |b i - b j| :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact .of_forall fun d h => absurd hij h
        · have h3 : Tendsto (fun d : ℝ => 2 * d) (𝓝[>] 0) (𝓝 0) := by
            simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
          exact (h3.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 fun h => hij (hb h)))).mono
            fun d hd _ => hd
    obtain ⟨d, hd, hd'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨d, hd', hd⟩
  obtain ⟨t₀, ht₀, h2⟩ := h.top.near_point
  refine ⟨min d t₀, lt_min hd ht₀, fun ε hε => ?_⟩
  have h3 : ∀ᶠ n in atTop, ∀ i j, i ≠ j → 2 * d < |q n i - q n j| :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun n h => absurd hij h
      · exact ((((h.top.tendsto_point i).sub (h.top.tendsto_point j)).abs).eventually_const_lt
          (h1 i j hij)).mono fun n hn _ => hn
  filter_upwards [h2 ε hε, h3, eventually_all.2 fun j =>
    (h.tendsto_radius_zero j).eventually_lt_const hd] with n h2 h3 h4 i z hz hz' hr hd'
  refine h2 i z ⟨hz, fun j => ?_⟩ (hd'.trans (min_le_right _ _))
  obtain rfl | hij := eq_or_ne i j
  · exact ⟨hz', hr⟩
  have h5 : |q n i - q n j| ≤ ‖z - q n i‖ + ‖z - q n j‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, norm_sub_rev z]
    exact norm_sub_le_norm_sub_add_norm_sub _ z _
  have h6 : d < ‖z - q n j‖ := by linarith [h3 i j hij, hd'.trans (min_le_left _ _)]
  exact ⟨fun h0 => by simp [h0] at h6; linarith, (h4 j).le.trans h6.le⟩

/-- Near a half circle and inside of it the curves are near the lower disc. -/
theorem TendstoStar.eventually_relDist_lower_le (h : TendstoStar f A a u b w b' w' q t s r)
    {i : κ₁} (hi : i ∈ A) [Finite {j // f j = i}] {Λ : ℝ} (hΛ : 0 < Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ upperHalf, Λ * r n i ≤ ‖z - q n i‖ → ‖z - q n i‖ ≤ r n i →
      relDist (scaleFibre (s n i) (u n z)) (w' i ((z - q n i) / t n i)) ≤ ε := by
  have h1 := ((h.tendsto_radius i hi).2.const_mul_atTop hΛ)
  filter_upwards [(h.lower i hi).near 1 one_pos ε hε, eventually_all.2 fun j : {j // f j = i} =>
    h1.eventually_ge_atTop (1 + |b' j|), eventually_all.2 fun j : {j // f j = i} =>
      ((h.lower i hi).tendsto_point j).abs.eventually_lt_const (lt_one_add |b' j|)]
    with n h2 h3 h4 z hz hΛ' hr
  have ht := (h.pos n i hi).1
  have h5 : (q n i + t n i * ((z - q n i) / t n i) : ℂ) = z := by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne'), add_sub_cancel]
  have h6 : ‖((z - q n i) / t n i : ℂ)‖ = ‖z - q n i‖ / t n i := by
    rw [norm_div, Complex.norm_of_nonneg ht.le]
  have h7 : Λ * (r n i / t n i) ≤ ‖((z - q n i) / t n i : ℂ)‖ := by
    rw [h6, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hΛ' ht.le
  have h8 := h2 ((z - q n i) / t n i) ⟨?_, ?_, fun j hj h0 => ?_⟩ fun j => ?_
  · rwa [h5] at h8
  · rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
    exact div_nonneg (by simpa [upperHalf] using hz) ht.le
  · rwa [h6, mul_div_cancel₀ _ ht.ne']
  · rw [h5] at h0
    have h9 := (h3 ⟨j, hj⟩).trans h7
    rw [h0, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real] at h9
    exact (h4 ⟨j, hj⟩).not_ge h9
  · have h9 := norm_sub_norm_le ((z - q n i) / t n i : ℂ) (b' j)
    rw [Complex.norm_real, Real.norm_eq_abs] at h9
    linarith [h3 j]

/-- **The discs are near each other** on both sides of the half circles between them. -/
theorem TendstoStar.eventually_relDist_le (h : TendstoStar f A a u b w b' w' q t s r)
    (hV : IsSetting 𝒯 L R V) (hw : IsEndDisc T' L R V b c e₁ w) {i : κ₁} (hi : i ∈ A)
    (hw' : IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    {Λ : ℝ} (hΛ : 0 < Λ) (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf,
      Λ * r n i ≤ ‖z - q n i‖ → ‖z - q n i‖ ≤ M * r n i →
        (w (z - q n i + b i)).2 ≠ 0 ∧ (w' i ((z - q n i) / t n i)).2 ≠ 0 ∧
          relDist (scaleFibre (s n i) (w (z - q n i + b i))) (w' i ((z - q n i) / t n i)) ≤ ε ∧
          relDist (w' i ((z - q n i) / t n i)) (scaleFibre (s n i) (w (z - q n i + b i))) ≤ ε := by
  wlog hΛM : Λ ≤ 1 ∧ 1 ≤ M generalizing Λ M
  · refine (this (lt_min hΛ one_pos) (max M 1) ⟨min_le_right _ _, le_max_right _ _⟩).mono
      fun n hn z hz h1 h2 => hn z hz ?_ ?_
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (h.pos n i hi).2.2.le).trans h1
    · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos n i hi).2.2.le)
  have := hw.finite
  have := hw'.finite
  obtain ⟨κ, hκ⟩ := hV.map_mul (e₁ i)
  obtain ⟨s₁, hs₁, h1⟩ := hw.exists_end i
  obtain ⟨s₂, hs₂, h2⟩ := hw'.exists_top
  set σ : ℕ → ℝ := fun n => s₂ * (t n i)⁻¹ ^ κ
  have hσ (n : ℕ) : 0 < σ n := mul_pos hs₂ (Real.rpow_pos_of_pos (inv_pos.2 (h.pos n i hi).1) _)
  have hs (n : ℕ) : 0 < s n i := (h.pos n i hi).2.1
  set G : Filter (ℕ × ℂ) := comap Prod.fst atTop ⊓ 𝓟 {p | p.2 ∈ upperHalf ∧
    Λ * r p.1 i ≤ ‖p.2 - q p.1 i‖ ∧ ‖p.2 - q p.1 i‖ ≤ M * r p.1 i} with hG
  have hfst : Tendsto Prod.fst G atTop := tendsto_comap.mono_left inf_le_left
  have hmem : ∀ᶠ p : ℕ × ℂ in G, p.2 ∈ upperHalf ∧ Λ * r p.1 i ≤ ‖p.2 - q p.1 i‖ ∧
    ‖p.2 - q p.1 i‖ ≤ M * r p.1 i := eventually_inf_principal.2 (.of_forall fun _ => id)
  have hmem' : ∀ᶠ p : ℕ × ℂ in G, p.2 - q p.1 i ∈ upperHalf ∧ p.2 - q p.1 i ≠ 0 :=
    hmem.mono fun p hp => ⟨by simpa [upperHalf] using hp.1, norm_pos_iff.1
      ((mul_pos hΛ (h.pos p.1 i hi).2.2).trans_le hp.2.1)⟩
  have hζ : Tendsto (fun p : ℕ × ℂ => p.2 - q p.1 i) G (𝓝 0) :=
    squeeze_zero_norm' (hmem.mono fun p hp => hp.2.2)
      (by simpa using ((h.tendsto_radius i hi).1.comp hfst).const_mul M)
  have hV' : ∀ᶠ p : ℕ × ℂ in G, (V.map (e₁ i) (p.2 - q p.1 i)).2 ≠ 0 :=
    hmem'.mono fun p hp => hV.map_snd_ne_zero _ hp.1 hp.2
  have h3 : Tendsto (fun p : ℕ × ℂ => relDist (w (p.2 - q p.1 i + b i))
      (scaleFibre s₁ (V.map (e₁ i) (p.2 - q p.1 i)))) G (𝓝 0) := by
    refine (h1.comp (f := fun p : ℕ × ℂ => p.2 - q p.1 i + b i) (tendsto_nhdsWithin_iff.2
      ⟨by simpa using hζ.add_const (b i : ℂ), hmem'.mono fun p hp => ?_⟩)).congr fun p => by simp
    exact ⟨by simpa [upperHalf] using hp.1, by simpa using hp.2⟩
  have h4 : Tendsto (fun p : ℕ × ℂ => relDist (w' i ((p.2 - q p.1 i) / t p.1 i))
      (scaleFibre (σ p.1) (V.map (e₁ i) (p.2 - q p.1 i)))) G (𝓝 0) := by
    have h5 : Tendsto (fun p : ℕ × ℂ => (p.2 - q p.1 i) / t p.1 i) G (cobounded ℂ) := by
      refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ (hmem.mono fun p hp => ?_)
        (((h.tendsto_radius i hi).2.comp hfst).const_mul_atTop hΛ))
      beta_reduce
      rw [Function.comp_apply, norm_div, Complex.norm_of_nonneg (h.pos p.1 i hi).1.le,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hp.2.1 (h.pos p.1 i hi).1.le
    refine (h2.comp (tendsto_inf.2 ⟨h5, tendsto_principal.2 (hmem'.mono fun p hp => ?_)⟩)).congr'
      (hmem'.mono fun p hp => ?_)
    · rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
      exact div_nonneg hp.1 (h.pos p.1 i hi).1.le
    · beta_reduce
      rw [Function.comp_apply, ← scaleFibre_scaleFibre, ← hκ _ (inv_pos.2 (h.pos p.1 i hi).1) _
        hp.1 hp.2, Complex.ofReal_inv, ← div_eq_inv_mul]
  have h5 : Tendsto (fun p : ℕ × ℂ => relDist (scaleFibre (s p.1 i) (w (p.2 - q p.1 i + b i)))
      (scaleFibre (s p.1 i * s₁) (V.map (e₁ i) (p.2 - q p.1 i)))) G (𝓝 0) := h3.congr fun p => by
    rw [← scaleFibre_scaleFibre, relDist_scaleFibre (hs _)]
  have h6 (n : ℕ × ℂ) := mul_pos (hs n.1) hs₁
  -- where the curves are near both discs, the translates agree
  have h7 : Tendsto (fun n => |s n i * s₁ / σ n - 1|) atTop (𝓝 0) := by
    set z : ℕ → ℂ := fun n => q n i + r n i * Complex.I with hz
    have hnorm (n : ℕ) : ‖z n - q n i‖ = r n i := by simp [hz, abs_of_pos (h.pos n i hi).2.2]
    have hzu (n : ℕ) : z n ∈ upperHalf := by simpa [hz, upperHalf] using (h.pos n i hi).2.2.le
    have hzG : Tendsto (fun n => (n, z n)) atTop G := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
        tendsto_principal.2 (.of_forall fun n => ⟨hzu n, ?_⟩)⟩
      rw [hnorm]
      have := (h.pos n i hi).2.2.le
      exact ⟨mul_le_of_le_one_left this hΛM.1, le_mul_of_one_le_left this hΛM.2⟩
    obtain ⟨d, hd, h8⟩ := h.exists_relDist_le hw.1
    have h9 : Tendsto (fun n => relDist (scaleFibre (s n i) (u n (z n)))
        (scaleFibre (s n i) (w (z n - q n i + b i)))) atTop (𝓝 0) :=
      tendsto_relDist_zero fun ε hε => by
        filter_upwards [h8 ε hε, (h.tendsto_radius i hi).1.eventually_le_const hd] with n h9 h10
        rw [relDist_scaleFibre (hs n)]
        refine h9 i _ (hzu n) (fun h0 => ?_) (hnorm n).ge ((hnorm n).trans_le h10)
        exact (h.pos n i hi).2.2.ne' (by rw [← hnorm, h0, sub_self, norm_zero])
    have h10 : Tendsto (fun n => relDist (scaleFibre (s n i) (u n (z n)))
        (w' i ((z n - q n i) / t n i))) atTop (𝓝 0) := tendsto_relDist_zero fun ε hε => by
      filter_upwards [h.eventually_relDist_lower_le hi hΛ hε] with n h9
      refine h9 _ (hzu n) ?_ (hnorm n).le
      rw [hnorm]
      exact mul_le_of_le_one_left (h.pos n i hi).2.2.le hΛM.1
    have h11 := hzG.eventually (hV'.mono fun p hp => smul_ne_zero (h6 p).ne' hp)
    have h12 := hzG.eventually (hV'.mono fun p hp => smul_ne_zero (hσ p.1).ne' hp)
    have h13 := eventually_ne_zero_of_relDist h11 (h5.comp hzG)
    have h14 := eventually_ne_zero_of_relDist h12 (h4.comp hzG)
    refine (tendsto_relDist_trans h13 h12 (tendsto_relDist_symm h11 (h5.comp hzG))
      (tendsto_relDist_trans (eventually_ne_zero_of_relDist h13 h9) h12
        (tendsto_relDist_symm h13 h9) (tendsto_relDist_trans h14 h12 h10 (h4.comp hzG)))).congr'
      ((hzG.eventually hV').mono fun n hn => ?_)
    exact relDist_scaleFibre_self hn _ (hσ n)
  have h8 := hV'.mono fun p hp => smul_ne_zero (h6 p).ne' hp
  have h9 := hV'.mono fun p hp => smul_ne_zero (hσ p.1).ne' hp
  have h10 := eventually_ne_zero_of_relDist h8 h5
  have h11 := eventually_ne_zero_of_relDist h9 h4
  have h12 := tendsto_relDist_trans h8 h11 h5 (tendsto_relDist_trans h9 h11 ((h7.comp hfst).congr'
    (hV'.mono fun p hp => (relDist_scaleFibre_self hp _ (hσ p.1)).symm))
    (tendsto_relDist_symm h9 h4))
  have h13 := (h10.and h11).and ((h12.eventually_le_const hε).and
    ((tendsto_relDist_symm h11 h12).eventually_le_const hε))
  exact (eventually_comap.1 (eventually_inf_principal.1 h13)).mono fun n hn z hz h1 h2 => by
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hn (n, z) rfl ⟨hz, h1, h2⟩
    exact ⟨right_ne_zero_of_smul h3, h4, h5, h6⟩

/-- **The levels overlap.**  The radii of the half circles between them may be changed by a bounded
factor. -/
theorem TendstoStar.mul_radius [Finite κ₁] (h : TendstoStar f A a u b w b' w' q t s r)
    (hV : IsSetting 𝒯 L R V) (hw : IsEndDisc T' L R V b c e₁ w)
    (hw' : ∀ i ∈ A, IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j)
      (w' i)) {Λ : ℝ} (hΛ : 0 < Λ) :
    TendstoStar f A a u b w b' w' q t s fun n i => Λ * r n i where
  pos n i hi := ⟨(h.pos n i hi).1, (h.pos n i hi).2.1, mul_pos hΛ (h.pos n i hi).2.2⟩
  tendsto_radius i hi := ⟨by simpa using (h.tendsto_radius i hi).1.const_mul Λ, by
    simpa only [mul_div_assoc] using (h.tendsto_radius i hi).2.const_mul_atTop hΛ⟩
  existsUnique := h.existsUnique
  free j hj n := ⟨(h.free j hj n).1, by rw [(h.free j hj n).2, mul_zero]⟩
  top := by
    refine ⟨h.top.tendsto_point, fun t₀ ht₀ ε hε => ?_, ?_⟩
    · filter_upwards [h.top.near t₀ ht₀ ε hε, eventually_all.2 fun j =>
        (h.tendsto_radius_zero j).eventually_le_const (half_pos ht₀), eventually_all.2 fun j =>
        (h.top.tendsto_point j).eventually (Metric.ball_mem_nhds _ (half_pos ht₀))]
        with n h1 h2 h3 z hz hz'
      refine h1 z ⟨hz.1, fun j => ⟨(hz.2 j).1, (h2 j).trans ?_⟩⟩ hz'
      have h4 := norm_sub_le_norm_sub_add_norm_sub z (q n j) (b j)
      have h5 : ‖(q n j - b j : ℂ)‖ < t₀ / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact h3 j
      linarith [hz' j]
    · obtain ⟨d, hd, h1⟩ := h.exists_relDist_le hw.1
      refine ⟨d, hd, fun ε hε => eventually_all.2 fun i => ?_⟩
      by_cases hi : i ∈ A
      · have := (hw' i hi).finite
        obtain ⟨ε', hε', h2⟩ := exists_relDist_trans hε
        filter_upwards [h1 ε hε, h.eventually_relDist_le hV hw hi (hw' i hi) hΛ 1 hε',
          h.eventually_relDist_lower_le hi hΛ hε'] with n h3 h4 h5 z hz hz'
        by_cases hr : r n i ≤ ‖z - q n i‖
        · exact h3 i z hz.1 (hz.2 i).1 hr hz'
        · have hs := (h.pos n i hi).2.1
          obtain ⟨h6, h7, -, h8⟩ := h4 z hz.1 (hz.2 i).2
            ((not_le.1 hr).le.trans_eq (one_mul _).symm)
          rw [← relDist_scaleFibre hs]
          exact h2 h7 (smul_ne_zero hs.ne' h6) (h5 z hz.1 (hz.2 i).2 (not_le.1 hr).le) h8
      · obtain ⟨j, rfl, -⟩ := h.existsUnique i hi
        filter_upwards [h1 ε hε] with n h3 z hz hz'
        exact h3 _ z hz.1 (hz.2 _).1 ((h.free j hi n).2.trans_le (norm_nonneg _)) hz'
  lower i hi := by
    have := (hw' i hi).finite
    refine ⟨(h.lower i hi).tendsto_point, fun t₀ ht₀ ε hε => ?_, ?_⟩
    · obtain ⟨d, hd, h1⟩ := h.exists_relDist_le hw.1
      obtain ⟨ε', hε', h2⟩ := exists_relDist_trans hε
      have h3 : Tendsto (fun n => Λ * r n i) atTop (𝓝 0) := by
        simpa using (h.tendsto_radius i hi).1.const_mul Λ
      filter_upwards [(h.lower i hi).near t₀ ht₀ ε hε, h1 ε' hε', h3.eventually_le_const hd,
        h.eventually_relDist_le hV hw hi (hw' i hi) one_pos Λ hε'] with n h3 h4 h5 h6 z hz hz'
      obtain ⟨ht, hs, hr⟩ := h.pos n i hi
      by_cases hzr : t n i * ‖z‖ ≤ r n i
      · exact h3 z ⟨hz.1, hzr, hz.2.2⟩ hz'
      · have h7 : (q n i + t n i * z : ℂ) - q n i = t n i * z := add_sub_cancel_left _ _
        have h8 : ‖(q n i + t n i * z : ℂ) - q n i‖ = t n i * ‖z‖ := by
          rw [h7, norm_mul, Complex.norm_of_nonneg ht.le]
        have h9 : (q n i + t n i * z : ℂ) ∈ upperHalf := by
          simpa [upperHalf] using mul_nonneg ht.le hz.1
        have h10 := (not_le.1 hzr).le.trans_eq h8.symm
        obtain ⟨h11, h12, h13, -⟩ := h6 _ h9 ((one_mul _).trans_le h10) (h8.trans_le hz.2.1)
        have h14 := h4 i _ h9 (fun h0 => (hr.trans_le h10).ne' (by
          rw [h0, sub_self, norm_zero])) h10 (h8.trans_le (hz.2.1.trans h5))
        have h15 : ((q n i + t n i * z : ℂ) - q n i) / t n i = z := by
          rw [h7, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht.ne')]
        rw [h15] at h12 h13
        exact h2 (smul_ne_zero hs.ne' h11) h12 ((relDist_scaleFibre hs _ _).trans_le h14) h13
    · obtain ⟨t₀, ht₀, h1⟩ := (h.lower i hi).near_point
      refine ⟨t₀, ht₀, fun ε hε => ?_⟩
      filter_upwards [h1 ε hε, eventually_all.2 fun j : {j // f j = i} =>
        (h.tendsto_radius i hi).2.eventually_ge_atTop (t₀ + (1 + |b' j|)),
        eventually_all.2 fun j : {j // f j = i} =>
          ((h.lower i hi).tendsto_point j).abs.eventually_lt_const (lt_one_add |b' j|)]
        with n h1 h2 h3 j z hz hz'
      refine h1 j z ⟨hz.1, ?_, hz.2.2⟩ hz'
      rw [← le_div_iff₀' (h.pos n i hi).1]
      have h4 := norm_sub_norm_le z ((a n j - q n i) / t n i : ℝ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      linarith [h2 j, h3 j]

end KnotContact.Compactness

end
