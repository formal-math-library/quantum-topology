/-
Sequences of approximate solutions with insertions on a half of a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InsertionLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSolutions

/-!
# Limits with insertions on a half of a long neck

Approximate solutions on a half of a long neck, with points at which the conditions of insertions
hold, have a subsequence which converges modulo gauge transformations, or a limit of smaller index.
Then some of the conditions may be lost, but less than the index allows.

## Main result

* `FurtherProofs.PropertyP.IsQuietHalf.exists_isClose_or_add_lt`: **compactness on a half**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {κ : Type*}
  {P : Perturbation (I := I) e q} {s τ τ₁ : M → ℝ} {S : SliceTerm hf q}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {ι κ' Φ : Type*} [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ} {n₀ : ℕ} {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ}
  {φ : Λ → ι → M → Φ}

/-- **Compactness on a half.**  A sequence of approximate solutions with points has a subsequence
which converges modulo gauge transformations, or a limit at which some of the conditions hold, with
an index which is smaller by more than the conditions which are lost. -/
theorem IsQuietHalf.exists_isClose_or_add_lt [Finite ι] (hH : IsQuietHalf he P τ₁ s τ S x R j)
    {m : κ → ℝ} (hS : S.IsSteep x m) (hC : C.IsFamily n₀ F W φ) {L T : ι → Set M}
    (hL : ∀ i, IsCompact (L i))
    (hT : ∀ i k, ∀ y ∈ L i, y ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, y) ∈ T i)
    (hTG : ∀ y, {i | ∃ g : G, g • y ∈ T i}.ncard < Nat.card G)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) {A : ℕ → Fin 4 → M → ℍ[ℝ]}
    (happ : ∀ ε, 0 ≤ ε → IsApproximateSolution he P τ ε l A) {t₀ : ℝ}
    (h0 : ∀ᶠ n in l, ∀ y, t₀ < τ y → ∀ i, selfDualCurvature he (A n) i y + P.toFun (A n) i y = 0)
    (hA : ∀ n, Integrable (energyDensity he (A n)) (frameVolume e)) {k₁ : κ}
    (hk₁ : ∀ᶠ n in l, IsAsymptotic q hf R j (A n) (x k₁)) {a : ℝ}
    (ha : ∀ᶠ n in l, charge he (A n) ≤ a) {u : ℕ → Λ} {v : Λ} (hu : Tendsto u l (𝓝 v))
    {K : Finset ι} {y : ℕ → ι → M} (hy : ∀ n, ∀ i ∈ K, y n i ∈ L i)
    (hval : ∀ n, ∀ i ∈ K, (C.vary (W (u n)) (φ (u n))).value q (A n) (y n) i = 0) :
    ∃ (ψ : ℕ → ℕ) (y' : ι → M) (B : Fin 4 → M → ℍ[ℝ]) (k : κ), StrictMono ψ ∧
      Tendsto (u ∘ ψ) atTop (𝓝 v) ∧ (∀ i ∈ K, Tendsto (fun n => y (ψ n) i) atTop (𝓝 (y' i))) ∧
      IsSolution he P B ∧ (∃ b : ℝ, ∀ i y, ‖B i y‖ ≤ b) ∧ IsAsymptotic q hf R j B (x k) ∧
      (((∀ i ∈ K, (C.vary (W v) (φ v)).value q B y' i = 0) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
        g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n)) ∨
      ∃ K' ⊆ K, (∀ i ∈ K', (C.vary (W v) (φ v)).value q B y' i = 0) ∧
        2 * charge he B + m k + 2 * K.card < 2 * a + m k₁ + 2 * K'.card) := by
  classical
  have := Manifold.metrizableSpace I M
  have ht := hH.isTwist
  have hsc := hH.isNeckTimeFunction.contMDiff.continuous
  have hAc := (happ 0 le_rfl).isConnection
  obtain ⟨C₀, hC₀⟩ := (happ 0 le_rfl).exists_energy_le
  -- late times
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  have hb : ∀ n : ℕ, ∃ b : ℝ, n ≤ b ∧ (IsAsymptotic q hf R j (A n) (x k₁) →
      IsNearSlice q hf (productForm R j (A n)) (x k₁) b (1 / ((n : ℝ) + 1))) ∧
      ∀ c ≥ b - 1, ∫ y in {y | c < s y}, energyDensity he (A n) y ∂frameVolume e ≤
        1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨b₂, h2⟩ := exists_setIntegral_energyDensity_le (hA n) hsc.measurable (hε n)
    by_cases hn : IsAsymptotic q hf R j (A n) (x k₁)
    · obtain ⟨b₁, hb₁, h1⟩ := hn _ (hε n)
      exact ⟨max n (max b₁ (b₂ + 1)), le_max_left _ _,
        fun _ => h1 _ ((le_max_left _ _).trans (le_max_right _ _)), fun c hc => h2 c
          (by linarith [(le_max_right b₁ (b₂ + 1)).trans (le_max_right (n : ℝ) _)])⟩
    · exact ⟨max n (b₂ + 1), le_max_left _ _, fun h => absurd h hn, fun c hc => h2 c
        (by linarith [le_max_right (n : ℝ) (b₂ + 1)])⟩
  choose b hbn hbk hbE using hb
  have hbt : Tendsto b l atTop :=
    (tendsto_atTop_mono hbn tendsto_natCast_atTop_atTop).mono_left hl
  obtain ⟨Z, B, k, hZ, hZG, hB, hBK, hBk, hconv, hE, hcharge⟩ := hH.exists_isHalfLimit hS hAc
    (fun ε hε => ⟨A, happ ε hε, fun t => .of_forall fun n y _ i => rfl⟩) (r := fun n => b n + 1)
    ⟨C₀, hC₀.mono fun n hn => (setLIntegral_le_lintegral _ _).trans hn⟩ (t₀ := t₀)
    (h0.mono fun n hn y hy _ => hn y hy) hbt (.of_forall fun n => lt_add_one (b n)) (k₁ := k₁)
    fun ε hε => by
      filter_upwards [hk₁, hlim.eventually (ge_mem_nhds hε)] with n hn hn'
      exact (hbk n hn).mono hn'
  -- the points converge
  obtain ⟨y', hylim, hy'⟩ : ∃ y' : ι → M, (∀ i ∈ K, Tendsto (fun n => y n i) l (𝓝 (y' i))) ∧
      ∀ i ∈ K, y' i ∈ L i := by
    have h1 : ∀ i, ∃ z, i ∈ K → z ∈ L i ∧ Tendsto (fun n => y n i) l (𝓝 z) := fun i => by
      by_cases hi : i ∈ K
      · obtain ⟨z, hz, h⟩ := (hL i).ultrafilter_le_nhds (l.map fun n => y n i)
          (tendsto_principal (f := fun n => y n i).2 (.of_forall fun n => hy n i hi))
        exact ⟨z, fun _ => ⟨hz, h⟩⟩
      · exact ⟨y 0 i, fun h => absurd h hi⟩
    choose y' h1 using h1
    exact ⟨y', fun i hi => (h1 i hi).2, fun i hi => (h1 i hi).1⟩
  have hsub : ∀ {p : ℕ → ℕ → Prop}, (∀ k, ∀ᶠ n in l, p k n) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (u ∘ ψ) atTop (𝓝 v) ∧ (∀ i ∈ K, Tendsto (fun n => y (ψ n) i) atTop (𝓝 (y' i))) ∧
      ∀ k, p k (ψ k) := fun {p} hp => by
    obtain ⟨ψ, hψ, h, h'⟩ := exists_strictMono_tendsto hl
      (hu.prodMk_nhds (tendsto_pi_nhds.2 fun i : K => hylim i i.2)) hp
    exact ⟨ψ, hψ, (continuous_fst.tendsto _).comp h, fun i hi =>
      tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h) ⟨i, hi⟩, h'⟩
  -- the conditions which are not lost
  set K' : Finset ι := {i ∈ K | ∀ k, y' i ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1,
    (C.path i k).point (s, y' i) ∉ Z} with hK'
  have hKK : K' ⊆ K := Finset.filter_subset _ _
  have hval' : ∀ i ∈ K', (C.vary (W v) (φ v)).value q B y' i = 0 := fun i hi =>
    hC.value_eq_zero he hconv hZ.isClosed.isOpen_compl ht.norm_eq_one hAc hB.isConnection hu
      (hylim i (hKK hi)) (Finset.mem_filter.1 hi).2 fun n => hval n i (hKK hi)
  have hcard : (K.card : ℝ) = K'.card + (K \ K').card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hKK).symm.trans (add_comm _ _)
  have hempty : Z = ∅ → K' = K := fun h => by simp [hK', h]
  have hlost : Z.Nonempty → ((K \ K').card : ℝ) + 1 ≤ Z.ncard := fun h => by
    have h1 := ht.card_lt_ncard hZ h hZG hTG (J := K \ K') fun i hi => by
      simp only [hK', Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall, not_not] at hi
      obtain ⟨k, hk, s, hs, hS⟩ := hi.2 hi.1
      exact ⟨_, hS, hT i k _ (hy' i hi.1) hk s hs⟩
    exact_mod_cast h1
  -- the charge before the late times
  have hup : ∀ δ > 0, ∀ᶠ n in l, chargeBefore he s (A n) (b n) ≤ a + δ := fun δ hδ => by
    filter_upwards [ha, hlim.eventually (ge_mem_nhds hδ)] with n han hn
    have hic : Integrable (chargeDensity he (A n)) (frameVolume e) :=
      (hA n).mono' (hAc n).continuous_chargeDensity.aestronglyMeasurable
        (.of_forall fun y => abs_chargeDensity_le he (A n) y)
    have h1 := integral_add_compl (μ := frameVolume e)
      (measurableSet_le hsc.measurable (measurable_const (a := b n))) hic
    have h2 : {y | s y ≤ b n}ᶜ = {y | b n < s y} := by
      ext y
      simp
    have h3 : -∫ y in {y | b n < s y}, chargeDensity he (A n) y ∂frameVolume e ≤ δ := by
      rw [← integral_neg]
      refine (setIntegral_mono hic.neg.integrableOn (hA n).integrableOn fun y => ?_).trans
        ((hbE n _ (sub_le_self _ zero_le_one)).trans hn)
      exact (neg_le_abs _).trans (abs_chargeDensity_le he _ y)
    have h5 : (2 * Real.pi ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 * Real.pi ^ 2)⁻¹)
    have h7 := mul_le_mul_of_nonneg_right h5 hδ.le
    have h8 : charge he (A n) ≤ a := han
    rw [charge, ← h1, mul_add, h2] at h8
    rw [chargeBefore]
    linarith
  by_cases hns : 2 * charge he B + m k + 2 * K.card < 2 * a + m k₁ + 2 * K'.card
  · obtain ⟨ψ, hψ, h1, h2, -⟩ := hsub (p := fun _ _ => True) fun _ => .of_forall fun _ => trivial
    exact ⟨ψ, y', B, k, hψ, h1, h2, hB, hBK, hBk, .inr ⟨K', hKK, hval', hns⟩⟩
  -- nothing is lost
  have key : ∀ δ ∈ Ioc 0 (1 / 8 : ℝ), ∃ c₁ > 0, ∀ c ≥ c₁, ∀ᶠ n in l, Z = ∅ ∧
      ∫⁻ y in {y | c ≤ τ₁ y}, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
        ENNReal.ofReal (4 * Real.pi ^ 2 * (3 * δ)) ∧
      ∫⁻ y in s ⁻¹' Ioc c (b n), ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
        ENNReal.ofReal δ := fun δ hδ => by
    obtain ⟨c₁, hc₁, H⟩ := hcharge δ hδ.1
    refine ⟨c₁, hc₁, fun c hc => ?_⟩
    filter_upwards [H c hc, hup δ hδ.1] with n ⟨v, hv, hv1, hv2⟩ hn
    have hZK : ((K \ K').card : ℝ) ≤ Z.ncard := by
      rcases Z.eq_empty_or_nonempty with h | h
      · simp [hempty h]
      · linarith [hlost h]
    rcases hv2 with ⟨rfl, hv2, hv3⟩ | hv2
    · have h2 : Z = ∅ := by
        by_contra h
        linarith [(abs_le.1 hv2).1, hδ.2, hlost (nonempty_iff_ne_empty.2 h)]
      have h3 : ((K \ K').card : ℝ) = 0 := by simp [hempty h2]
      refine ⟨h2, hv1.trans (ENNReal.ofReal_le_ofReal ?_), hv3⟩
      have h4 : (Z.ncard : ℝ) = 0 := by simp [h2]
      gcongr
      linarith [(abs_le.1 hv2).1]
    · linarith [hδ.2]
  obtain ⟨c₁, -, H⟩ := key (1 / 8) ⟨by norm_num, le_rfl⟩
  obtain ⟨n, rfl, -⟩ := (H c₁ le_rfl).exists
  rw [hempty rfl] at hval'
  have hfar : ∀ δ > 0, ∃ t : ℝ, ∀ᶠ n in l, ∫⁻ y in {y | t < τ y},
      ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ := fun δ hδ => by
    set δ' := min (1 / 8) (δ / (12 * Real.pi ^ 2 + 2)) with hδ'
    have h0 : 0 < δ' := lt_min (by norm_num) (by positivity)
    have h1 : (12 * Real.pi ^ 2 + 2) * δ' ≤ δ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    obtain ⟨c₂, hc₂, H⟩ := key δ' ⟨h0, min_le_left _ _⟩
    refine ⟨max 1 c₂, ?_⟩
    filter_upwards [H (max 1 c₂) (le_max_right _ _), hlim.eventually (ge_mem_nhds h0)]
      with n ⟨_, hn1, hn2⟩ hn3
    refine (lintegral_mono_set (t := {y | max 1 c₂ ≤ τ₁ y} ∪ s ⁻¹' Ioc (max 1 c₂) (b n) ∪
      {y | b n - 1 < s y}) fun y hy => ?_).trans ((lintegral_union_le _ _ _).trans
        ((add_le_add ((lintegral_union_le _ _ _).trans (add_le_add hn1 hn2))
          (?_ : _ ≤ ENNReal.ofReal δ')).trans ?_))
    · rcases hH.isTimeUnion.pos_or_pos y ((le_max_left _ _).trans_lt hy) with h2 | h2
      · exact .inl (.inl ((le_of_lt hy).trans_eq (hH.isTimeUnion.left y h2)))
      · have h3 : max 1 c₂ < s y := lt_of_lt_of_eq hy (hH.isTimeUnion.right y h2)
        exact (le_or_gt (s y) (b n)).imp (fun h => .inr ⟨h3, h⟩) fun h => (sub_one_lt _).trans h
    · rw [← ofReal_integral_eq_lintegral_ofReal (hA n).integrableOn
        (.of_forall (energyDensity_nonneg he _))]
      exact ENNReal.ofReal_le_ofReal ((hbE n _ le_rfl).trans hn3)
    · rw [← ENNReal.ofReal_add (by positivity) h0.le, ← ENNReal.ofReal_add (by positivity) h0.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨-, hclose⟩ := hH.exists_isClose_of_convergesOn happ h0 (fun z => hE z (notMem_empty z))
    hfar hB.isConnection (by simpa using hconv)
  obtain ⟨ψ, hψ, h1, h2, h3⟩ := hsub (p := fun k n => ∃ g ∈ gaugeGroup I q, ∃ L,
    IsClose e L (gaugeTransform e g (A n)) B (2⁻¹ ^ k)) fun k => by
      obtain ⟨L, hL⟩ := hclose (2⁻¹ ^ k) (ENNReal.pow_pos (by simp) k)
      exact hL.mono fun n ⟨g, hg, h⟩ => ⟨g, hg, L, h⟩
  choose g hg hgB using h3
  exact ⟨ψ, y', B, k, hψ, h1, h2, hB, hBK, hBk, .inl ⟨hval', g, fun n => ⟨hg n, hgB n⟩⟩⟩

end FurtherProofs.PropertyP
