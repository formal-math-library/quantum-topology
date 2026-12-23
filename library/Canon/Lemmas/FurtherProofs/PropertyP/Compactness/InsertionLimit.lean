/-
Approximate solutions with insertions converge, or they lose charge.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.BubbleCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChargeLoss
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OffBubbles
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ValueFamily

/-!
# Limits of approximate solutions with insertions

A sequence of approximate solutions of the perturbed equation of anti-self-duality, together with
points at which the conditions of insertions hold, has a convergent subsequence modulo gauge
transformations, or it has a limit of smaller charge.  Then some of the conditions may be lost, but
not more than charge.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsFamily.value_eq_zero`: conditions pass to the limit.
* `FurtherProofs.PropertyP.HasQuietEnds.exists_isClose_or_charge_add_lt`: **compactness**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A subsequence along which a sequence tends to its limit along a finer filter, and along which
properties hold which hold eventually along this filter. -/
theorem exists_strictMono_tendsto {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {x : ℕ → X} {a : X} (hx : Tendsto x l (𝓝 a))
    {p : ℕ → ℕ → Prop} (hp : ∀ k, ∀ᶠ n in l, p k n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 a) ∧ ∀ k, p k (ψ k) := by
  obtain ⟨U, hU⟩ := (𝓝 a).exists_antitone_basis
  obtain ⟨ψ, hψ, h⟩ := extraction_forall_of_frequently (P := fun k n => x n ∈ U k ∧ p k n)
    fun k => ((hx.eventually_mem (hU.mem k)).and (hp k)).frequently.filter_mono hl
  exact ⟨ψ, hψ, hU.tendsto fun k => (h k).1, fun k => (h k).2⟩

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ Φ} {m : ℕ} {F : ι → κ → Set M} {W : Λ → ι → κ → M → ℝ}
  {φ : Λ → ι → M → Φ}

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- Finitely many sets which an invariant finite set meets are fewer than its points, if every point
has translates in few of them. -/
theorem IsTwist.card_lt_ncard [Finite G] (ht : IsTwist e q) {S : Set M} (hS : S.Finite)
    (hne : S.Nonempty) (hSG : ∀ (g : G), ∀ x ∈ S, g • x ∈ S) {ι : Type*} [Finite ι] {R : ι → Set M}
    (hR : ∀ x, {i | ∃ g : G, g • x ∈ R i}.ncard < Nat.card G) {J : Finset ι}
    (hJ : ∀ i ∈ J, ∃ x ∈ S, x ∈ R i) : J.card < S.ncard := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite ι
  rw [ncard_eq_toFinset_card S hS]
  have h1 := Finset.card_mul_le_card_mul (s := J) (t := hS.toFinset) (m := Nat.card G)
    (n := Nat.card G - 1) (fun i x => ∃ g : G, g • x ∈ R i) (fun i hi => ?_) fun x _ => ?_
  · have h2 : 0 < hS.toFinset.card := Finset.card_pos.2 (by simpa using hne)
    have h3 : 0 < Nat.card G := Nat.card_pos
    by_contra! h4
    have h5 := (Nat.mul_le_mul_right (Nat.card G) h4).trans h1
    exact absurd (Nat.le_of_mul_le_mul_left h5 h2) (by omega)
  · obtain ⟨x, hxS, hx⟩ := hJ i hi
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective
      (f := fun g : G => g • x) Finset.univ fun g g' hg => ?_]
    · refine Finset.card_le_card fun y hy => ?_
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.2 ⟨hS.mem_toFinset.2 (hSG g x hxS), g⁻¹, by simpa using hx⟩
    · have h2 : (g'⁻¹ * g) • x = x := by
        rw [mul_smul, inv_smul_eq_iff]
        exact hg
      exact (inv_mul_eq_one.1 (ht.eq_one_of_smul_eq _ _ h2)).symm
  · refine le_trans ?_ (Nat.le_sub_one_of_lt (hR x))
    rw [← ncard_coe_finset]
    exact ncard_le_ncard fun i hi => (Finset.mem_filter.1 hi).2

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A bounded perturbation which vanishes off a set of finite volume is small far out. -/
theorem Perturbation.exists_forall_eLpNorm_restrict_le (P : Perturbation (I := I) e q)
    (hP : frameVolume e P.support ≠ ⊤) (hτ : Measurable τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ A, IsConnection I q A → eLpNorm (selfDualForm (P.toFun A)) 2
      ((frameVolume e).restrict {x | c ≤ τ x}) ≤ ENNReal.ofReal δ := by
  set μ := frameVolume e
  set b : ℝ := P.bound + 1
  have hb : 0 < b := by positivity
  obtain ⟨c, hc⟩ := exists_measure_inter_lt (measurableSet_toMeasurable μ P.support)
    ((measure_toMeasurable _).trans_ne hP) hτ (ENNReal.ofReal_pos.2 (show 0 < (δ / b) ^ 2 by
      positivity))
  refine ⟨c, fun A hA => ?_⟩
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_le measurable_const hτ)]
  refine (eLpNorm_mono_real (g := (toMeasurable μ P.support ∩ {x | c ≤ τ x}).indicator fun _ => b)
    fun x => ?_).trans ((eLpNorm_indicator_const_le b 2).trans ?_)
  · by_cases hx : x ∈ {x | c ≤ τ x}
    · rw [indicator_of_mem hx]
      by_cases hxP : x ∈ P.support
      · rw [indicator_of_mem (mem_inter (subset_toMeasurable μ _ hxP) hx)]
        exact (P.norm_selfDualForm_le hA x).trans (le_add_of_nonneg_right zero_le_one)
      · refine le_of_eq_of_le ?_ (indicator_nonneg (fun _ _ => hb.le) x)
        rw [norm_eq_zero]
        ext i : 1
        exact Fin.cases rfl (fun i => P.eq_zero i hxP) i
    · rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => hb.le) x
  · have h1 := ENNReal.rpow_le_rpow hc.le (z := 1 / (2 : ℝ≥0∞).toReal) (by positivity)
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)] at h1
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [Real.enorm_of_nonneg hb.le, ← ENNReal.ofReal_mul hb.le, mul_div_cancel₀ _ hb.ne']

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Conditions pass to the limit** if the paths run where the connections converge. -/
theorem Insertions.IsFamily.value_eq_zero (hC : C.IsFamily m F W φ)
    (he : IsLocalFrameOn I E₄ ∞ e univ) {ν : Type*} {l : Filter ν} [l.NeBot]
    {A : ν → Fin 4 → M → ℍ[ℝ]} {B : Fin 4 → M → ℍ[ℝ]} {O : Set M} (h : ConvergesOn e q l A B O)
    (hO : IsOpen O) (hq : ∀ g, ‖q g‖ = 1) (hA : ∀ n, IsConnection I q (A n))
    (hB : IsConnection I q B) {s : ν → Λ} {t : Λ} (hs : Tendsto s l (𝓝 t)) {x : ν → ι → M}
    {x' : ι → M} {i : ι} (hx : Tendsto (fun n => x n i) l (𝓝 (x' i)))
    (hx' : ∀ k, x' i ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x' i) ∈ O)
    (h0 : ∀ n, (C.vary (W (s n)) (φ (s n))).value q (A n) (x n) i = 0) :
    (C.vary (W t) (φ t)).value q B x' i = 0 := by
  refine Prod.ext ?_ ?_
  · refine h.transportSum_eq_zero he hO hq hA hB hx (w := fun n => W (s n) i) (w₀ := W t i)
      (fun k => ?_) (fun k hk => ?_) ?_
    · exact ((((hC.isWeightFamily i).contMDiff k).continuous.tendsto (t, x' i)).comp
        (hs.prodMk_nhds hx))
    · have h1 : x' i ∈ F i k := by_contra fun h => hk ((hC.isWeightFamily i).eq_zero t k h)
      exact ⟨(hC.isWeightFamily i).subset_source k h1, hx' k h1⟩
    · exact tendsto_const_nhds.congr fun n => (congrArg Prod.fst (h0 n)).symm
  · refine tendsto_nhds_unique (((hC.contMDiff_place i).continuous.tendsto (t, x' i)).comp
      (hs.prodMk_nhds hx)) ?_
    exact tendsto_const_nhds.congr fun n => (congrArg Prod.snd (h0 n)).symm

/-- **Compactness with insertions.**  A sequence of approximate solutions with points has a
subsequence which converges modulo gauge transformations, or a limit of smaller charge at which some
of the conditions hold: fewer conditions are lost than charge, if the translates of a point lie in
few of the sets `T i` in which the paths run. -/
theorem HasQuietEnds.exists_isClose_or_charge_add_lt [Fintype G] [Finite ι]
    {P : Perturbation (I := I) e q} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} (hQ : HasQuietEnds he P τ 𝓑)
    (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) (hO : ∀ x : M, HasOuterExtension I q x)
    (hP : frameVolume e P.support ≠ ⊤) (hC : C.IsFamily m F W φ)
    {L T : ι → Set M} (hL : ∀ i, IsCompact (L i))
    (hT : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ T i)
    (hTG : ∀ x, {i | ∃ g : G, g • x ∈ T i}.ncard < Nat.card G)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) {A : ℕ → Fin 4 → M → ℍ[ℝ]} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hA : ∀ ε ∈ Ioc 0 ε₀, IsApproximateSolution he P τ ε l A) {R : ℝ}
    (hfar : ∀ᶠ n in l, ∀ x, R < τ x → ∀ i,
      selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0)
    {a : ℝ} (ha : ∀ᶠ n in l, charge he (A n) ≤ a) {s : ℕ → Λ} {t : Λ} (hs : Tendsto s l (𝓝 t))
    {J : Finset ι} {x : ℕ → ι → M} (hx : ∀ n, ∀ i ∈ J, x n i ∈ L i)
    (h0 : ∀ n, ∀ i ∈ J, (C.vary (W (s n)) (φ (s n))).value q (A n) (x n) i = 0) :
    ∃ (ψ : ℕ → ℕ) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]), StrictMono ψ ∧
      Tendsto (s ∘ ψ) atTop (𝓝 t) ∧ (∀ i ∈ J, Tendsto (fun n => x (ψ n) i) atTop (𝓝 (x' i))) ∧
      IsSolution he P B ∧ (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧
      (((∀ i ∈ J, (C.vary (W t) (φ t)).value q B x' i = 0) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
        g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n)) ∨
      ∃ J' ⊆ J, (∀ i ∈ J', (C.vary (W t) (φ t)).value q B x' i = 0) ∧
        charge he B + J.card < a + J'.card) := by
  classical
  have := Manifold.metrizableSpace I M
  -- the points converge
  obtain ⟨x', hxlim, hx'⟩ : ∃ x' : ι → M, (∀ i ∈ J, Tendsto (fun n => x n i) l (𝓝 (x' i))) ∧
      ∀ i ∈ J, x' i ∈ L i := by
    have h1 : ∀ i, ∃ y, i ∈ J → y ∈ L i ∧ Tendsto (fun n => x n i) l (𝓝 y) := fun i => by
      by_cases hi : i ∈ J
      · obtain ⟨y, hy, h⟩ := (hL i).ultrafilter_le_nhds (l.map fun n => x n i)
          (tendsto_principal (f := fun n => x n i).2 (.of_forall fun n => hx n i hi))
        exact ⟨y, fun _ => ⟨hy, h⟩⟩
      · exact ⟨x 0 i, fun h => absurd h hi⟩
    choose x' h1 using h1
    exact ⟨x', fun i hi => (h1 i hi).2, fun i hi => (h1 i hi).1⟩
  have hlim : Tendsto (fun n => (s n, fun i : J => x n i)) l (𝓝 (t, fun i : J => x' i)) :=
    hs.prodMk_nhds (tendsto_pi_nhds.2 fun i => hxlim i i.2)
  have hval : ∀ {B : Fin 4 → M → ℍ[ℝ]} {O : Set M} {i}, i ∈ J → IsConnection I q B →
      ConvergesOn e q l A B O → IsOpen O →
      (∀ k, x' i ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x' i) ∈ O) →
      (C.vary (W t) (φ t)).value q B x' i = 0 := fun {B O i} hi hB h hO h' =>
    hC.value_eq_zero he h hO ht.norm_eq_one (hA ε₀ ⟨hε₀, le_rfl⟩).isConnection hB hs (hxlim i hi) h'
      fun n => h0 n i hi
  have hsub : ∀ {p : ℕ → ℕ → Prop}, (∀ k, ∀ᶠ n in l, p k n) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (s ∘ ψ) atTop (𝓝 t) ∧ (∀ i ∈ J, Tendsto (fun n => x (ψ n) i) atTop (𝓝 (x' i))) ∧
      ∀ k, p k (ψ k) := fun {p} hp => by
    obtain ⟨ψ, hψ, h, h'⟩ := exists_strictMono_tendsto hl hlim hp
    exact ⟨ψ, hψ, (continuous_fst.tendsto _).comp h, fun i hi =>
      tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h) ⟨i, hi⟩, h'⟩
  obtain ⟨ε₁, hε₁, h⟩ := hQ.exists_isClose_or_isBubbleLimit ht hχ hτ hτG hN₀ hC₁ hO
  obtain ⟨ε₂, hε₂, hbub⟩ := exists_charge_add_ncard_le_of_eventually (q := q) he
  obtain ⟨ε, hε, hε'⟩ : ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ 1 / 4 :=
    ⟨min (min ε₀ ε₁) (min ε₂ (1 / 4)), by positivity, by simp⟩
  have happ := hA ε ⟨hε, hε'.1⟩
  obtain ⟨hsmall, B, hB, hBR, hBg, hBc⟩ | ⟨S, B, hB, hloss⟩ := h ε ⟨hε, hε'.2.1⟩ happ ⟨R, hfar⟩
  · have hBc' : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ᶠ n in (l : Filter ℕ), ∃ g ∈ gaugeGroup I q,
        IsClose e K (gaugeTransform e g (A n)) B ε := fun ε hε => (hBc ε hε).imp fun K h => h.2
    have hconv := happ.convergesOn_univ ht hχ hτ hN₀ hC₁ hfar hsmall hB hBR hBg hBc'
    obtain ⟨ψ, hψ, h1, h2, h3⟩ := hsub (p := fun k n => ∃ g ∈ gaugeGroup I q, ∃ K,
      IsClose e K (gaugeTransform e g (A n)) B (2⁻¹ ^ k)) fun k => by
        obtain ⟨K, hK⟩ := hBc' (2⁻¹ ^ k) (ENNReal.pow_pos (by simp) k)
        exact hK.mono fun n ⟨g, hg, h⟩ => ⟨g, hg, K, h⟩
    choose g hg hgB using h3
    exact ⟨ψ, x', B, hψ, h1, h2, hB, hBR, .inl ⟨fun i hi => hval hi hB.isConnection hconv
      isOpen_univ fun _ _ _ _ => mem_univ _, g, fun n => ⟨hg n, hgB n⟩⟩⟩
  · obtain ⟨ψ, hψ, h1, h2, -⟩ := hsub (p := fun _ _ => True) fun _ => .of_forall fun _ => trivial
    set J' : Finset ι := {i ∈ J | ∀ k, x' i ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1,
      (C.path i k).point (s, x' i) ∉ S} with hJ
    have hJJ : J' ⊆ J := Finset.filter_subset _ _
    refine ⟨ψ, x', B, hψ, h1, h2, hB.isSolution, hB.exists_norm_le, .inr ⟨J', hJJ,
      fun i hi => hval (hJJ hi) hB.isSolution.isConnection (hB.convergesOn hε happ ht hχ hτ
        hN₀ hC₁) hB.finite.isClosed.isOpen_compl (Finset.mem_filter.1 hi).2, ?_⟩⟩
    have hJc : (J.card : ℝ) = J'.card + (J \ J').card := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hJJ).symm.trans (add_comm _ _)
    rw [hJc]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · obtain ⟨n, hn, hna⟩ := ((hB.charge_add_le happ ht hτ ⟨hε, hε'.2.2.2⟩ hP ⟨R, hfar⟩
        hloss).and ha).exists
      have h1 : 0 < ε / (8 * Real.pi ^ 2) := div_pos hε (by positivity)
      have h2 : J \ J' = ∅ := by simp [hJ]
      rw [h2, Finset.card_empty, Nat.cast_zero, add_zero]
      linarith
    · have h1 := ht.card_lt_ncard hB.finite hS (fun g x => hB.smul_mem hε happ.isConnection ht g)
        hTG (J := J \ J') fun i hi => by
          simp only [hJ, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall, not_not] at hi
          obtain ⟨k, hk, s, hs, hS⟩ := hi.2 hi.1
          exact ⟨_, hS, hT i k _ (hx' i hi.1) hk s hs⟩
      have h2 := hbub ε ⟨hε, hε'.2.2.1⟩ ht hτ happ hB (fun x _ => hO x) (fun δ hδ => ?_) ha
      · have h3 : ((J \ J').card : ℝ) + 1 ≤ S.ncard := by exact_mod_cast h1
        linarith
      · obtain ⟨c, hc⟩ := P.exists_forall_eLpNorm_restrict_le hP
          hτ.contMDiff.continuous.measurable hδ
        refine ⟨max c (R + 1), hfar.mono fun n hn => le_trans (le_of_eq (eLpNorm_congr_norm_ae
          (ae_restrict_of_forall_mem (measurableSet_le measurable_const
            hτ.contMDiff.continuous.measurable) fun x hx => ?_))) ((eLpNorm_mono_measure _
              (Measure.restrict_mono (fun x (hx : max c (R + 1) ≤ τ x) =>
                (le_max_left _ _).trans hx) le_rfl)).trans (hc _ (happ.isConnection n)))⟩
        have h4 : R < τ x := (lt_add_one R).trans_le ((le_max_right c _).trans hx)
        rw [← norm_neg]
        congr 1
        ext i : 1
        exact Fin.cases neg_zero (fun i => neg_eq_of_add_eq_zero_right (hn x h4 i)) i

end FurtherProofs.PropertyP
