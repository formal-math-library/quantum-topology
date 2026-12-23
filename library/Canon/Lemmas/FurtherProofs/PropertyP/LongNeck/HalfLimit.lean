/-
Solutions on longer and longer parts of a manifold with an infinite neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Bubbling
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietCut

/-!
# Solutions on growing parts of a half

A solution on a manifold with a long neck solves the equation on a part of each half, up to a time
which grows with the length of the neck.  Far out on the neck it is changed, at a place where it has
little energy.  The result is an approximate solution on the half, so that compactness applies.

## Main definitions

* `FurtherProofs.PropertyP.IsGrowingSolution he P s l r A`: the connections `A n` solve the
  equation before the times `r n`.

## Main results

* `FurtherProofs.PropertyP.exists_measure_window_le`: a window with little mass.
* `FurtherProofs.PropertyP.IsProductEnd.exists_gaugeTransform_eq_of_isCut`: connections which are
  cut off at a neck do not change before.
* `FurtherProofs.PropertyP.IsGrowingSolution.exists_isApproximateSolution`: compactness applies.
* `FurtherProofs.PropertyP.IsGrowingSolution.exists_isClose`: solutions which lose no energy
  converge on growing parts.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A window with little mass** among many windows before a time. -/
theorem exists_measure_window_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}
    (hs : Measurable s) {C ε : ℝ≥0∞} {r W : ℝ} (hW : 0 ≤ W) (hC : μ {x | s x < r} ≤ C) {m : ℕ}
    (hm : C < m * ε) :
    ∃ k < m, μ {x | r - (k + 1) * W < s x ∧ s x < r - k * W} ≤ ε := by
  by_contra! h
  have hS : ∀ k : ℕ, MeasurableSet {x | r - (k + 1) * W < s x ∧ s x < r - k * W} := fun k =>
    (measurableSet_lt measurable_const hs).inter (measurableSet_lt hs measurable_const)
  refine hm.not_ge ?_
  calc m * ε = ∑ k ∈ Finset.range m, ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range m, μ {x | r - (k + 1) * W < s x ∧ s x < r - k * W} :=
        Finset.sum_le_sum fun k hk => (h k (Finset.mem_range.1 hk)).le
    _ = μ (⋃ k ∈ Finset.range m, {x | r - (k + 1) * W < s x ∧ s x < r - k * W}) := by
        refine (measure_biUnion_finset (fun i _ k _ hik => ?_) fun k _ => hS k).symm
        refine disjoint_left.2 fun x hx hx' => ?_
        rcases hik.lt_or_gt with h1 | h1
        · have h2 : ((i : ℝ) + 1) * W ≤ k * W :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hW
          linarith [hx.1, hx'.2]
        · have h2 : ((k : ℝ) + 1) * W ≤ i * W :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hW
          linarith [hx.2, hx'.1]
    _ ≤ C := by
        refine (measure_mono (iUnion₂_subset fun k _ x hx => ?_)).trans hC
        have h1 : 0 ≤ (k : ℝ) * W := by positivity
        exact hx.2.trans_le (by linarith)

/-- **Slow convergence to zero**: a function of small numbers may grow slowly. -/
theorem exists_tendsto_zero_le {κ : Type*} {l : Filter κ} {L : κ → ℝ} (hL : Tendsto L l atTop)
    (T : ℝ≥0 → ℝ) :
    ∃ η : κ → ℝ≥0, (∀ n, 0 < η n) ∧ Tendsto η l (𝓝 0) ∧ ∀ᶠ n in l, T (η n) ≤ L n := by
  classical
  set K : κ → ℕ := fun n => Nat.findGreatest (fun k => T ((k : ℝ≥0) + 1)⁻¹ ≤ L n) ⌊L n⌋₊
  refine ⟨fun n => ((K n : ℝ≥0) + 1)⁻¹, fun n => by positivity, ?_, ?_⟩
  · have h1 : Tendsto K l atTop := tendsto_atTop.2 fun a => by
      filter_upwards [hL.eventually_ge_atTop (a : ℝ),
        hL.eventually_ge_atTop (T ((a : ℝ≥0) + 1)⁻¹)] with n hn hn'
      exact Nat.le_findGreatest (Nat.le_floor hn) hn'
    refine NNReal.tendsto_coe.1 (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      h1).congr fun n => ?_)
    simp
  · filter_upwards [hL.eventually_ge_atTop (T ((0 : ℕ) + 1)⁻¹)] with n hn
    exact Nat.findGreatest_spec (P := fun k : ℕ => T ((k : ℝ≥0) + 1)⁻¹ ≤ L n) (Nat.zero_le _) hn

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {s : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **A connection which is cut off at a neck** is a transform of the old one before, by a gauge
transformation of the manifold. -/
theorem IsProductEnd.exists_gaugeTransform_eq_of_isCut (h : IsProductEnd G f e s R j)
    (hs : IsNeckTimeFunction G e s) (hq : ∀ g, q g ≠ 0) {A A' : Fin 4 → M → ℍ[ℝ]} {c : ℝ}
    {η : ℝ≥0∞} (hA : IsCut he P A A' {x | c ≤ s x} η) (hc : 2 ≤ c) :
    ∃ g ∈ gaugeGroup I q, ∀ x, s x < c - 1 / 4 → ∀ i, gaugeTransform e g A' i x = A i x := by
  obtain ⟨u, hu, huA⟩ := hA.exists_gauge
  replace huA : ∀ x, s x < c → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ i, A' i x = gaugeTransform e u A i x := fun x hx => huA x (not_le.2 hx)
  obtain ⟨w, -, hw, -, hws, hw1, hwu, -⟩ := h.exists_heldGauge hs.contMDiff hs.smul hq hu
    (c := c - 1) (by linarith) fun x hx => by
      have h1 := huA x (by linarith [hx.2])
      exact ⟨h1.1, h1.2.1⟩
  have hsc : Continuous s := hs.contMDiff.continuous
  have hwu' : ∀ x, s x < c - 1 / 4 → w =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds hx] with y hy
      using hwu y (by linarith [show s y < c - 1 / 4 from hy])
  have hwG : w ∈ gaugeGroup I q := by
    refine ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩
    · rcases lt_or_ge (s x) (c - 1 / 4) with hx | hx
      · exact (huA x (by linarith)).1.congr_of_eventuallyEq (hwu' x hx)
      · exact hws.contMDiffAt ((isOpen_lt continuous_const hsc).mem_nhds (by
          show c - 1 - 1 < s x
          linarith))
    · rcases lt_or_ge (s x) (c - 1 / 4) with hx | hx
      · rw [(hwu' x hx).eq_of_nhds]
        exact (huA x (by linarith)).2.1
      · exact hw1 x (by linarith)
    · rw [hw g x, mul_assoc, inv_mul_cancel₀ (hq g), mul_one]
  refine ⟨_, inv_mem_gaugeGroup hwG, fun x hx i => ?_⟩
  have h1 : ∀ y, s y < c - 1 / 4 → ∀ i, A' i y = gaugeTransform e w A i y := fun y hy i => by
    rw [(huA y (by linarith)).2.2 i, gaugeTransform_congr (hwu' y hy)]
  have hw0 := ne_zero_of_mem_gaugeGroup hwG
  have h2 := gaugeTransform_mul_apply (e := e) (hwG.1.mdifferentiable (by simp) x)
    ((inv_mem_gaugeGroup hwG).1.mdifferentiable (by simp) x) (hw0 x) A i
  have h3 : (w * fun y => (w y)⁻¹) = 1 := funext fun y => mul_inv_cancel₀ (hw0 y)
  rw [h3, gaugeTransform_one] at h2
  rw [h2]
  simp only [gaugeTransform, h1 x hx i]

variable [BoundarylessManifold I M]

/-- **Gauge transformations** are changes on the empty set. -/
theorem IsCut.of_mem_gaugeGroup (ht : IsTwist e q) {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup I q) : IsCut he P A (gaugeTransform e g A) ∅ 0 where
  isConnection := hA.gaugeTransform ht he hg
  isClosed := isClosed_empty
  exists_gauge := ⟨g, isTwisted_of_mem_gaugeGroup ht hg, fun x _ =>
    ⟨hg.1 x, hg.2.1 x, fun _ => rfl⟩⟩
  lintegral_le := by simp
  eLpNorm_restrict_le p _ S := by
    rw [sdiff_empty, add_zero]
    exact (eLpNorm_congr_norm_ae (ae_of_all _ (norm_selfDualForm_gaugeTransform hA hg))).le

variable [T2Space M]

/-- **Solutions which are quiet on a growing part of a neck** are changed far out, so that they stay
quiet. -/
theorem IsQuietPart.exists_isCut_of_tendsto {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}
    (hQ : IsQuietPart he P s 𝓑) (h : IsProductEnd G f e s R j) (hs : IsNeckTimeFunction G e s)
    (ht : IsTwist e q) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ T : ℝ≥0 → ℝ, ∀ {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]}
      {t r : κ → ℝ}, (∀ n, IsConnection I q (A n)) → (∀ᶠ n in l, 0 ≤ t n) →
      Tendsto (fun n => r n - t n) l atTop →
      (∀ᶠ n in l, ∀ x, t n < s x → s x < r n → ∀ i,
        selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0) →
      (∀ᶠ n in l, ∫⁻ x in {x | t n < s x ∧ s x < r n}, ENNReal.ofReal (energyDensity he (A n) x)
        ∂frameVolume e ≤ ε) →
      ∃ (A' : κ → Fin 4 → M → ℍ[ℝ]) (η : κ → ℝ≥0), (∀ n, IsConnection I q (A' n)) ∧
        Tendsto η l (𝓝 0) ∧ ∀ᶠ n in l,
          (∀ x, s x ≤ r n - (r n - t n) / 4 → ∀ i, A' n i x = A n i x) ∧
          IsCut he P (A n) (A' n) {x | r n - (r n - t n) / 8 ≤ s x} (η n) ∧
          (∀ δ, η n ≤ δ → IsQuiet he q s 𝓑 (A' n) (t n + T δ) δ) ∧
          ∃ c, ∀ x, c < s x → ∀ i, selfDualCurvature he (A' n) i x + P.toFun (A' n) i x = 0 := by
  classical
  obtain ⟨ε, hε, T, H⟩ := hQ.exists_isCut
  refine ⟨ε, hε, T, fun {κ l A t r} hA ht0 hrt h0 hE => ?_⟩
  obtain ⟨η, hη, hη0, hηT⟩ := exists_tendsto_zero_le (hrt.atTop_div_const
    (show (0 : ℝ) < 8 by norm_num)) T
  set p : κ → (Fin 4 → M → ℍ[ℝ]) → Prop := fun n A' =>
    (∀ x, s x ≤ r n - (r n - t n) / 4 → ∀ i, A' i x = A n i x) ∧
      IsCut he P (A n) A' {x | r n - (r n - t n) / 8 ≤ s x} (η n) ∧
      (∀ δ, η n ≤ δ → IsQuiet he q s 𝓑 A' (t n + T δ) δ) ∧
      ∃ c, ∀ x, c < s x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0 with hp
  have key : ∀ᶠ n in l, ∃ A' : Fin 4 → M → ℍ[ℝ], p n A' := by
    filter_upwards [ht0, h0, hE, hηT, hrt.eventually_ge_atTop 8] with n hn hn0 hnE hnT hn8
    obtain ⟨B, hB, hBQ, c, hc⟩ := H (η n) (hη n) (A n) (t n) (r n - (r n - t n) / 8) (hA n) hn
      (by linarith) (fun x hx hx' => hn0 x hx (by linarith))
      ((lintegral_mono_set fun x (hx : t n < s x ∧ _) => show t n < s x ∧ s x < r n from
        ⟨hx.1, by linarith [hx.2]⟩).trans hnE)
    obtain ⟨g, hg, hgA⟩ := h.exists_gaugeTransform_eq_of_isCut hs ht.ne_zero hB (by linarith)
    have hgB : IsCut he P B (gaugeTransform e g B) ∅ 0 := .of_mem_gaugeGroup ht hB.isConnection hg
    refine ⟨gaugeTransform e g B, fun x hx i => hgA x (by linarith) i, ?_, fun δ hδ =>
      hgB.isQuiet hB.isConnection hs.contMDiff.continuous ht.ne_zero (fun _ _ => notMem_empty _)
        (hBQ δ hδ), c, fun x hx i => ?_⟩
    · simpa using hB.trans hgB ht.ne_zero
    · have h1 := norm_selfDualForm_gaugeTransform (P := P) (he := he) hB.isConnection hg x
      have h2 : selfDualForm (selfDualCurvature he B + P.toFun B) x = 0 := by
        ext i : 1
        exact Fin.cases rfl (hc x hx) i
      rw [h2, norm_zero, norm_eq_zero] at h1
      exact congrArg (· i.succ) h1
  have hex : ∀ n, ∃ A', IsConnection I q A' ∧ ((∃ A', p n A') → p n A') := fun n => by
    by_cases h : ∃ A', p n A'
    · exact h.imp fun A' h' => ⟨h'.2.1.isConnection, fun _ => h'⟩
    · exact ⟨A n, hA n, fun h' => absurd h' h⟩
  choose A' hA' hpA' using hex
  exact ⟨A', η, hA', hη0, key.mono hpA'⟩

variable (he P) in
/-- The connections `A n` solve the equation before the times `r n`, which tend to infinity, and
their energy there is bounded. -/
structure IsGrowingSolution (s : M → ℝ) {κ : Type*} (l : Filter κ) (r : κ → ℝ)
    (A : κ → Fin 4 → M → ℍ[ℝ]) : Prop where
  isConnection (n : κ) : IsConnection I q (A n)
  tendsto : Tendsto r l atTop
  selfDualCurvature_add : ∀ᶠ n in l, ∀ x, s x < r n → ∀ i,
    selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0
  exists_energy_le : ∃ C : ℝ≥0, ∀ᶠ n in l,
    ∫⁻ x in {x | s x < r n}, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e ≤ C

omit [BoundarylessManifold I M] [T2Space M] in
/-- Connections which agree with solutions before a time solve the equation there. -/
theorem selfDualCurvature_add_eq_zero_of_eq (hs : Continuous s)
    (hP : P.IsLocalOver fun x => max 0 (s x)) {A A' : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hA' : IsConnection I q A') {t : ℝ} (ht : 0 < t) (h : ∀ x, s x < t → ∀ i, A' i x = A i x)
    {x : M} (hx : s x < t) {i : Fin 3} (h0 : selfDualCurvature he A i x + P.toFun A i x = 0) :
    selfDualCurvature he A' i x + P.toFun A' i x = 0 := by
  have h1 : ∀ i, A' i =ᶠ[𝓝 x] A i := fun i => by
    filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hx] with y hy using h y hy i
  rw [hP.toFun_eq hA' hA fun y hy => h y (lt_of_le_of_lt ((le_max_right 0 (s y)).trans_eq hy)
    (max_lt ht hx))]
  simpa only [selfDualCurvature, selfDual, curvature_congr he h1] using h0

end General

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E₄ ∞ e univ} {P : Perturbation (I := I) e q} {s τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Solutions on growing parts of a half** become approximate solutions if they are changed far
out on the neck. -/
theorem IsGrowingSolution.exists_isApproximateSolution {κ : Type*} {l : Filter κ} {r : κ → ℝ}
    {A : κ → Fin 4 → M → ℍ[ℝ]} (hA : IsGrowingSolution he P s l r A)
    {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} (hQ : IsQuietPart he P s 𝓑) (h : IsProductEnd G f e s R j)
    (hs : IsNeckTimeFunction G e s) (ht : IsTwist e q) (hP : P.IsLocalOver fun x => max 0 (s x))
    (hτ : ∀ x, 0 < s x → τ x = s x) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A' : κ → Fin 4 → M → ℍ[ℝ], IsApproximateSolution he P τ ε l A' ∧
      ∀ t : ℝ, ∀ᶠ n in l, ∀ x, s x ≤ t → ∀ i, A' n i x = A n i x := by
  classical
  have hsc := hs.contMDiff.continuous
  obtain ⟨ε₀, hε₀, T, H⟩ := hQ.exists_isCut_of_tendsto h hs ht
  obtain ⟨C, hC⟩ := hA.exists_energy_le
  have hr := hA.tendsto
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt (ENNReal.coe_pos.2 hε₀).ne'
    (ENNReal.coe_ne_top (r := C))
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have hm1 : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set W : κ → ℝ := fun n => r n / (2 * m)
  have hW : Tendsto W l atTop := hr.atTop_div_const (by positivity)
  set μ : κ → Measure M := fun n =>
    (frameVolume e).withDensity fun y => ENNReal.ofReal (energyDensity he (A n) y)
  have hμ : ∀ n {S : Set M}, MeasurableSet S → μ n S =
      ∫⁻ x in S, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e := fun n S hS =>
    withDensity_apply _ hS
  have hk : ∀ᶠ n in l, ∃ k < m, μ n {x | r n - (k + 1) * W n < s x ∧ s x < r n - k * W n} ≤ ε₀ := by
    filter_upwards [hC, hW.eventually_ge_atTop 0] with n hn hWn
    exact exists_measure_window_le hsc.measurable hWn
      ((hμ n (isOpen_lt hsc continuous_const).measurableSet).trans_le hn) hm
  set k : κ → ℕ := fun n =>
    if h : ∃ k < m, μ n {x | r n - (k + 1) * W n < s x ∧ s x < r n - k * W n} ≤ ε₀ then h.choose
      else 0 with hkd
  have hkm : ∀ n, k n < m := fun n => by
    rw [hkd]
    dsimp only
    split_ifs with h1
    exacts [h1.choose_spec.1, hm0]
  have hkn : ∀ᶠ n in l,
      μ n {x | r n - (k n + 1) * W n < s x ∧ s x < r n - k n * W n} ≤ ε₀ := hk.mono fun n hn => by
    have h1 : k n = hn.choose := dif_pos hn
    rw [h1]
    exact hn.choose_spec.2
  have hrW : ∀ n, r n = 2 * m * W n := fun n => by
    show r n = 2 * m * (r n / (2 * m))
    field_simp
  have hkW : ∀ᶠ n in l, (m : ℝ) * W n ≤ r n - (k n + 1) * W n := by
    filter_upwards [hW.eventually_ge_atTop 0] with n hn
    have h1 : ((k n : ℝ) + 1) * W n ≤ m * W n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hkm n) hn
    rw [hrW n]
    linarith
  obtain ⟨A', η, hA', hη, hcut⟩ := H (l := l) (A := A) (t := fun n => r n - (k n + 1) * W n)
    (r := fun n => r n - k n * W n) hA.isConnection
    (by
      filter_upwards [hkW, hW.eventually_ge_atTop 0] with n hn hn'
      exact (by positivity : (0 : ℝ) ≤ m * W n).trans hn)
    (hW.congr fun n => by ring)
    (by
      filter_upwards [hA.selfDualCurvature_add, hW.eventually_ge_atTop 0] with n hn hWn x _ hx
      exact hn x (hx.trans_le (sub_le_self _ (by positivity))))
    (hkn.mono fun n hn => (hμ n (((isOpen_lt continuous_const hsc).inter
      (isOpen_lt hsc continuous_const)).measurableSet)).symm.trans_le hn)
  have heq : ∀ t : ℝ, ∀ᶠ n in l, ∀ x, s x ≤ t → ∀ i, A' n i x = A n i x := fun t => by
    filter_upwards [hcut, hkW, hW.eventually_ge_atTop 0,
      (hW.const_mul_atTop hm1).eventually_ge_atTop t] with n hn h1 h2 h3 x hx i
    exact hn.1 x (by linarith) i
  have hsol : ∀ t : ℝ, ∀ᶠ n in l, ∀ x, s x < t → ∀ i,
      selfDualCurvature he (A' n) i x + P.toFun (A' n) i x = 0 := fun t => by
    filter_upwards [heq (max 1 t), hA.selfDualCurvature_add, hr.eventually_ge_atTop t]
      with n hn hn' hrn x hx i
    exact selfDualCurvature_add_eq_zero_of_eq hsc hP (hA.isConnection n) (hA' n)
      (t := max 1 t) (by positivity) (fun y hy => hn y hy.le) (hx.trans_le (le_max_right _ _))
      (hn' x (hx.trans_le hrn) i)
  have hbound : ∀ n x, (∀ i, selfDualCurvature he (A' n) i x + P.toFun (A' n) i x = 0) → ∀ i,
      ‖selfDualCurvature he (A' n) i x‖ ≤ P.bound := fun n x hx i =>
    (PiLp.norm_apply_le (selfDualForm (selfDualCurvature he (A' n)) x) i.succ).trans
      (P.norm_selfDualCurvature_le (hA' n) hx)
  refine ⟨A', ⟨hA', ⟨C + 1, ?_⟩, fun x => ⟨P.bound, {y | s y < s x + 1}, ?_, ?_⟩,
    ⟨P.bound, fun x _ => ⟨{y | s y < s x + 1}, ?_, ?_, fun p _ => ?_⟩⟩, ⟨0, fun t => ?_⟩⟩, heq⟩
  · filter_upwards [hcut, hC, hη.eventually (ge_mem_nhds zero_lt_one), hW.eventually_ge_atTop 0]
      with n hn hCn hηn hWn
    rw [← setLIntegral_univ]
    refine (hn.2.1.setLIntegral_le (hA.isConnection n) univ).trans ?_
    rw [ENNReal.coe_add]
    refine add_le_add ((lintegral_mono_set fun x hx => ?_).trans hCn) (ENNReal.coe_le_coe.2 hηn)
    have h1 : s x < _ := not_le.1 hx.2
    have h2 : (0 : ℝ) ≤ k n * W n := by positivity
    exact h1.trans_le (by linarith)
  · exact (isOpen_lt hsc continuous_const).mem_nhds (lt_add_one (s x))
  · filter_upwards [hsol (s x + 1)] with n hn y hy i
    exact (hbound n y (hn y hy) i).trans (le_add_of_nonneg_right (by positivity))
  · exact (isOpen_lt hsc continuous_const).mem_nhds (lt_add_one (s x))
  · filter_upwards [hsol (s x + 1)] with n hn y hy i
    exact hbound n y (hn y hy) i
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsol (s x + 1)] with n hn
    rw [eq_comm, eLpNorm_congr_ae (g := 0) (ae_restrict_of_forall_mem
      (isOpen_lt hsc continuous_const).measurableSet fun y hy => ?_), eLpNorm_zero]
    ext i : 1
    exact Fin.cases rfl (hn y hy) i
  · filter_upwards [hsol (max 1 t)] with n hn x _ hx i
    refine hn x ?_ i
    rcases lt_or_ge 0 (s x) with h1 | h1
    · exact (hτ x h1).symm.trans_lt (hx.trans_le (le_max_right _ _))
    · exact h1.trans_lt (by positivity)

/-- **Solutions on growing parts of a half which lose no energy** converge to a solution, on parts
which grow as fast. -/
theorem IsGrowingSolution.exists_isClose [SigmaCompactSpace M] [Fintype G] {κ : Type*}
    {l : Ultrafilter κ} {r : κ → ℝ} {A : κ → Fin 4 → M → ℍ[ℝ]}
    (hA : IsGrowingSolution he P s l r A) {τ₁ : M → ℝ} {𝓑₁ 𝓑 : Set (Fin 4 → M → ℍ[ℝ])}
    (hQ₁ : IsQuietPart he P τ₁ 𝓑₁) (hQ : IsQuietPart he P s 𝓑)
    (hQ' : HasQuietEnds he P τ (image2 (joinForm τ₁ s) 𝓑₁ 𝓑)) (hτs : IsTimeUnion τ₁ s τ)
    (hτ₁ : Continuous τ₁) (hτ₁G : ∀ (g : G) x, τ₁ (g • x) = τ₁ x)
    (h : IsProductEnd G f e s R j) (hs : IsNeckTimeFunction G e s) (ht : IsTwist e q)
    (hP : P.IsLocalOver fun x => max 0 (s x)) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁)
    (hE : ∀ x, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    (hfar : ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ, ∀ᶠ n in l, ∫⁻ y in {x | t < τ x ∧ s x < r n},
      ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ε) :
    ∃ (A' : κ → Fin 4 → M → ℍ[ℝ]) (B : Fin 4 → M → ℍ[ℝ]), (∀ n, IsConnection I q (A' n)) ∧
      (∀ᶠ n in l, ∀ x, s x ≤ 3 / 4 * r n → ∀ i, A' n i x = A n i x) ∧
      IsSolution he P B ∧ (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) ∧ (∃ C, HasGap (I := I) e q B C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
        ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A' n)) B ε := by
  have hsc := hs.contMDiff.continuous
  have hr := hA.tendsto
  obtain ⟨ε₀, hε₀, T, H⟩ := hQ.exists_isCut_of_tendsto h hs ht
  obtain ⟨C, hC⟩ := hA.exists_energy_le
  obtain ⟨t₀, ht₀⟩ := hfar ε₀ hε₀
  set t₁ := max 1 t₀
  have ht₁ : 0 < t₁ := by positivity
  obtain ⟨A', η, hA', hη, hcut⟩ := H (l := l) (A := A) (t := fun _ => t₁) (r := r) hA.isConnection
    (.of_forall fun _ => ht₁.le) (hr.atTop_add tendsto_const_nhds)
    (hA.selfDualCurvature_add.mono fun n hn x _ hx => hn x hx)
    (ht₀.mono fun n hn => (lintegral_mono_set (s := {x | t₁ < s x ∧ s x < r n})
      (t := {x | t₀ < τ x ∧ s x < r n}) fun x hx => ⟨by
        rw [hτs.right x (ht₁.trans hx.1)]
        exact (le_max_right _ _).trans_lt hx.1, hx.2⟩).trans hn)
  have hη' : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in l, η n ≤ ε := fun ε hε => hη.eventually (ge_mem_nhds hε)
  have heq : ∀ᶠ n in l, ∀ x, s x ≤ 3 / 4 * r n → ∀ i, A' n i x = A n i x := hcut.mono
    fun n hn x hx i => hn.1 x (by linarith) i
  have hsol : ∀ᶠ n in l, ∀ x, s x < 3 / 4 * r n → ∀ i,
      selfDualCurvature he (A' n) i x + P.toFun (A' n) i x = 0 := by
    filter_upwards [heq, hA.selfDualCurvature_add, hr.eventually_gt_atTop 0]
      with n hn hn' hrn x hx i
    exact selfDualCurvature_add_eq_zero_of_eq hsc hP (hA.isConnection n) (hA' n)
      (t := 3 / 4 * r n) (by positivity) (fun y hy => hn y hy.le) hx (hn' x (by linarith) i)
  have hr' : ∀ t : ℝ, ∀ᶠ n in l, t < 3 / 4 * r n := fun t =>
    (hr.const_mul_atTop (by norm_num)).eventually_gt_atTop t
  have hnhds : ∀ x, {y | s y < s x + 1} ∈ 𝓝 x := fun x =>
    (isOpen_lt hsc continuous_const).mem_nhds (lt_add_one (s x))
  -- the energies agree before the change
  have hen : ∀ᶠ n in l, ∀ x, s x < 3 / 4 * r n →
      energyDensity he (A' n) x = energyDensity he (A n) x := by
    filter_upwards [heq] with n hn x hx
    have h1 : ∀ i, A' n i =ᶠ[𝓝 x] A n i := fun i => by
      filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds hx] with y hy using hn y hy.le i
    simp only [energyDensity, curvature_congr he h1]
  have hint : ∀ᶠ n in l, Integrable (energyDensity he (A' n)) (frameVolume e) := by
    filter_upwards [hcut, hC, hr.eventually_ge_atTop t₁] with n hn hCn hrn
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hA' n).continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (ne_top_of_le_ne_top
        (b := (C : ℝ≥0∞) + η n) (by simp) ?_)
    rw [← setLIntegral_univ]
    refine (hn.2.1.setLIntegral_le (hA.isConnection n) univ).trans (add_le_add
      ((lintegral_mono_set fun x hx => ?_).trans hCn) le_rfl)
    have h1 : s x < r n - (r n - t₁) / 8 := not_le.1 hx.2
    exact h1.trans_le (by linarith)
  have hE' : ∀ x ε, 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A' n) y) ∂frameVolume e ≤
        ENNReal.ofReal ε := fun x ε hε => by
    obtain ⟨V, hV, hVn⟩ := hE x ε hε
    refine ⟨V ∩ {y | s y < s x + 1}, inter_mem hV (hnhds x), ?_⟩
    filter_upwards [hVn, hen, hr' (s x + 1)] with n hn hn' hrn
    refine le_trans (setLIntegral_mono ((hA.isConnection n).continuous_energyDensity
      (he := he)).measurable.ennreal_ofReal fun y hy => ?_)
      ((lintegral_mono_set inter_subset_left).trans hn)
    rw [hn' y (hy.2.trans hrn)]
  have hF : ∀ x ∉ (∅ : Set M), ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖selfDualCurvature he (A' n) i y‖ ≤ Λ := fun x _ => by
    refine ⟨P.bound, _, hnhds x, ?_⟩
    filter_upwards [hsol, hr' (s x + 1)] with n hn hrn y hy i
    exact (PiLp.norm_apply_le (selfDualForm (selfDualCurvature he (A' n)) y) i.succ).trans
      (P.norm_selfDualCurvature_le (hA' n) (hn y (hy.trans hrn)))
  have hquiet : ∀ δ : ℝ≥0, 0 < δ → ∃ t, ∀ᶠ n in l,
      IsQuiet he q τ (image2 (joinForm τ₁ s) 𝓑₁ 𝓑) (A' n) t δ := fun δ hδ => by
    obtain ⟨ε₁, hε₁, H₁⟩ := hQ₁.exists_isQuiet
    obtain ⟨T₁, hT₁⟩ := H₁ (δ / 2) (half_pos hδ)
    obtain ⟨t₂, ht₂⟩ := hfar ε₁ hε₁
    set t := max (max 1 (t₁ + T (δ / 2))) (max T₁ (max 0 t₂ + T₁))
    have h1 : max 0 t₂ ≤ t - T₁ := by
      linarith [(le_max_right T₁ (max 0 t₂ + T₁)).trans (le_max_right (max 1 (t₁ + T (δ / 2))) _)]
    refine ⟨t, ?_⟩
    filter_upwards [hcut, hη' (δ / 2) (half_pos hδ), ht₂, hsol, hen, hr' 0]
      with n hn hηn hn2 hn3 hn4 hrn
    have h2 : ∀ x, t - T₁ < τ₁ x → s x < 3 / 4 * r n ∧ s x < r n ∧ t₂ < τ x := fun x hx => by
      have h3 : 0 < τ₁ x := (le_max_left _ _).trans_lt (h1.trans_lt hx)
      have h4 := hτs.disjoint x h3
      exact ⟨by linarith, by linarith, by
        rw [hτs.left x h3]
        exact (le_max_right _ _).trans_lt (h1.trans_lt hx)⟩
    have h3 := hT₁ (A' n) t (hA' n) ((le_max_left _ _).trans (le_max_right _ _))
      (fun x hx => hn3 x (h2 x hx).1) (by
        refine le_trans (setLIntegral_mono ((hA.isConnection n).continuous_energyDensity
          (he := he)).measurable.ennreal_ofReal fun y hy => ?_)
          ((lintegral_mono_set (t := {x | t₂ < τ x ∧ s x < r n}) fun x hx => ?_).trans hn2)
        · rw [hn4 y (h2 y hy).1]
        · exact ⟨(h2 x hx).2.2, (h2 x hx).2.1⟩)
    have h4 := hτs.isQuiet hτ₁ hsc hτ₁G ((le_max_left _ _).trans (le_max_left _ _)) h3
      ((hn.2.2.1 (δ / 2) hηn).mono (t' := t) ((le_max_right _ _).trans (le_max_left _ _)))
    rwa [add_halves] at h4
  have hfar' : ∀ᶠ n in l, ∃ c, ∀ x, c < τ x → ∀ i,
      selfDualCurvature he (A' n) i x + P.toFun (A' n) i x = 0 := by
    filter_upwards [hcut, hsol, hr' 0] with n hn hn' hrn
    obtain ⟨c, hc⟩ := hn.2.2.2
    refine ⟨max 1 c, fun x hx i => ?_⟩
    rcases hτs.pos_or_pos x ((le_max_left _ _).trans_lt hx) with h1 | h1
    · exact hn' x ((hτs.disjoint x h1).trans_lt hrn) i
    · exact hc x (((le_max_right _ _).trans_lt hx).trans_eq (hτs.right x h1)) i
  have herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
      (selfDualForm (selfDualCurvature he (A' n) + P.toFun (A' n))) p (frameVolume e)) l (𝓝 0) := by
    refine fun p hp => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((ENNReal.continuous_coe.tendsto 0).comp hη) (.of_forall fun _ => zero_le) ?_
    filter_upwards [hcut, hA.selfDualCurvature_add, hr.eventually_ge_atTop t₁] with n hn hn' hrn
    have h1 := hn.2.1.eLpNorm_restrict_le p hp univ
    rw [Measure.restrict_univ, eLpNorm_congr_ae (f := selfDualForm
      (selfDualCurvature he (A n) + P.toFun (A n))) (g := 0) (ae_restrict_of_forall_mem
        (MeasurableSet.univ.diff hn.2.1.isClosed.measurableSet) fun x hx => ?_), eLpNorm_zero,
      zero_add] at h1
    · exact h1
    · have h2 : s x < r n - (r n - t₁) / 8 := not_le.1 hx.2
      ext i : 1
      exact Fin.cases rfl (hn' x (h2.trans_le (by linarith))) i
  obtain ⟨B, hB⟩ := hQ'.exists_isSolution_isClose ht hχ hτ hτG hN₀ hC₁ hA' hint hE' finite_empty hF
    hquiet hfar' herr
  exact ⟨A', B, hA', heq, hB⟩

end FurtherProofs.PropertyP
