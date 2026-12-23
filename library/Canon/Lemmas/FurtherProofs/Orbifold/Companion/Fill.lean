/-
Filling in bubbles over an orbifold with closed strata.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Calm
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Fill

/-!
# Filling in bubbles over orbifolds with closed strata

The energy of a family of connections concentrates at finitely many points.  Outside of small holes
at these points the connections have gauges which are small near the holes, and they are cut off
there in these gauges.  The gauges need not extend to the whole orbifold.  So the new connections
belong to other bundles, which are glued from two parts of the given one.

## Main results

* `FurtherProofs.Orbifold.exists_tendsto_atTop`: diagonal choices.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_eq_of_gaugeTransform`: the curvature in
  another gauge.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_pair_of_finite`: the new connections.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm tendsto_eLpNorm_restrict
  eLpNorm_restrict_union_le)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Diagonal choices** along a filter on which a function tends to infinity. -/
theorem exists_tendsto_atTop {κ : Type*} {l : Filter κ} {ρ : κ → ℝ} (hρ : Tendsto ρ l atTop)
    {P : ℕ → κ → Prop} (h : ∀ j, ∀ᶠ n in l, P j n) :
    ∃ j : κ → ℕ, Tendsto j l atTop ∧ ∀ᶠ n in l, P (j n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun j => ∀ i ≤ j, P i n) ⌊ρ n⌋₊, tendsto_atTop.2 fun J => ?_,
    ?_⟩
  · filter_upwards [hρ.eventually_ge_atTop (J : ℝ),
      (eventually_all_finite (finite_Iic J)).2 fun i _ => h i] with n hn h1
    exact Nat.le_findGreatest (Nat.le_floor hn) h1
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, P i n) (Nat.zero_le _)
      (fun i hi => by rwa [Nat.le_zero.1 hi]) _ le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}

namespace QuaternionBundle

variable {l : Filter κ} {A : κ → M → FormSpace} {x : M}

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The curvature in another gauge** over an open set. -/
theorem curvature_eq_of_gaugeTransform {O : Set M} (hO : IsOpen O) {B B' : M → FormSpace}
    {u : M → ℍ[ℝ]} (hB : ∀ y ∈ O, F.forms.IsDiffAt B y)
    (h : ∀ y ∈ O, (F.IsSmoothAt u y ∧ ‖u y‖ = 1) ∧ B' y = F.gaugeTransform u B y) {y : M}
    (hy : y ∈ O) (i j : Fin 4) : F.curvature B' i j y = (u y)⁻¹ * F.curvature B i j y * u y :=
  (curvature_congr (eventually_of_mem (hO.mem_nhds hy) fun z hz => (h z hz).2) i j).trans
    (curvature_gaugeTransform (hB y hy) (h y hy).1.1
      (norm_ne_zero_iff.1 ((h y hy).1.2.trans_ne one_ne_zero)) i j)

variable (F) in
/-- The connection `A'` is `A` in the gauge `v` over `O \ D`, and has little energy over `D`. -/
private structure IsHole (O D : Set M) (η : ℝ≥0∞) (A : M → FormSpace) (v : M → ℍ[ℝ])
    (A' : M → FormSpace) : Prop where
  apply_eq : ∀ y ∈ O \ D, (F.IsSmoothAt v y ∧ ‖v y‖ = 1) ∧ A' y = F.gaugeTransform v A y
  lintegral_le : ∫⁻ y in D, ENNReal.ofReal (F.energyDensity A' y) ∂T.volume ≤ η
  eLpNorm_le : ∀ q ∈ errorExponents,
    eLpNorm (selfDualForm (F.selfDualCurvature A')) q (T.volume.restrict D) ≤ η

omit [T2Space M] in
/-- Outside of the hole the energy and the self-dual curvature are those of `A`. -/
private theorem IsHole.norm_eq {O D : Set M} {η : ℝ≥0∞} {A : M → FormSpace} {v : M → ℍ[ℝ]}
    {A' : M → FormSpace} (h : F.IsHole O D η A v A') (hA : F.IsConnection A) (hO : IsOpen O)
    (hD : IsClosed D) {y : M} (hy : y ∈ O \ D) :
    ‖selfDualForm (F.selfDualCurvature A') y‖ = ‖selfDualForm (F.selfDualCurvature A) y‖ ∧
      F.energyDensity A' y = F.energyDensity A y :=
  norm_eq_of_curvature_eq (h.apply_eq y hy).1.2
    (curvature_eq_of_gaugeTransform (hO.sdiff hD) (fun z _ => hA.1.isDiffAt z) h.apply_eq hy)

/-- One hole. -/
private theorem exists_isHole (hA : ∀ n, F.IsConnection (A n)) (hx : ¬IsClopenOnStrata I {x})
    (hann : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ ν : ℝ, 0 < ν → ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V \ W, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ν * √(F.energyDensity (A n) y))
    (hF : ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n))) p (T.volume.restrict V)) l (𝓝 0))
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ O ⊆ N, IsOpen O ∧ x ∈ O ∧ ∀ B ∈ 𝓝 x, ∀ η : ℝ≥0∞, 0 < η → ∃ D ∈ 𝓝 x, IsClosed D ∧
      D ⊆ B ∧ ∀ᶠ n in l, ∃ (v : M → ℍ[ℝ]) (A' : M → FormSpace),
        (F.IsConnection A' ∧ ∀ y ∉ N, A' y = 0) ∧ F.IsHole O D η (A n) v A' := by
  have h0 (B : M → FormSpace) : (0 : Perturbation F).toFun B = 0 := rfl
  obtain ⟨N', hNN, hN', hxN', hhole⟩ := exists_hole (P := 0) hA hx hann hΛ
    (by simpa only [h0, add_zero] using hF) hN
  obtain ⟨θ, hθ, hθ0, hθ1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hN'.isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_singleton_right.2 fun h => h hxN')
  rw [eventually_nhdsSet_iff_forall] at hθ0
  rw [nhdsSet_singleton] at hθ1
  set O : Set M := {y | ∀ᶠ z in 𝓝 y, θ z = 1} with hO
  have hON : O ⊆ N' := fun y hy => by_contra fun h1 =>
    one_ne_zero (hy.self_of_nhds.symm.trans (hθ0 y h1).self_of_nhds)
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  refine ⟨O, hON.trans hNN, hOo, hθ1, fun B hB η hη => ?_⟩
  obtain ⟨K, D, χ, hKx, hK, hKD, hD, hDB, hχ, hχK, hχD, hn⟩ := hhole _
    (inter_mem hB (hOo.mem_nhds hθ1)) η hη
  refine ⟨D, mem_of_superset hKx hKD, hD, hDB.trans inter_subset_left, ?_⟩
  filter_upwards [hn] with n ⟨v, hv, hE, hq⟩
  set a : M → FormSpace := fun y => χ y • F.gaugeTransform v (A n) y with ha
  have ha' {y : M} (hy : y ∈ N') : F.forms.IsSmoothAt a y ∧ ∀ i, (a y i).re = 0 := by
    by_cases hyK : y ∈ K
    · refine ⟨((MetricBundle.isSmooth_zero (F := F.forms)).isSmoothAt y).congr_of_eventuallyEq
        ((hχK y hyK).mono fun z hz => ?_), fun i => ?_⟩
      · simp only [ha, hz, Pi.zero_apply, zero_smul]
      · simp [ha, (hχK y hyK).self_of_nhds]
    · have h1 := (hA n).isSmoothAt_gaugeTransform (eventually_of_mem
        ((hN'.sdiff hK).mem_nhds ⟨hy, hyK⟩) hv)
      exact ⟨h1.1.smul (isSmoothFunction_iff.1 hχ y), fun i => by simp [ha, h1.2 i]⟩
  have hD' {y : M} (hy : y ∈ D) : (fun y => θ y • a y) =ᶠ[𝓝 y] a := by
    filter_upwards [(hDB hy).2] with z hz
    rw [hz, one_smul]
  have hcurv {y : M} (hy : y ∈ D) := norm_eq_of_curvature_eq (F := F) (A := a)
    (B := fun y => θ y • a y) norm_one fun i j =>
      (curvature_congr (hD' hy) i j).trans (by rw [inv_one, one_mul, mul_one])
  refine ⟨v, fun y => θ y • a y, ⟨⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩,
    fun y hy => ?_⟩, fun y hy => ⟨hv y ⟨hON hy.1, fun h => hy.2 (hKD h)⟩, ?_⟩, ?_, fun q hq' => ?_⟩
  · by_cases hy : y ∈ N'
    · exact (ha' hy).1.smul (isSmoothFunction_iff.1 hθ y)
    · refine ((MetricBundle.isSmooth_zero (F := F.forms)).isSmoothAt y).congr_of_eventuallyEq
        ((hθ0 y hy).mono fun z hz => ?_)
      simp only [hz, Pi.zero_apply, zero_smul]
  · by_cases hy : y ∈ N'
    · simp [(ha' hy).2 i]
    · simp [(hθ0 y hy).self_of_nhds]
  · dsimp only
    rw [(hθ0 y fun h => hy (hNN h)).self_of_nhds, zero_smul]
  · simp only [ha, hy.1.self_of_nhds, hχD y hy.2, one_smul]
  · rwa [setLIntegral_congr_fun hD.measurableSet fun z hz =>
      congrArg ENNReal.ofReal (hcurv hz).2]
  · rw [eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem hD.measurableSet fun z hz =>
      (hcurv hz).1)]
    exact hq q hq'

variable (F l A x) in
/-- Outside of holes at `x` which become small, the connections `A' n` are `A n` in the gauges
`v n`, and no energy is left in the holes. -/
private structure IsFilled (O : Set M) (v : κ → M → ℍ[ℝ]) (A' : κ → M → FormSpace) : Prop where
  eventually (W : Set M) : W ∈ 𝓝 x → ∀ᶠ n in l, ∀ y ∈ O \ W,
    (F.IsSmoothAt (v n) y ∧ ‖v n y‖ = 1) ∧ A' n y = F.gaugeTransform (v n) (A n) y
  isCalmAt : F.IsCalmAt l A' x
  tendsto : ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
    eLpNorm (selfDualForm (F.selfDualCurvature (A' n))) p (T.volume.restrict V)) l (𝓝 0)

/-- One point. -/
private theorem exists_isFilled {ρ : κ → ℝ} (hρ : Tendsto ρ l atTop)
    (hA : ∀ n, F.IsConnection (A n)) (hx : ¬IsClopenOnStrata I {x})
    (hann : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ ν : ℝ, 0 < ν → ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V \ W, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ν * √(F.energyDensity (A n) y))
    (hF : ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n))) p (T.volume.restrict V)) l (𝓝 0))
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ (O : Set M) (v : κ → M → ℍ[ℝ]) (A' : κ → M → FormSpace), IsOpen O ∧ x ∈ O ∧ O ⊆ N ∧
      (∀ n, F.IsConnection (A' n) ∧ ∀ y ∉ N, A' n y = 0) ∧ F.IsFilled l A x O v A' := by
  have : SecondCountableTopology M := secondCountableTopology_quotient I M
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨O, hON, hO, hxO, hhole⟩ := exists_isHole hA hx hann hΛ hF hN
  set η : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (1 / (j + 1)) with hη
  have hη0 (j : ℕ) : 0 < η j := ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat
  choose V hV hVW using fun j : ℕ => hann (1 / (j + 1)) Nat.one_div_pos_of_nat
  rw [eventually_nhdsWithin_iff] at hF
  obtain ⟨Z, hZx, hZO, hZ⟩ := local_compact_nhds (inter_mem (hO.mem_nhds hxO) hF)
  choose D hDx hD hDB hDn using fun j => hhole (B j) (hB.mem j) (η j) (hη0 j)
  obtain ⟨j, hj, hjn⟩ := exists_tendsto_atTop hρ fun j => (hDn j).and
    (((eventually_all_finite (finite_Iic j)).2 fun i _ => hVW i _ (hDx j)).and
      ((eventually_all_finite finite_errorExponents).2 fun q hq => by
        have h1 := tendsto_eLpNorm_restrict (one_le_and_ne_top hq).1 (one_le_and_ne_top hq).2
          (μ := T.volume) (l := l) (f := fun n => selfDualForm (F.selfDualCurvature (A n)))
          (hZ.diff (isOpen_interior (s := D j))) fun z hz => by
            obtain ⟨U, hU, hUq⟩ := (hZO hz.1).2 fun hzx =>
              hz.2 (hzx ▸ mem_interior_iff_mem_nhds.2 (hDx j))
            exact ⟨U, hU, hUq q hq⟩
        exact ENNReal.tendsto_nhds_zero.1 h1 (η j) (hη0 j)))
  set Q : κ → (M → ℍ[ℝ]) → (M → FormSpace) → Prop := fun n => F.IsHole O (D (j n)) (η (j n)) (A n)
  have hc (n : κ) : ∃ v A', (F.IsConnection A' ∧ ∀ y ∉ N, A' y = 0) ∧
      ((∃ v A', (F.IsConnection A' ∧ ∀ y ∉ N, A' y = 0) ∧ Q n v A') → Q n v A') := by
    by_cases h : ∃ v A', (F.IsConnection A' ∧ ∀ y ∉ N, A' y = 0) ∧ Q n v A'
    · obtain ⟨v, A', h1, h2⟩ := h
      exact ⟨v, A', h1, fun _ => h2⟩
    · exact ⟨1, 0, ⟨isConnection_zero, fun _ _ => rfl⟩, fun h1 => absurd h1 h⟩
  choose v A' hA' hvA using hc
  refine ⟨O, v, A', hO, hxO, hON, hA', fun W hW => ?_, fun δ hδ => ?_, Z, hZx, fun q hq => ?_⟩
  · obtain ⟨i, hi⟩ := hB.mem_iff.1 hW
    filter_upwards [hjn, hj.eventually_ge_atTop i] with n hn hni y hy
    exact (hvA n hn.1).apply_eq y ⟨hy.1, fun h => hy.2 (hi (hB.antitone hni (hDB _ h)))⟩
  · obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos hδ)
    refine ⟨interior (V i) ∩ O, inter_mem (interior_mem_nhds.2 (hV i)) (hO.mem_nhds hxO), ?_⟩
    filter_upwards [hjn, hj.eventually_ge_atTop i] with n hn hni
    have h1 := hvA n hn.1
    have h2 : ∫⁻ y in (interior (V i) ∩ O) \ D (j n), ENNReal.ofReal (F.energyDensity (A' n) y)
        ∂T.volume ≤ η i := by
      rw [setLIntegral_congr_fun
        ((isOpen_interior.inter hO).measurableSet.diff (hD _).measurableSet) fun y hy =>
          congrArg ENNReal.ofReal (h1.norm_eq (hA n) hO (hD _) ⟨hy.1.2, hy.2⟩).2]
      exact (lintegral_mono_set (t := V i \ D (j n)) fun y hy =>
        ⟨interior_subset hy.1.1, hy.2⟩).trans (hn.2.1 i hni)
    calc _ ≤ ∫⁻ y in D (j n) ∪ (interior (V i) ∩ O) \ D (j n),
          ENNReal.ofReal (F.energyDensity (A' n) y) ∂T.volume :=
          lintegral_mono_set (by rw [union_sdiff_self]; exact subset_union_right)
      _ ≤ η i + η i := (lintegral_union_le _ _ _).trans (add_le_add (h1.lintegral_le.trans
          (ENNReal.ofReal_le_ofReal (Nat.one_div_le_one_div hni))) h2)
      _ ≤ ENNReal.ofReal δ := by
          rw [hη, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h1 : Tendsto (fun n => η (j n) + η (j n)) l (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj)
      rw [ENNReal.ofReal_zero] at h2
      simpa [hη] using h2.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hjn] with n hn
    have h2 := hvA n hn.1
    have h3 : eLpNorm (selfDualForm (F.selfDualCurvature (A' n))) q
        (T.volume.restrict (Z \ D (j n))) ≤ η (j n) := by
      rw [eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem (hZ.measurableSet.diff
        (hD _).measurableSet) fun y hy => (h2.norm_eq (hA n) hO (hD _) ⟨(hZO hy.1).1, hy.2⟩).1)]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono
        (sdiff_subset_sdiff_right interior_subset) le_rfl)).trans (hn.2.2 q hq)
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono
      (union_sdiff_self.ge.trans' subset_union_right : Z ⊆ D (j n) ∪ Z \ D (j n)) le_rfl)).trans
        ((eLpNorm_restrict_union_le (one_le_and_ne_top hq).1 (one_le_and_ne_top hq).2 _ _ _).trans
          (add_le_add (h2.eLpNorm_le q hq) h3))

omit [I.Boundaryless] [T2Space M] in
/-- Only the connections near the point matter. -/
private theorem IsFilled.congr {O : Set M} {v v' : κ → M → ℍ[ℝ]} {A' A'' : κ → M → FormSpace}
    (h : F.IsFilled l A x O v A') (hO : IsOpen O) (hxO : x ∈ O) (hv : ∀ n, EqOn (v' n) (v n) O)
    (hA : ∀ n, EqOn (A'' n) (A' n) O) : F.IsFilled l A x O v' A'' := by
  have h1 (n : κ) {y : M} (hy : y ∈ O) : A'' n =ᶠ[𝓝 y] A' n := (hA n).eventuallyEq_of_mem
    (hO.mem_nhds hy)
  have h2 (n : κ) {y : M} (hy : y ∈ O) := norm_eq_of_curvature_eq (F := F) (A := A' n) (B := A'' n)
    norm_one fun i j => (curvature_congr (h1 n hy) i j).trans (by rw [inv_one, one_mul, mul_one])
  refine ⟨fun W hW => ?_, fun δ hδ => ?_, ?_⟩
  · filter_upwards [h.eventually W hW] with n hn y hy
    obtain ⟨⟨h3, h4⟩, h5⟩ := hn y hy
    have h6 : v' n =ᶠ[𝓝 y] v n := (hv n).eventuallyEq_of_mem (hO.mem_nhds hy.1)
    exact ⟨⟨h3.congr_of_eventuallyEq h6, h6.eq_of_nhds ▸ h4⟩,
      (hA n hy.1).trans (h5.trans (gaugeTransform_congr h6).symm)⟩
  · obtain ⟨V, hV, hn⟩ := h.isCalmAt δ hδ
    refine ⟨interior V ∩ O, inter_mem (interior_mem_nhds.2 hV) (hO.mem_nhds hxO), ?_⟩
    filter_upwards [hn] with n hn
    rw [setLIntegral_congr_fun (isOpen_interior.inter hO).measurableSet
      fun y hy => congrArg ENNReal.ofReal (h2 n hy.2).2]
    exact (lintegral_mono_set (inter_subset_left.trans interior_subset)).trans hn
  · obtain ⟨V, hV, hn⟩ := h.tendsto
    refine ⟨interior V ∩ O, inter_mem (interior_mem_nhds.2 hV) (hO.mem_nhds hxO), fun q hq => ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hn q hq)
      (fun _ => zero_le) fun n => ?_
    dsimp only
    rw [eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem (isOpen_interior.inter hO).measurableSet
      fun y hy => (h2 n hy.2).1)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (inter_subset_left.trans interior_subset)
      le_rfl)

/-- **Filling in bubbles** at points where the connections become anti-self-dual. -/
theorem exists_pair_of_finite {ρ : κ → ℝ} (hρ : Tendsto ρ l atTop) (hA : ∀ n, F.IsConnection (A n))
    {S : Set M} (hS : S.Finite) (hx : ∀ x ∈ S, ¬IsClopenOnStrata I {x})
    (hann : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ x ∈ S, ∀ ν : ℝ, 0 < ν → ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V \ W, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ν * √(F.energyDensity (A n) y))
    (hF : ∀ x ∈ S, ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n))) p (T.volume.restrict V)) l (𝓝 0))
    {N : Set M} (hN : N ∈ 𝓝ˢ S) :
    ∃ (O : Set M) (v : κ → M → ℍ[ℝ]) (A' : κ → M → FormSpace), IsOpen O ∧ S ⊆ O ∧ O ⊆ N ∧
      (∀ n, F.IsConnection (A' n)) ∧
      (∀ W ∈ 𝓝ˢ S, ∀ᶠ n in l, ∀ y ∈ O \ W, (F.IsSmoothAt (v n) y ∧ ‖v n y‖ = 1) ∧
        A' n y = F.gaugeTransform (v n) (A n) y) ∧
      (∀ x ∈ S, F.IsCalmAt l A' x) ∧
      ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
        eLpNorm (selfDualForm (F.selfDualCurvature (A' n))) p (T.volume.restrict V)) l (𝓝 0) := by
  classical
  have := hS.fintype
  obtain ⟨V, hV, hVd⟩ := hS.t2_separation
  have hVN (x : S) : V x ∩ N ∈ 𝓝 x.1 :=
    inter_mem ((hV x).2.mem_nhds (hV x).1) (mem_nhdsSet_iff_forall.1 hN x x.2)
  choose O v A' hO hxO hON hA' hvA using fun x : S => exists_isFilled hρ hA (hx x x.2) (hann x x.2)
    (hΛ x x.2) (hF x x.2) (hVN x)
  have hne {x y : S} (hxy : y ≠ x) {z : M} (hz : z ∈ O x) : z ∉ V y ∩ N := fun hz' =>
    disjoint_left.1 (hVd y.2 x.2 fun h => hxy (Subtype.ext h)) hz'.1 (hON x hz).1
  have key (x : S) : F.IsFilled l A x (O x)
      (fun n z => ∑ y : S, (V y ∩ N).indicator (v y n) z) (fun n => ∑ y : S, A' y n) := by
    refine (hvA x).congr (hO x) (hxO x) (fun n z hz => ?_) fun n z hz => ?_
    · exact (Finset.sum_eq_single x (fun y _ hy => indicator_of_notMem (hne hy hz) _)
        fun h => absurd (Finset.mem_univ x) h).trans (indicator_of_mem (hON x hz) _)
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_single x (fun y _ hy => (hA' y n).2 z (hne hy hz))
        fun h => absurd (Finset.mem_univ x) h
  refine ⟨⋃ x, O x, fun n z => ∑ y : S, (V y ∩ N).indicator (v y n) z, _, isOpen_iUnion hO,
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩, iUnion_subset fun x y hy => (hON x hy).2,
    fun n => Finset.sum_induction _ F.IsConnection
      (fun _ _ h1 h2 => h1.add h2) isConnection_zero fun x _ => (hA' x n).1, fun W hW => ?_,
    fun x hx => (key ⟨x, hx⟩).isCalmAt, fun x hx => (key ⟨x, hx⟩).tendsto⟩
  filter_upwards [eventually_all.2 fun x : S => (key x).eventually W
    (mem_nhdsSet_iff_forall.1 hW x x.2)] with n hn y hy
  obtain ⟨x, hx⟩ := mem_iUnion.1 hy.1
  exact hn x y ⟨hx, hy.2⟩

end QuaternionBundle

end FurtherProofs.Orbifold
