/-
Limits of families of connections whose energy is cut off where it concentrates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuietLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.SmallCutoff
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Concentration

/-!
# Families whose energy is cut off

The energy of a family of connections concentrates at finitely many points and escapes along the
ends. The connections are changed near these points and far out, with less and less energy and error
there. The changed connections converge to a solution modulo gauge transformations.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.IsCutNear P τ A A' B Z K ε`: the connection `A` is cut
  off on `Z`, and the result `A'` is close to `B`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.HasQuietEnds.exists_isCutNear`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- Points have small neighbourhoods. -/
theorem MetricFrame.exists_volume_le (T : MetricFrame I M 4) (x : M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 x, T.volume V ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ^ 2 ≤ ε := by
    refine ⟨min 1 ε, lt_min one_pos hε, ?_⟩
    rw [sq]
    exact (mul_le_mul' (min_le_left _ _) (min_le_right _ _)).trans_eq (one_mul ε)
  obtain ⟨Y, S, c, -, hYx, hS, -, hYS, hc, -, hSε⟩ := T.exists_small_cutoff univ_mem (x := x) hδ
  refine ⟨S, hYx.mono fun y hy => ?_, ?_⟩
  · by_contra h
    exact zero_ne_one (hy.symm.trans (hYS y h))
  · have h1 := hSε 2 (by simp)
    rw [eLpNorm_indicator_const hS (by simp) (by simp)] at h1
    have h2 : T.volume S ^ (1 / 2 : ℝ) ≤ δ := by
      refine le_trans ?_ h1
      simp only [ENNReal.toReal_ofNat]
      refine le_mul_of_one_le_left zero_le ?_
      rw [Real.enorm_eq_ofReal (zero_le_one.trans hc)]
      exact ENNReal.one_le_ofReal.2 hc
    refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ zero_le h2 2).trans hδε)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num

variable {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {τ : M → ℝ} {P : Perturbation F}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The left side of the equation is a smooth section. -/
theorem Perturbation.isSmooth_equation (P : Perturbation F) {A : M → FormSpace}
    (hA : F.IsConnection A) : F.values.IsSmooth (P.equation A) :=
  (F.isSmooth_selfDualCurvature hA.1).add (P.isSmooth hA)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The perturbed equation bounds the energy where little of it counts. -/
theorem Perturbation.setLIntegral_energyDensity_le (P : Perturbation F) {A : M → FormSpace}
    (hA : F.IsConnection A) (τ : M → ℝ) (V : Set M) :
    ∫⁻ x in V, ENNReal.ofReal (F.energyDensity A x) ∂T.volume ≤
      3 * ∫⁻ x in V, F.endDensity τ A x ∂T.volume +
        (4 * eLpNorm (P.equation A) 2 (T.volume.restrict V) ^ 2 +
          4 * P.bound ^ 2 * T.volume V) := by
  have h1 (x : M) : ENNReal.ofReal (∑ i, ‖F.selfDualCurvature A i x‖ ^ 2) ≤
      2 * ‖P.equation A x‖ₑ ^ 2 + 2 * P.bound ^ 2 := by
    have h2 : ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 =
        ‖P.equation A x - P.toFun A x‖ ^ 2 := by
      simp [equation, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, selfDualForm]
    have h3 : ‖P.toFun A x‖ ≤ P.bound := NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hA))
    have h4 : ‖P.equation A x - P.toFun A x‖ ^ 2 ≤ 2 * ‖P.equation A x‖ ^ 2 + 2 * P.bound ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (P.equation A x) (P.toFun A x)) 2,
        pow_le_pow_left₀ (norm_nonneg _) h3 2, sq_nonneg (‖P.equation A x‖ - ‖P.toFun A x‖)]
    rw [h2]
    refine (ENNReal.ofReal_le_ofReal h4).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ofReal_norm, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_ofNat]
  have hm : Measurable fun x => ‖P.equation A x‖ₑ ^ 2 :=
    ((P.isSmooth_equation hA).stronglyMeasurable.enorm).pow_const 2
  have h2 : eLpNorm (P.equation A) 2 (T.volume.restrict V) ^ 2 =
      ∫⁻ x in V, ‖P.equation A x‖ₑ ^ 2 ∂T.volume := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (f := P.equation A)
      (μ := T.volume.restrict V)
    simpa using h
  calc _ ≤ ∫⁻ x in V, (3 * F.endDensity τ A x +
        (4 * ‖P.equation A x‖ₑ ^ 2 + 4 * P.bound ^ 2)) ∂T.volume := by
        refine lintegral_mono fun x => (QuaternionBundle.energyDensity_le τ A x).trans ?_
        refine add_le_add le_rfl ((mul_le_mul' le_rfl (h1 x)).trans_eq ?_)
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        norm_num
    _ = _ := by
        rw [lintegral_add_right _ ((hm.const_mul _).add_const _),
          lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ (by simp), setLIntegral_const, h2]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The energy of a changed connection. -/
theorem QuaternionBundle.IsCut.setLIntegral_le [BoundarylessManifold I M] {V : Type*}
    [NormedAddCommGroup V] {D : (M → FormSpace) → M → ℝ≥0∞} (hD : F.IsEnergyPart D)
    {Φ : (M → FormSpace) → M → V} {A A' : M → FormSpace} {Z : Set M} {η : ℝ≥0∞}
    (h : F.IsCut D Φ A A' Z η) (hA : F.IsConnection A) {U : Set M} (hU : MeasurableSet U) :
    ∫⁻ x in U, D A' x ∂T.volume ≤ ∫⁻ x in U \ Z, D A x ∂T.volume + η := by
  refine (lintegral_mono_set (subset_sdiff_union U Z)).trans ((lintegral_union_le _ _ _).trans
    (add_le_add (le_of_eq ?_) h.lintegral_le))
  refine setLIntegral_congr_fun (hU.diff h.isClosed.measurableSet) fun x hx => ?_
  obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx.2
  exact hD.eq_of_curvature_eq hv h1

/-- The connection `A` is cut off on the set `Z`, and the result `A'` solves the perturbed equation
of anti-self-duality up to `ε` and is within `ε` of `B` modulo gauge transformations. -/
structure Perturbation.IsCutNear (P : Perturbation F) (τ : M → ℝ) (A A' B : M → FormSpace)
    (Z K : Set M) (ε : ℝ≥0∞) : Prop extends F.IsCut (F.endDensity τ) P.equation A A' Z ε where
  exists_norm_le : ∃ C : ℝ, ∀ i x, ‖F.selfDualCurvature A' i x‖ ≤ C
  eLpNorm_error_le : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), eLpNorm (P.equation A') p T.volume ≤ ε
  exists_isClose : ∃ g ∈ F.gaugeGroup, T.IsClose K (F.gaugeTransform g A') B ε

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ]
  {Φ : κ → T.End J} {𝓠 : Set (Perturbation F)} {𝓑 : Set (M → FormSpace)}

/-- **Families whose energy is cut off where it concentrates** converge to a solution. -/
theorem Perturbation.HasQuietEnds.exists_isCutNear (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (hΦ : IsEndSystem τ Φ) (hE₄ : finrank ℝ E = 4) {N : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) {ι : Type*} {l : Ultrafilter ι}
    {A : ι → M → FormSpace} (hA : ∀ n, F.IsConnection (A n)) {C : ℝ≥0}
    (hC : ∀ᶠ n in l, ∫⁻ x, F.endDensity τ (A n) x ∂T.volume ≤ C)
    {S : Set M} (hS : S.Finite) (hE : ∀ x ∉ S, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, F.endDensity τ (A n) y ∂T.volume ≤ ENNReal.ofReal ε)
    {Λ : ℝ} (hΛ : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i, ‖F.selfDualCurvature (A n) i y‖ ≤ Λ)
    {Z : ℕ → Set M} (hZ : ∀ m, ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n =>
      eLpNorm (P.equation (A n)) p (T.volume.restrict (interior (Z m))ᶜ)) l (𝓝 0))
    (hSZ : ∀ m, S ⊆ interior (Z m))
    (hZS : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∀ᶠ m in atTop, Disjoint V (Z m)) {η : ℕ → ℝ≥0}
    (hη : Tendsto η atTop (𝓝 0)) {t : ℝ≥0 → ℝ}
    (h : ∀ m, ∀ᶠ n in l, ∃ A', F.IsCut (F.endDensity τ) P.equation (A n) A' (Z m) (η m) ∧
      (∀ δ, η m ≤ δ → F.IsQuiet 𝓑 A' {x | t δ < τ x} δ) ∧
      ∃ R, ∀ x, R < τ x → P.equation A' x = 0) :
    ∃ B, F.IsSolution P.toFun B ∧ (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K) ∧ (∃ C, F.HasGap B C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∃ᶠ m in atTop, ∀ᶠ n in l, ∃ A',
        P.IsCutNear τ (A n) A' B (Z m) K ε ∧
          ∀ δ : ℝ≥0, ε ≤ δ → F.IsQuiet 𝓑 A' {x | t δ < τ x} δ := by
  classical
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hD := F.isEnergyPart_endDensity τ
  set r : ℕ → ι → (M → FormSpace) → Prop := fun m n A' =>
    F.IsCut (F.endDensity τ) P.equation (A n) A' (Z m) (η m) ∧
      (∀ δ, η m ≤ δ → F.IsQuiet 𝓑 A' {x | t δ < τ x} δ) ∧
      ∃ R, ∀ x, R < τ x → P.equation A' x = 0 with hr
  have hex : ∀ m n, ∃ A', F.IsConnection A' ∧ ((∃ A', r m n A') → r m n A') := fun m n => by
    by_cases h : ∃ A', r m n A'
    · exact h.imp fun A' h' => ⟨h'.1.isConnection, fun _ => h'⟩
    · exact ⟨A n, hA n, fun h' => absurd h' h⟩
  choose A' hA' hrA' using hex
  replace h : ∀ m, ∀ᶠ n in l, r m n (A' m n) := fun m => (h m).mono (hrA' m)
  -- the ultrafilter
  set l' : Ultrafilter (ℕ × ι) := (hyperfilter ℕ).bind fun m => l.map (Prod.mk m) with hl'
  have hl : ∀ {p : ℕ × ι → Prop}, (∀ᶠ k in l', p k) ↔
      ∀ᶠ m in hyperfilter ℕ, ∀ᶠ n in l, p (m, n) := Iff.rfl
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq
    Nat.cofinite_eq_atTop
  have hη' : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ m in atTop, (η m : ℝ≥0∞) ≤ ε := fun ε hε =>
    ((ENNReal.tendsto_coe.2 hη).eventually (ge_mem_nhds (by simpa using hε)))
  have herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun k : ℕ × ι =>
      eLpNorm (P.equation (A' k.1 k.2)) p T.volume) l' (𝓝 0) := by
    intro p hp
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => hl.2 (Eventually.filter_mono hle ?_)
    filter_upwards [hη' (ε / 2) (ENNReal.half_pos hε.ne')] with m hm
    filter_upwards [h m, ENNReal.tendsto_nhds_zero.1 (hZ m p hp) (ε / 2)
      (ENNReal.half_pos hε.ne')] with n hn hn'
    have h2 := hn.1.eLpNorm_restrict_le p hp univ
    rw [Measure.restrict_univ] at h2
    refine h2.trans ((add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono
      (fun x hx => ?_) le_rfl)).trans hn') hm).trans_eq (ENNReal.add_halves ε))
    exact fun h => hx.2 (interior_subset h)
  refine (hQ.exists_isSolution_isClose hΦ hE₄ hN (l := l')
    (A := fun k : ℕ × ι => A' k.1 k.2) (fun k => hA' k.1 k.2) ?_ hS ?_ ?_ ?_ herr).imp
      fun B ⟨hB, hBb, hBg, hBc⟩ => ⟨hB, hBb, hBg, fun ε hε => ?_⟩
  · intro x ε hε
    -- little energy which counts
    obtain ⟨V, hV, hVn⟩ : ∃ V ∈ 𝓝 x, ∀ m, ∀ᶠ n in l, ∫⁻ y in V \ Z m,
        F.endDensity τ (A n) y ∂T.volume ≤ ENNReal.ofReal (ε / 12) := by
      by_cases hx : x ∈ S
      · obtain ⟨V, hV, hVn⟩ := PropertyP.exists_nhds_forall_measure_sdiff_le (μ := fun n =>
          T.volume.withDensity (F.endDensity τ (A n))) (l := l)
          (C := C) (by simpa using hC) x (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 12))
        exact ⟨V, hV, fun m => (hVn (Z m) (mem_interior_iff_mem_nhds.1 (hSZ m hx))).mono
          fun n hn => (withDensity_apply_le _ _).trans hn⟩
      · obtain ⟨V, hV, hVn⟩ := hE x hx (ε / 12) (by positivity)
        exact ⟨V, hV, fun m => hVn.mono fun n hn => (lintegral_mono_set sdiff_subset).trans hn⟩
    -- a small volume
    obtain ⟨W, hW, hWε⟩ := T.exists_volume_le x
      (ε := ENNReal.ofReal (ε / 4) / (4 * P.bound ^ 2 + 1))
      (ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (by finiteness))
    have h2 : 4 * ENNReal.ofReal (√ε / 4) ^ 2 = ENNReal.ofReal (ε / 4) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num), div_pow, Real.sq_sqrt hε.le]
      congr 1
      ring
    refine ⟨interior (V ∩ W), interior_mem_nhds.2 (inter_mem hV hW), hl.2 ?_⟩
    filter_upwards [hl.1 (ENNReal.tendsto_nhds_zero.1 (herr 2 (by simp)) _
      (ENNReal.ofReal_pos.2 (by positivity : 0 < √ε / 4))), (hη' _ (ENNReal.ofReal_pos.2
        (by positivity : 0 < ε / 12))).filter_mono hle] with m hm hm'
    filter_upwards [hm, h m, hVn m] with n hn hn' hn''
    calc _ ≤ _ := P.setLIntegral_energyDensity_le (hA' m n) τ _
      _ ≤ 3 * (ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12)) +
          (4 * ENNReal.ofReal (√ε / 4) ^ 2 + ENNReal.ofReal (ε / 4)) := by
        gcongr
        · refine (hn'.1.setLIntegral_le hD (hA n) isOpen_interior.measurableSet).trans
            (add_le_add ((lintegral_mono_set ?_).trans hn'') hm')
          exact sdiff_subset_sdiff_left (interior_subset.trans inter_subset_left)
        · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn
        · exact (mul_le_mul' le_self_add ((measure_mono (interior_subset.trans
            inter_subset_right)).trans hWε)).trans ENNReal.mul_div_le
      _ = ENNReal.ofReal ε := by
        rw [h2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 3,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  · intro x hx
    obtain ⟨V, hV, hVn⟩ := hΛ x hx
    obtain ⟨W, hW, hWm⟩ := hZS x hx
    refine ⟨Λ, V ∩ W, inter_mem hV hW, hl.2 (Eventually.filter_mono hle ?_)⟩
    filter_upwards [hWm] with m hm
    filter_upwards [h m, hVn] with n hn hn' y hy i
    rw [hn.1.norm_selfDualCurvature_eq (hA n) (disjoint_left.1 hm hy.2)]
    exact hn' y hy.1 i
  · refine fun δ hδ => ⟨t δ, hl.2 (Eventually.filter_mono hle ?_)⟩
    filter_upwards [hη' δ (ENNReal.coe_pos.2 hδ)] with m hm
    exact (h m).mono fun n hn => hn.2.1 δ (ENNReal.coe_le_coe.1 hm)
  · exact hl.2 (Eventually.of_forall fun m => (h m).mono fun n hn => hn.2.2)
  · obtain ⟨K, hK, hKn⟩ := hBc ε hε
    have h1 : ∀ᶠ k : ℕ × ι in l', ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
        eLpNorm (P.equation (A' k.1 k.2)) p T.volume ≤ ε :=
      (eventually_all_finite (by simp)).2 fun p hp => ENNReal.tendsto_nhds_zero.1 (herr p hp) ε hε
    refine ⟨K, hK, Filter.Frequently.filter_mono ?_ hle⟩
    refine ((hl.1 (hKn.and h1)).and ((hη' ε hε).filter_mono hle)).frequently.mono
      fun m ⟨hm, hm'⟩ => ?_
    filter_upwards [hm, h m] with n ⟨hn, hn2⟩ hn'
    have h2 : ∀ δ : ℝ≥0, ε ≤ δ → F.IsQuiet 𝓑 (A' m n) {x | t δ < τ x} δ := fun δ hδ =>
      hn'.2.1 δ (ENNReal.coe_le_coe.1 (hm'.trans hδ))
    obtain ⟨R, hR⟩ := hn'.2.2
    exact ⟨A' m n, { hn'.1.mono hm' with
      exists_norm_le := P.exists_norm_selfDualCurvature_le (hA' m n) hΦ.isCompact_le hR
      eLpNorm_error_le := hn2
      exists_isClose := hn }, h2⟩

end FurtherProofs.InstantonKnot
