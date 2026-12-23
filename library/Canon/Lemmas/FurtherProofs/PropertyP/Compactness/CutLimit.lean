/-
Limits of families of connections whose energy is cut off where it concentrates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RestrictLimit
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Families whose energy is cut off

The energy of a family of connections concentrates at finitely many points and escapes along the
ends. The connections are changed near these points and far out, with less and less energy and error
there. The changed connections converge to a solution modulo gauge transformations.

## Main definition

* `FurtherProofs.PropertyP.IsCutNear he P A A' B Z K ε`: the connection `A` is cut off on `Z`, and
  the result `A'` is close to `B`.

## Main results

* `FurtherProofs.PropertyP.HasQuietEnds.exists_isCutNear`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}

omit [SigmaCompactSpace M] in
/-- The energy of a changed connection. -/
theorem IsCut.setLIntegral_le {A A' : Fin 4 → M → ℍ[ℝ]} {Z : Set M} {η : ℝ≥0∞}
    (h : IsCut he P A A' Z η) (hA : IsConnection I q A) (V : Set M) :
    ∫⁻ x in V, ENNReal.ofReal (energyDensity he A' x) ∂frameVolume e ≤
      ∫⁻ x in V \ Z, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e + η := by
  refine (lintegral_mono_set (subset_sdiff_union V Z)).trans ((lintegral_union_le _ _ _).trans
    (add_le_add ?_ h.lintegral_le))
  refine setLIntegral_mono (hA.continuous_energyDensity (he := he)).measurable.ennreal_ofReal
    fun x hx => ?_
  rw [h.energyDensity_eq hA hx.2]

/-- The connection `A` is cut off on the set `Z`, and the result `A'` solves the perturbed equation
of anti-self-duality up to `ε` and is within `ε` of `B` modulo gauge transformations. -/
structure IsCutNear (he : IsLocalFrameOn I E₄ ∞ e univ) (P : Perturbation (I := I) e q)
    (A A' B : Fin 4 → M → ℍ[ℝ]) (Z K : Set M) (ε : ℝ≥0∞) : Prop extends
    IsCut he P A A' Z ε where
  integrable : Integrable (energyDensity he A') (frameVolume e)
  exists_norm_le : ∃ C : ℝ, ∀ i x, ‖selfDualCurvature he A' i x‖ ≤ C
  eLpNorm_error_le : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), eLpNorm
    (selfDualForm (selfDualCurvature he A' + P.toFun A')) p (frameVolume e) ≤ ε
  exists_isClose : ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g A') B ε

variable [Fintype G] {κ : Type*} {A : κ → Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}
  {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}

/-- **Families whose energy is cut off where it concentrates** converge to a solution. -/
theorem HasQuietEnds.exists_isCutNear (hQ : HasQuietEnds he P τ 𝓑) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) {l : Ultrafilter κ} (hA : ∀ n, IsConnection I q (A n))
    {C : ℝ≥0}
    (hC : ∀ᶠ n in l, ∫⁻ x, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e ≤ C)
    {S : Set M} (hS : S.Finite) (hE : ∀ x ∉ S, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    {Λ : ℝ} (hΛ : ∀ x ∉ S, ∃ V ∈ 𝓝 x,
      (∀ᶠ n in l, ∀ y ∈ V, ∀ i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ) ∧
      ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
        (selfDualForm (selfDualCurvature he (A n) + P.toFun (A n))) p
        ((frameVolume e).restrict V)) l (𝓝 0))
    {Z : ℕ → Set M} (hZ : ∀ m, IsCompact (interior (Z m))ᶜ) (hSZ : ∀ m, S ⊆ interior (Z m))
    (hZS : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∀ᶠ m in atTop, Disjoint V (Z m)) {η : ℕ → ℝ≥0}
    (hη : Tendsto η atTop (𝓝 0)) {t : ℝ≥0 → ℝ}
    (h : ∀ m, ∀ᶠ n in l, ∃ A', IsCut he P (A n) A' (Z m) (η m) ∧
      (∀ δ, η m ≤ δ → IsQuiet he q τ 𝓑 A' (t δ) δ) ∧
      ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0) :
    ∃ B, IsSolution he P B ∧ (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) ∧ (∃ C, HasGap (I := I) e q B C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∃ᶠ m in atTop, ∀ᶠ n in l, ∃ A',
        IsCutNear he P (A n) A' B (Z m) K ε ∧ ∀ δ : ℝ≥0, ε ≤ δ → IsQuiet he q τ 𝓑 A' (t δ) δ := by
  classical
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  set r : ℕ → κ → (Fin 4 → M → ℍ[ℝ]) → Prop := fun m n A' => IsCut he P (A n) A' (Z m) (η m) ∧
      (∀ δ, η m ≤ δ → IsQuiet he q τ 𝓑 A' (t δ) δ) ∧
      ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0 with hr
  have hex : ∀ m n, ∃ A', IsConnection I q A' ∧ ((∃ A', r m n A') → r m n A') := fun m n => by
    by_cases h : ∃ A', r m n A'
    · exact h.imp fun A' h' => ⟨h'.1.isConnection, fun _ => h'⟩
    · exact ⟨A n, hA n, fun h' => absurd h' h⟩
  choose A' hA' hrA' using hex
  replace h : ∀ m, ∀ᶠ n in l, r m n (A' m n) := fun m => (h m).mono (hrA' m)
  -- the ultrafilter
  set l' : Ultrafilter (ℕ × κ) := (hyperfilter ℕ).bind fun m => l.map (Prod.mk m) with hl'
  have hl : ∀ {p : ℕ × κ → Prop}, (∀ᶠ k in l', p k) ↔
      ∀ᶠ m in hyperfilter ℕ, ∀ᶠ n in l, p (m, n) := Iff.rfl
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq
    Nat.cofinite_eq_atTop
  have hη' : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ m in atTop, (η m : ℝ≥0∞) ≤ ε := fun ε hε =>
    ((ENNReal.tendsto_coe.2 hη).eventually (ge_mem_nhds (by simpa using hε)))
  have hint : ∀ᶠ k : ℕ × κ in l', Integrable (energyDensity he (A' k.1 k.2)) (frameVolume e) := by
    refine hl.2 (Eventually.of_forall fun m => ?_)
    filter_upwards [h m, hC] with n hn hn'
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hA' m n).continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (ne_top_of_le_ne_top
        (b := (C : ℝ≥0∞) + η m) (by simp) ?_)
    rw [← setLIntegral_univ]
    exact (hn.1.setLIntegral_le (hA n) univ).trans (add_le_add ((setLIntegral_le_lintegral _
      _).trans hn') le_rfl)
  have herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun k : ℕ × κ => eLpNorm (selfDualForm
      (selfDualCurvature he (A' k.1 k.2) + P.toFun (A' k.1 k.2))) p (frameVolume e)) l' (𝓝 0) := by
    intro p hp
    have hp1 := one_le_and_ne_top hp
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => hl.2 (Eventually.filter_mono hle ?_)
    filter_upwards [hη' (ε / 2) (ENNReal.half_pos hε.ne')] with m hm
    have h1 := tendsto_eLpNorm_restrict hp1.1 hp1.2 (hZ m) fun x hx =>
      (hΛ x fun hxS => hx (hSZ m hxS)).imp fun V h => ⟨h.1, h.2.2 p hp⟩
    filter_upwards [h m, ENNReal.tendsto_nhds_zero.1 h1 (ε / 2) (ENNReal.half_pos hε.ne')]
      with n hn hn'
    have h2 := hn.1.eLpNorm_restrict_le p hp univ
    rw [Measure.restrict_univ] at h2
    refine h2.trans ((add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono
      (fun x hx => ?_) le_rfl)).trans hn') hm).trans_eq (ENNReal.add_halves ε))
    exact fun h => hx.2 (interior_subset h)
  refine (hQ.exists_isSolution_isClose ht hχ hτ hτG hN₀ hC₁ (l := l')
    (A := fun k : ℕ × κ => A' k.1 k.2) (fun k => hA' k.1 k.2) hint ?_ hS ?_ ?_ ?_ herr).imp
      fun B ⟨hB, hBb, hBg, hBc⟩ => ⟨hB, hBb, hBg, fun ε hε => ?_⟩
  · intro x ε hε
    obtain ⟨V, hV, hVn⟩ : ∃ V ∈ 𝓝 x, ∀ m, ∀ᶠ n in l, ∫⁻ y in V \ Z m,
        ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal (ε / 2) := by
      by_cases hx : x ∈ S
      · obtain ⟨V, hV, hVn⟩ := exists_nhds_forall_measure_sdiff_le (μ := fun n =>
          (frameVolume e).withDensity fun y => ENNReal.ofReal (energyDensity he (A n) y)) (l := l)
          (C := C) (by simpa using hC) x (ENNReal.ofReal_pos.2 (half_pos hε))
        exact ⟨V, hV, fun m => (hVn (Z m) (mem_interior_iff_mem_nhds.1 (hSZ m hx))).mono
          fun n hn => (withDensity_apply_le _ _).trans hn⟩
      · obtain ⟨V, hV, hVn⟩ := hE x hx (ε / 2) (half_pos hε)
        exact ⟨V, hV, fun m => hVn.mono fun n hn => (lintegral_mono_set sdiff_subset).trans hn⟩
    refine ⟨V, hV, hl.2 (Eventually.filter_mono hle ?_)⟩
    filter_upwards [hη' _ (ENNReal.ofReal_pos.2 (half_pos hε))] with m hm
    filter_upwards [h m, hVn m] with n hn hn'
    refine (hn.1.setLIntegral_le (hA n) V).trans ((add_le_add hn' hm).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · intro x hx
    obtain ⟨V, hV, hVn, -⟩ := hΛ x hx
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
    have h1 : ∀ᶠ k : ℕ × κ in l', ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), eLpNorm (selfDualForm
        (selfDualCurvature he (A' k.1 k.2) + P.toFun (A' k.1 k.2))) p (frameVolume e) ≤ ε :=
      (eventually_all_finite (by simp)).2 fun p hp => ENNReal.tendsto_nhds_zero.1 (herr p hp) ε hε
    refine ⟨K, hK, Filter.Frequently.filter_mono ?_ hle⟩
    refine ((hl.1 (hKn.and (hint.and h1))).and ((hη' ε hε).filter_mono hle)).frequently.mono
      fun m ⟨hm, hm'⟩ => ?_
    filter_upwards [hm, h m] with n ⟨hn, hn1, hn2⟩ hn'
    have h2 : ∀ δ : ℝ≥0, ε ≤ δ → IsQuiet he q τ 𝓑 (A' m n) (t δ) δ := fun δ hδ =>
      hn'.2.1 δ (ENNReal.coe_le_coe.1 (hm'.trans hδ))
    exact ⟨A' m n, { hn'.1.mono hm' with
      integrable := hn1
      exists_norm_le := (hn'.2.1 _ le_rfl).exists_norm_selfDualCurvature_le (hA' m n)
        (hτ.isCompact_le _)
      eLpNorm_error_le := hn2
      exists_isClose := hn }, h2⟩

end FurtherProofs.PropertyP
