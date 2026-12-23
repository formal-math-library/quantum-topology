/-
Points of an orbifold at which the energy of approximate solutions of the perturbed equation
concentrates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.CutLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.NoConcentration

/-!
# Concentration of energy over orbifolds

A family of connections with bounded energy is considered along an ultrafilter.  It solves the
perturbed equation of anti-self-duality approximately where its energy does not concentrate.  Then
its energy concentrates at finitely many points.

## Main definitions

* `FurtherProofs.Orbifold.Perturbation.IsApproximateSolution P 𝓠 τ l A`: the family `A` along
  `l`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConcentration F τ ε l A S`: the energy
  concentrates at the points of `S`.

## Main results

* `FurtherProofs.Orbifold.exists_isConcentration`: there are finitely many such points.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {τ : M → ℝ}
  {P : Perturbation F} {𝓠 : Set (Perturbation F)}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
/-- Where the self-dual curvature is bounded, up to a small multiple of the curvature, the density
of the energy on the ends bounds the whole energy. -/
theorem QuaternionBundle.energyDensity_le_of_norm_le {A : M → FormSpace} {x : M} {Λ ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 5)
    (h : ∀ i, ‖F.selfDualCurvature A i x‖ ≤ Λ + ε * √(F.energyDensity A x)) :
    ENNReal.ofReal (F.energyDensity A x) ≤
      6 * F.endDensity τ A x + ENNReal.ofReal (24 * Λ ^ 2) := by
  set e := F.energyDensity A x
  have he : 0 ≤ e := F.energyDensity_nonneg A x
  have h1 : ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ≤ 6 * Λ ^ 2 + e / 4 := by
    have h2 (i) := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    have h3 : (ε * √e) ^ 2 ≤ e / 25 := by
      rw [mul_pow, Real.sq_sqrt he]
      nlinarith [pow_le_pow_left₀ hε hε' 2]
    rw [Fin.sum_univ_three]
    nlinarith [h2 0, h2 1, h2 2, sq_nonneg (Λ - ε * √e)]
  have h2 : ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) ≤
      3 * F.endDensity τ A x + ENNReal.ofReal (12 * Λ ^ 2) + ENNReal.ofReal (e / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, add_assoc,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (energyDensity_le τ A x).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 := ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h2
  calc ENNReal.ofReal e = 2 * ENNReal.ofReal (e / 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
    _ ≤ 2 * (3 * F.endDensity τ A x + ENNReal.ofReal (12 * Λ ^ 2)) := by gcongr
    _ = _ := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← mul_assoc]
        norm_num

/-- The connections of the family `A` have bounded energy and solve the perturbed equation of
anti-self-duality better and better near all points where their energy does not concentrate.  The
self-dual curvature is locally bounded, up to small multiples of the curvature.  On every bounded
part of the ends the connections solve one of the equations in `𝓠` after some index. -/
structure Perturbation.IsApproximateSolution (P : Perturbation F) (𝓠 : Set (Perturbation F))
    (τ : M → ℝ) {ι : Type*} (l : Filter ι) (A : ι → M → FormSpace) : Prop where
  isConnection (n : ι) : F.IsConnection (A n)
  exists_energy_le : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity τ (A n) x ∂T.volume ≤ C
  exists_norm_le (x : M) {ε : ℝ} : 0 < ε → ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
    ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε * √(F.energyDensity (A n) y)
  exists_tendsto (x : M) : (∀ δ > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ) →
    ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents,
      Tendsto (fun n => eLpNorm (P.equation (A n)) p (T.volume.restrict V)) l (𝓝 0)
  exists_eq : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in l, ∃ Q ∈ 𝓠, ∀ x, t₀ < τ x → τ x < t →
    Q.equation (A n) x = 0

variable (F) in
/-- The energy of the connections `A n` concentrates at the points of the finite set `S` and nowhere
else, more than `ε` at each. -/
structure QuaternionBundle.IsConcentration (τ : M → ℝ) (ε : ℝ) {ι : Type*} (l : Filter ι)
    (A : ι → M → FormSpace) (S : Set M) : Prop where
  finite : S.Finite
  lt_lintegral : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ᶠ n in l, ENNReal.ofReal ε <
    ∫⁻ y in V, F.endDensity τ (A n) y ∂T.volume
  exists_lintegral_le : ∀ x ∉ S, ∀ δ > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
    ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ
  exists_lintegral_sdiff_le : ∀ x, ∀ δ > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
    ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ

variable [T2Space M] {ν : ℕ}

/-- The whole energy of small sets is bounded by the energy which counts on the ends. -/
private theorem exists_setLIntegral_energyDensity_le {ι : Type*} {l : Filter ι}
    {A : ι → M → FormSpace} {x : M} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 5)
    (h : ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε * √(F.energyDensity (A n) y))
    {V : Set M} (hV : V ∈ 𝓝 x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V' ∈ 𝓝 x, IsOpen V' ∧ V' ⊆ V ∧ ∀ᶠ n in l, ∀ U ⊆ V', MeasurableSet U →
      ∫⁻ y in U, F.endDensity τ (A n) y ∂T.volume ≤ ENNReal.ofReal (δ / 12) →
        ∫⁻ y in U, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ := by
  obtain ⟨Λ, W, hW, hWn⟩ := h
  set K : ℝ≥0∞ := ENNReal.ofReal (24 * Λ ^ 2)
  obtain ⟨W', hW', hWδ⟩ := T.exists_volume_le x (ε := ENNReal.ofReal (δ / 2) / (K + 1))
    (ENNReal.div_pos (ENNReal.ofReal_pos.2 (half_pos hδ)).ne' (by finiteness))
  refine ⟨interior (V ∩ (W ∩ W')), interior_mem_nhds.2 (inter_mem hV (inter_mem hW hW')),
    isOpen_interior, interior_subset.trans inter_subset_left, hWn.mono fun n hn U hU hUm h => ?_⟩
  have hU' := hU.trans interior_subset
  calc _ ≤ _ := setLIntegral_mono' hUm fun y hy => QuaternionBundle.energyDensity_le_of_norm_le
          (τ := τ) hε hε' (hn y (hU' hy).2.1)
    _ = 6 * ∫⁻ y in U, F.endDensity τ (A n) y ∂T.volume + K * T.volume U := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
          setLIntegral_const]
    _ ≤ 6 * ENNReal.ofReal (δ / 12) + ENNReal.ofReal (δ / 2) := by
        refine add_le_add (mul_le_mul' le_rfl h) ?_
        exact (mul_le_mul' le_self_add ((measure_mono (hU'.trans fun y hy => hy.2.2)).trans
          hWδ)).trans ENNReal.mul_div_le
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

variable (F) in
/-- **Little energy which counts on the ends** does not concentrate. -/
private theorem exists_forall_lintegral_le (hM : HasIndexStep ν I M) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 5 ∧ ∀ ε₀ ∈ Ioc 0 ε₁, ∀ {ι : Type*} {l : Filter ι}
      {A : ι → M → FormSpace} {x : M}, (∀ n, F.IsConnection (A n)) →
      (∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
        ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε₀ * √(F.energyDensity (A n) y)) →
      (∃ V ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V, F.endDensity τ (A n) y ∂T.volume ≤ ENNReal.ofReal ε₀) →
      ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε := by
  obtain ⟨ε₂, hε₂, h⟩ := F.exists_forall_energy_le hM
  refine ⟨min (1 / 5) (ε₂ / 12), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun ε₀ ⟨hε₀, hε₀'⟩ {ι l A x} hA hF ⟨V, hV, hVn⟩ => ?_⟩
  obtain ⟨V', hV', hVo, hVV, hVn'⟩ := exists_setLIntegral_energyDensity_le (τ := τ) hε₀.le
    (hε₀'.trans (min_le_left _ _)) hF hV hε₂
  refine h hA ⟨V', hV', ?_⟩ ?_
  · filter_upwards [hVn, hVn'] with n hn hn'
    exact hn' _ subset_rfl hVo.measurableSet ((lintegral_mono_set hVV).trans
      (hn.trans (ENNReal.ofReal_le_ofReal (hε₀'.trans (min_le_right _ _)))))
  · obtain ⟨Λ, V, hV, hVn⟩ := hF
    refine ⟨Λ, V, hV, hVn.mono fun n hn y hy i => (hn y hy i).trans ?_⟩
    gcongr
    linarith [min_le_right (1 / 5) (ε₂ / 12)]

variable (F τ) in
/-- **The energy concentrates at finitely many points.** -/
theorem exists_isConcentration (hM : HasIndexStep ν I M) : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ ∈ Ioc 0 ε₁,
    ∀ {P : Perturbation F} {𝓠 : Set (Perturbation F)} {ι : Type*} {l : Ultrafilter ι}
      {A : ι → M → FormSpace}, P.IsApproximateSolution 𝓠 τ l A →
        ∃ S, F.IsConcentration τ ε₀ l A S := by
  have := OrbifoldSpace.secondCountableTopology_quotient I M
  obtain ⟨ε₁, hε₁, hε₁5, hNC⟩ := exists_forall_lintegral_le (τ := τ) F hM
  refine ⟨ε₁, hε₁, fun ε₀ hε {P 𝓠 ι l A} h => ?_⟩
  have hA := h.isConnection
  obtain ⟨C, hC⟩ := h.exists_energy_le
  set μ : ι → Measure M := fun n => T.volume.withDensity (F.endDensity τ (A n)) with hμ
  have hμC : ∀ᶠ n in l, μ n univ ≤ C := by simpa [hμ] using hC
  refine ⟨{x | ∀ V ∈ 𝓝 x, ¬ ∀ᶠ n in l, μ n V ≤ ENNReal.ofReal ε₀},
    PropertyP.finite_concentration hμC (ENNReal.ofReal_pos.2 hε.1), fun x h V hV => ?_,
    fun x hx => ?_, fun x ε hε' => ?_⟩
  · refine (Ultrafilter.eventually_not.2 (h _ (interior_mem_nhds.2 hV))).mono
      fun n hn => (not_le.1 hn).trans_le ?_
    rw [hμ, withDensity_apply _ isOpen_interior.measurableSet]
    exact lintegral_mono_set interior_subset
  · obtain ⟨V, hV⟩ := not_forall.1 (show ¬ ∀ V, V ∈ 𝓝 x → ¬ _ from hx)
    obtain ⟨hV, hVn⟩ := Classical.not_imp.1 hV
    exact hNC ε₀ hε hA (h.exists_norm_le x hε.1) ⟨V, hV, (not_not.1 hVn).mono fun n hn =>
      (withDensity_apply_le _ _).trans hn⟩
  · obtain ⟨V, hV, hVn⟩ := PropertyP.exists_nhds_forall_measure_sdiff_le hμC x
      (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 12))
    obtain ⟨V', hV', hVo, hVV, hVn'⟩ := exists_setLIntegral_energyDensity_le (τ := τ) hε.1.le
      (hε.2.trans hε₁5) (h.exists_norm_le x hε.1) hV hε'
    refine ⟨V', hV', fun W hW => ?_⟩
    filter_upwards [hVn (interior W) (interior_mem_nhds.2 hW), hVn'] with n hn hn'
    refine (lintegral_mono_set (sdiff_subset_sdiff_right interior_subset)).trans (hn' _
      sdiff_subset (hVo.measurableSet.diff isOpen_interior.measurableSet) ?_)
    exact (lintegral_mono_set (sdiff_subset_sdiff_left hVV)).trans
      ((withDensity_apply_le _ _).trans hn)

end FurtherProofs.Orbifold
