/-
Energy concentrates at the same points for all metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Calm
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.TimeEnergy
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Points without concentration for other metrics

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_lintegral_energyDensity_le`: the energies of
  small sets for two metrics.
* `FurtherProofs.Orbifold.QuaternionBundle.isCalmAt_stretch_iff`: energy which does not
  concentrate for one metric does not concentrate for another one.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_lintegral_sdiff_stretch_le`: energy which
  concentrates at one point.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G : T.Stretch} {K : Set M}

variable (F G) in
/-- **The energies for two metrics** on a compact set. -/
theorem exists_energyDensity_stretch_le (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ x ∈ K,
    ∀ A : M → FormSpace, F.forms.IsSmoothAt A x →
      (F.stretch G).energyDensity (G.components A) x ≤ C * F.energyDensity A x := by
  obtain ⟨C, hC⟩ := G.exists_abs_le hK
  refine ⟨6 * (16 * C.toNNReal ^ 2) ^ 2, fun x hx A hA => ?_⟩
  have h1 (i j : Fin 4) : ‖(F.stretch G).curvature (G.components A) i j x‖ ^ 2 ≤
      (16 * C.toNNReal ^ 2 : ℝ≥0) ^ 2 * F.energyDensity A x := by
    have h2 (i j : Fin 4) : |G.toFun x i j| ≤ C.toNNReal :=
      (hC x hx i j).trans (Real.le_coe_toNNReal C)
    have h3 : ‖(F.stretch G).curvature (G.components A) i j x‖ ≤
        (16 * C.toNNReal ^ 2 : ℝ≥0) * √(F.energyDensity A x) := by
      rw [F.curvature_stretch G hA, PropertyP.rotated]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun l _ => (norm_smul_le _ _).trans (mul_le_mul
          ((abs_mul _ _).trans_le (mul_le_mul (h2 i k) (h2 j l) (abs_nonneg _) C.toNNReal.2))
            (F.norm_curvature_le_sqrt A k l x) (norm_nonneg _) (by positivity)))).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (F.energyDensity_nonneg A x)]
  refine (Finset.sum_le_sum fun i _ => add_le_add (h1 _ _) (h1 _ _)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} {l : Filter ι} {A : ι → M → FormSpace} {x : M}

omit [TopologicalSpace M] [BorelSpace M] in
/-- Integrals of functions and measures which are bounded by each other. -/
private theorem setLIntegral_le_of_le {f g : M → ℝ} {μ ν : Measure M} {c v : ℝ≥0} {U : Set M}
    (hU : MeasurableSet U) (hμ : μ ≤ (v : ℝ≥0∞) • ν) (h : ∀ y ∈ U, f y ≤ c * g y) :
    ∫⁻ y in U, ENNReal.ofReal (f y) ∂μ ≤ (v * c : ℝ≥0) * ∫⁻ y in U, ENNReal.ofReal (g y) ∂ν := by
  refine (setLIntegral_mono' (g := fun y => c * ENNReal.ofReal (g y)) hU fun y hy => ?_).trans
    ((lintegral_mono' (Measure.restrict_mono subset_rfl hμ) le_rfl).trans_eq ?_)
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h y hy)
  · rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul, mul_assoc]

variable (F) in
/-- **The energies of small sets** for two metrics which are equal off a compact set. -/
theorem exists_lintegral_energyDensity_le (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) (x : M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ V ∈ 𝓝 x, ∀ U ⊆ V, MeasurableSet U → ∀ A : M → FormSpace,
      F.IsConnection A →
      ∫⁻ y in U, ENNReal.ofReal ((F.stretch G).energyDensity (G.components A) y)
          ∂(T.stretch G).volume ≤ C * ∫⁻ y in U, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ∧
        ∫⁻ y in U, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ≤
          C * ∫⁻ y in U, ENNReal.ofReal ((F.stretch G).energyDensity (G.components A) y)
            ∂(T.stretch G).volume := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I M
  by_contra hgoal
  obtain ⟨L, hL, hLx⟩ := exists_compact_mem_nhds x
  obtain ⟨c, hc⟩ := F.exists_energyDensity_stretch_le G hL
  obtain ⟨c', hc', h'⟩ := F.exists_energyDensity_le_stretch G hL
  obtain ⟨v, hv, h1, h2⟩ := G.exists_volume_le hK hG
  have h3 : c'.toNNReal = c' := Real.coe_toNNReal _ hc'.le
  refine hgoal ⟨v * max c c'.toNNReal, mul_pos (zero_lt_one.trans_le hv)
    (lt_max_of_lt_right (Real.toNNReal_pos.2 hc')), L, hLx, fun U hU hUm A hA => ⟨?_, ?_⟩⟩
  · exact setLIntegral_le_of_le hUm h1 fun y hy =>
      (hc y (hU hy) A (hA.1.isSmoothAt y)).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 (le_max_left _ _)) (F.energyDensity_nonneg A y))
  · exact setLIntegral_le_of_le hUm h2 fun y hy =>
      (h' y (hU hy) A (hA.1.isSmoothAt y)).trans (mul_le_mul_of_nonneg_right
        (h3.ge.trans (NNReal.coe_le_coe.2 (le_max_right _ _)))
          ((F.stretch G).energyDensity_nonneg _ y))

/-- **Energy which does not concentrate** for one metric does not concentrate for another one. -/
theorem isCalmAt_stretch_iff (hA : ∀ n, F.IsConnection (A n)) (hK : IsCompact K)
    (hG : ∀ x ∉ K, G.toFun x = 1) :
    (F.stretch G).IsCalmAt l (fun n => G.components (A n)) x ↔ F.IsCalmAt l A x := by
  obtain ⟨C, hC, W, hW, h1⟩ := F.exists_lintegral_energyDensity_le hK hG x
  have h2 {f g : ι → M → ℝ≥0∞} {μ ν : Measure M} (h : ∀ n, ∀ U ⊆ W, MeasurableSet U →
      ∫⁻ y in U, f n y ∂μ ≤ C * ∫⁻ y in U, g n y ∂ν) (hg : ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V, g n y ∂ν ≤ ENNReal.ofReal δ) {δ : ℝ} (hδ : 0 < δ) : ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V, f n y ∂μ ≤ ENNReal.ofReal δ := by
    obtain ⟨V, hV, hn⟩ := hg (δ / C) (by positivity)
    refine ⟨interior (W ∩ V), interior_mem_nhds.2 (inter_mem hW hV), hn.mono fun n hn =>
      (h n _ (interior_subset.trans inter_subset_left) isOpen_interior.measurableSet).trans ?_⟩
    refine (mul_le_mul' le_rfl ((lintegral_mono_set
      (interior_subset.trans inter_subset_right)).trans hn)).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      mul_div_cancel₀ _ (by positivity)]
  exact ⟨fun h _ => h2 (fun n U hU hUm => (h1 U hU hUm (A n) (hA n)).2) h,
    fun h _ => h2 (fun n U hU hUm => (h1 U hU hUm (A n) (hA n)).1) h⟩

/-- **Energy which concentrates at `x` only** for one metric, for another one. -/
theorem exists_lintegral_sdiff_stretch_le (hA : ∀ n, F.IsConnection (A n)) (hK : IsCompact K)
    (hG : ∀ x ∉ K, G.toFun x = 1) (h : ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal ((F.stretch G).energyDensity (G.components (A n)) y)
        ∂(T.stretch G).volume ≤ ENNReal.ofReal δ := by
  by_contra hgoal
  obtain ⟨C, hC, V₀, hV₀, h1⟩ := F.exists_lintegral_energyDensity_le hK hG x
  obtain ⟨V, hV, h2⟩ := h (δ / C) (by positivity)
  refine hgoal ⟨interior (V₀ ∩ V), interior_mem_nhds.2 (inter_mem hV₀ hV), fun W hW => ?_⟩
  filter_upwards [h2 _ (interior_mem_nhds.2 hW)] with n hn
  refine ((lintegral_mono_set (sdiff_subset_sdiff_right interior_subset)).trans (h1
    (interior (V₀ ∩ V) \ interior W) (fun y hy => (interior_subset hy.1).1)
      (isOpen_interior.measurableSet.diff isOpen_interior.measurableSet) _ (hA n)).1).trans ?_
  refine (mul_le_mul' le_rfl ((lintegral_mono_set (t := V \ interior W) fun y hy =>
    ⟨(interior_subset hy.1).2, hy.2⟩).trans hn)).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    mul_div_cancel₀ _ (by positivity)]

end FurtherProofs.Orbifold.QuaternionBundle
