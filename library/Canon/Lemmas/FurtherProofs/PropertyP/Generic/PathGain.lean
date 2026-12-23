/-
The averages over the paths of a family improve integrability.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathSobolev
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Sweep

/-!
# Averages over the paths and integrability

The averages over the paths of a family of the size of a form belong to `L⁶` if the form and its
derivatives are square integrable.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_eLpNorm_sweep_six_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace PathFamily

variable (γ : PathFamily e G)

/-- Integrals over a compact set of coordinates are bounded by integrals over the manifold. -/
theorem exists_setLIntegral_coord_le (he : IsLocalFrameOn I E ∞ e univ) {K : Set (Fin 4 → ℝ)}
    (hK : IsCompact K) (hKf : K ⊆ γ.domain) : ∃ N : ℝ≥0, ∀ v : M → ℝ≥0∞, Measurable v →
      ∫⁻ z in K, v (γ.coord z) ≤ N * ∫⁻ x, v x ∂frameVolume e := by
  have hs : ∀ p : ℝ × (Fin 4 → ℝ), HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 4 → ℝ)) I (fun p => γ.coord p.2) p
      ((mfderiv 𝓘(ℝ, Fin 4 → ℝ) I γ.coord p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ))) :=
    fun p => ((γ.contMDiff_coord p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      hasFDerivAt_snd.hasMFDerivAt
  obtain ⟨N, hN⟩ := exists_setLIntegral_comp_le volume he (Φ := fun p : ℝ × (Fin 4 → ℝ) =>
    γ.coord p.2) ((isCompact_singleton (x := (0 : ℝ))).prod hK)
    (fun p _ => ((γ.contMDiff_coord.comp contDiff_snd.contMDiff) p).of_le (by simp)) fun p hp => by
      rw [(hs p).mfderiv]
      exact γ.bijective_mfderiv_coord he (hKf hp.2)
  exact ⟨N, fun v hv => by simpa using hN 0 v hv⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] in
/-- A form in coordinates: its derivatives are bounded by the jet. -/
theorem exists_hasFDerivAt_coord {z : Fin 4 → ℝ} (hz : z ∈ γ.domain) {B : ℝ≥0}
    (hB : ∀ i k, ‖γ.matrix z i k‖ₑ ≤ B) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) (j : Fin 4) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] ℍ[ℝ], HasFDerivAt (fun z => a j (γ.coord z)) D z ∧
      ∀ i, ‖D (Pi.single i 1)‖ₑ ≤ B * jetSize e a (γ.coord z) := by
  obtain ⟨D, hD, hDi⟩ : ∃ D : (Fin 4 → ℝ) →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun z => a j (γ.coord z)) D z ∧ ∀ i, D (Pi.single i 1) =
        ∑ k, γ.matrix z i k • frameDeriv e k (a j) (γ.coord z) := by
    refine ⟨_, (((ha j).mdifferentiable (by simp) (γ.coord z)).hasMFDerivAt.comp z
      ((γ.contMDiff_coord z).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt, fun i => ?_⟩
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (a j) (γ.coord z)) (γ.mfderiv_coord hz i)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  refine ⟨D, hD, fun i => ?_⟩
  rw [hDi]
  refine ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_right le_add_self _))
  rw [enorm_smul]
  exact mul_le_mul' (hB i k) (Finset.single_le_sum
    (f := fun j => ‖frameDeriv e k (a j) (γ.coord z)‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ j))

/-- **The averages of a form with square integrable derivatives** belong to `L⁶`. -/
theorem exists_eLpNorm_sweep_six_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ≥0, ∀ a : Fin 4 → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
      eLpNorm (γ.sweep (formSize a)) 6 (frameVolume e) ≤
        C * eLpNorm (jetSize e a) 2 (frameVolume e) := by
  set K : Set (Fin 4 → ℝ) :=
    (fun z : ℝ × (Fin 4 → ℝ) => z.2 + γ.path z.1) '' Icc (0 : ℝ) 1 ×ˢ closure γ.box with hK
  have hKc : IsCompact K := (isCompact_Icc.prod γ.isBounded_box.isCompact_closure).image
    (continuous_snd.add (γ.contDiff_path.continuous.comp continuous_fst))
  have hKf : K ⊆ γ.domain := by
    rintro _ ⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩
    exact γ.add_path_mem hp hs
  obtain ⟨U, hU, hKU, hUf, hUc⟩ := exists_open_between_and_isCompact_closure hKc γ.isOpen_domain hKf
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, Fin 4 → ℝ)
    (n := (⊤ : ℕ∞)) hU.isClosed_compl hKc.isClosed (disjoint_compl_left_iff_subset.2 hKU)
  have hsupp : tsupport χ ⊆ closure U := closure_mono fun z hz => by
    by_contra h
    exact hz (hχ0 h)
  have hχc : HasCompactSupport χ := hUc.of_isClosed_subset (isClosed_tsupport χ) hsupp
  obtain ⟨R, hR⟩ := γ.isBounded_box.subset_closedBall (0 : Fin 4 → ℝ)
  obtain ⟨C, hC⟩ := exists_eLpNorm_path_cut_le (V := ℍ[ℝ])
    (γ.contDiff_path.of_le (mod_cast le_top)) (fun s hs => γ.deriv_path_ne_zero hs) R (χ := χ)
    (χ.contMDiff.contDiff.of_le (mod_cast le_top)) hχc
  obtain ⟨N, hN⟩ := γ.exists_setLIntegral_coord_le he hχc (hsupp.trans hUf)
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ≥0, 1 ≤ B ∧ ∀ z ∈ tsupport χ, ∀ i k, ‖γ.matrix z i k‖ₑ ≤ B := by
    obtain ⟨b, hb⟩ := hχc.exists_bound_of_continuousOn (f := fun z i k => γ.matrix z i k)
      (continuous_pi fun i => continuous_pi fun k =>
        (γ.contDiff_matrix i k).continuous).continuousOn
    refine ⟨max 1 b.toNNReal, le_max_left _ _, fun z hz i k => ?_⟩
    rw [← ofReal_norm]
    exact ENNReal.coe_le_coe.2 (le_max_of_le_right (Real.toNNReal_le_toNNReal
      ((norm_le_pi_norm (fun k => γ.matrix z i k) k).trans
        ((norm_le_pi_norm (fun i k => γ.matrix z i k) i).trans (hb z hz)))))
  obtain ⟨C₀, hC₀⟩ := γ.exists_eLpNorm_sweep_le_box he
  refine ⟨C₀ * (4 * C * (B * N ^ (1 / 2 : ℝ))), fun a ha => ?_⟩
  have hd : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i (a j)) := fun i j =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) (ha j)
  have hform : Measurable (formSize a) :=
    Finset.measurable_sum _ fun j _ => (ha j).continuous.enorm.measurable
  have hjet : Measurable (jetSize e a) := hform.add (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => (hd i j).continuous.enorm.measurable)
  have h1 : ∀ j, eLpNorm (fun p => ∫⁻ s in Icc (0 : ℝ) 1, ‖χ (p + γ.path s) •
      a j (γ.coord (p + γ.path s))‖ₑ) 6 (volume.restrict (Metric.closedBall 0 R)) ≤
        C * eLpNorm (fun z => B * jetSize e a (γ.coord z)) 2 (volume.restrict (tsupport χ)) :=
    fun j => hC (fun z => a j (γ.coord z)) (fun z => B * jetSize e a (γ.coord z))
      (((ha j).comp γ.contMDiff_coord).contDiff.of_le (mod_cast le_top))
      (fun z _ => (Finset.single_le_sum (f := fun j => ‖a j (γ.coord z)‖ₑ) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans (le_self_add.trans (le_mul_of_one_le_left' (mod_cast hB1))))
      fun z hz => γ.exists_hasFDerivAt_coord (hUf (hsupp hz)) (hB z hz) ha j
  have h2 : eLpNorm (fun z => B * jetSize e a (γ.coord z)) 2 (volume.restrict (tsupport χ)) ≤
      B * N ^ (1 / 2 : ℝ) * eLpNorm (jetSize e a) 2 (frameVolume e) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := B)
      (g := fun z => jetSize e a (γ.coord z)) (ae_of_all _ fun z => le_rfl) 2).trans ?_
    rw [ENNReal.smul_def, smul_eq_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [enorm_eq_self]
    exact ENNReal.rpow_le_rpow (hN _ (hjet.pow_const _)) (by norm_num)
  have h3 : ∀ j, Measurable fun p => ∫⁻ s in Icc (0 : ℝ) 1, ‖χ (p + γ.path s) •
      a j (γ.coord (p + γ.path s))‖ₑ := fun j => by
    have h4 : Continuous fun z : ℝ × (Fin 4 → ℝ) => z.2 + γ.path z.1 :=
      continuous_snd.add (γ.contDiff_path.continuous.comp continuous_fst)
    exact ((χ.contMDiff.continuous.comp h4).smul ((ha j).continuous.comp
      (γ.contMDiff_coord.continuous.comp h4))).enorm.measurable.lintegral_prod_left'
  refine (hC₀ _ 6 hform (by norm_num)).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  have h5 : (fun p => ∫⁻ s in Icc (0 : ℝ) 1, formSize a (γ.point (s, p)))
      =ᵐ[volume.restrict γ.box] ∑ j, fun p => ∫⁻ s in Icc (0 : ℝ) 1, ‖χ (p + γ.path s) •
        a j (γ.coord (p + γ.path s))‖ₑ := by
    filter_upwards [ae_restrict_mem γ.isOpen_box.measurableSet] with p hp
    rw [Finset.sum_apply, ← lintegral_finsetSum]
    · refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have h6 : χ (p + γ.path s) = 1 := hχ1 ⟨(s, p), ⟨hs, subset_closure hp⟩, rfl⟩
      rw [h6, one_smul]
      rfl
    · intro j _
      have h4 : Continuous fun s : ℝ => p + γ.path s :=
        continuous_const.add γ.contDiff_path.continuous
      exact ((χ.contMDiff.continuous.comp h4).smul ((ha j).continuous.comp
        (γ.contMDiff_coord.continuous.comp h4))).enorm.measurable
  rw [eLpNorm_congr_ae h5]
  refine (eLpNorm_sum_le (fun j _ => (h3 j).aestronglyMeasurable) (by norm_num)).trans ?_
  refine (Finset.sum_le_sum fun j _ => ((eLpNorm_mono_measure _
    (Measure.restrict_mono hR le_rfl)).trans (h1 j)).trans (mul_le_mul_right h2 _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  simp only [Nat.cast_ofNat, ENNReal.coe_ofNat]
  ring

end PathFamily

end FurtherProofs.PropertyP
