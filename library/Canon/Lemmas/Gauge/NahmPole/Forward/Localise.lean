/-
The a priori estimate of the linearisation near a point, up to a term that is compact.
-/
import Canon.Lemmas.Gauge.NahmPole.Forward.Reading
import Canon.Lemmas.Gauge.NahmPole.Forward.Interior
import Canon.Lemmas.Analysis.NahmPole.WeightedSobolevEstimate

/-!
# Local estimates of the linearisation

On a compact subset of the region of a chart with a system of Dirac type, and in a collar of the
boundary with a system with a simple pole, the linearisation and the values `y u` near the set
bound an element of `y^λ H¹₀` in square mean.

## Main results

* `KapustinWitten.IsBlockSystem.exists_interior_estimate`: in the interior.
* `KapustinWitten.IsBlockSystem.exists_collar_estimate`: at the boundary.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- The normal coordinate, linear in the coordinates. -/
private abbrev yMap : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3

/-- A function with square integrable weighting on `0 < y` that vanishes elsewhere is locally
integrable there. -/
theorem locallyIntegrableOn_of_memLp_weighted {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {s : ℝ} {h : Coord → V}
    (hh : MemLp (NahmPole.weighted (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) s h)
      2 volume) :
    LocallyIntegrableOn h {z : Coord | 0 < z 3} := by
  have hpos : IsOpen {z : Coord | 0 < z 3} := isOpen_lt continuous_const (continuous_apply 3)
  rw [locallyIntegrableOn_iff hpos.isLocallyClosed]
  intro K hK hKc
  have hi := (hh.locallyIntegrable one_le_two).integrableOn_isCompact hKc
  refine (hi.continuousOn_smul (f := fun z : Coord => z 3 ^ (-s))
    ((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.rpow_const fun z hz =>
      Or.inl (show (0 : ℝ) < z 3 from hK hz).ne') hKc).congr_fun (fun z hz => ?_) hKc.measurableSet
  have hz3 : 0 < z 3 := hK hz
  simp [NahmPole.weighted, hz3, smul_smul, ← Real.rpow_add hz3]

/-- On a compact subset of `0 < y` weighted and unweighted square norms are equivalent. -/
theorem exists_integral_sq_le_weighted {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Set Coord} (hL : IsCompact L) (hLp : ∀ z ∈ L, 0 < z 3) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Coord → V, (∀ z ∉ L, u z = 0) →
      (MemLp (NahmPole.weighted yMap s u) 2 volume →
        MemLp u 2 volume ∧ ∫ z, ‖u z‖ ^ 2 ≤ C * ∫ z, ‖NahmPole.weighted yMap s u z‖ ^ 2) ∧
      (MemLp u 2 volume → MemLp (NahmPole.weighted yMap s u) 2 volume ∧
        ∫ z, ‖NahmPole.weighted yMap s u z‖ ^ 2 ≤ C * ∫ z, ‖u z‖ ^ 2) := by
  have hk : ∀ r : ℝ, ContinuousOn (fun z : Coord => z 3 ^ r) L := fun r =>
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.rpow_const fun z hz =>
      Or.inl (hLp z hz).ne'
  obtain ⟨B₁, hB₁⟩ := hL.exists_bound_of_continuousOn (hk s)
  obtain ⟨B₂, hB₂⟩ := hL.exists_bound_of_continuousOn (hk (-s))
  refine ⟨B₁ ^ 2 + B₂ ^ 2, by positivity, fun u hu0 => ?_⟩
  have key : ∀ (r B : ℝ) (p q : Coord → V), (∀ z ∈ L, ‖z 3 ^ r‖ ≤ B) →
      (∀ z, q z = L.indicator (fun z => z 3 ^ r) z • p z) → B ^ 2 ≤ B₁ ^ 2 + B₂ ^ 2 →
      MemLp p 2 volume →
      MemLp q 2 volume ∧ ∫ z, ‖q z‖ ^ 2 ≤ (B₁ ^ 2 + B₂ ^ 2) * ∫ z, ‖p z‖ ^ 2 := by
    intro r B p q hB hq hBC hp
    have hle : ∀ z, ‖q z‖ ≤ |B| * ‖p z‖ := fun z => by
      rw [hq, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hz : z ∈ L
      · rw [indicator_of_mem hz]; exact (hB z hz).trans (le_abs_self _)
      · simp [indicator_of_notMem hz]
    have hm : AEStronglyMeasurable q volume := by
      rw [funext hq]
      exact ((aestronglyMeasurable_indicator_iff hL.measurableSet).2
        ((hk r).aestronglyMeasurable hL.measurableSet)).smul hp.aestronglyMeasurable
    have hq2 : MemLp q 2 volume := hp.of_le_mul hm (Eventually.of_forall hle)
    refine ⟨hq2, ?_⟩
    rw [← integral_const_mul]
    refine integral_mono hq2.norm.integrable_sq (hp.norm.integrable_sq.const_mul _) fun z => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle z) 2).trans ?_
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right hBC (sq_nonneg _)
  refine ⟨key (-s) B₂ (NahmPole.weighted yMap s u) u hB₂ (fun z => ?_)
    (le_add_of_nonneg_left (sq_nonneg _)), key s B₁ u (NahmPole.weighted yMap s u) hB₁ (fun z => ?_)
    (le_add_of_nonneg_right (sq_nonneg _))⟩
  · by_cases hz : z ∈ L
    · simp [NahmPole.weighted, indicator_of_mem hz, hLp z hz, smul_smul,
        ← Real.rpow_add (hLp z hz)]
    · simp [indicator_of_notMem hz, hu0 z hz]
  · by_cases hz : z ∈ L
    · simp [NahmPole.weighted, indicator_of_mem hz, hLp z hz]
    · simp [indicator_of_notMem hz, NahmPole.weighted_eq_zero yMap s (hu0 z hz)]

namespace IsBlockSystem

section Chart

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {Fl : Fields P} {c : Fin 𝒰.size} {N : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X}
  {M : Coord → X →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} {a : Fin 4 → Coord → X →L[ℝ] X}
  {b : Coord → X →L[ℝ] X} {I : Coord → Target 𝔸 →L[ℝ] X}
  (h : IsBlockSystem g Fl c N M a b I) {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ 𝔸] in
include h in
/-- Where the cut-off is one, the weighted norms of the cut-off reading bound the element. -/
theorem exists_integral_rep_le {χ : Coord → ℝ} {A : Set Coord} (hA : IsCompact A)
    (hAχ : ∀ z ∈ A, χ =ᶠ[𝓝 z] 1) {B : ℝ}
    (hB : ∀ z ∈ tsupport χ ∩ 𝒰.region c,
      ‖M z‖ ≤ B ∧ ∀ μ : Fin 4, ‖fderiv ℝ N z (Pi.single μ 1)‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EdgeSobolev 𝒰 lam,
      MemLp (NahmPole.weighted yMap (-lam) (f.cutReading N c χ)) 2 volume →
      (∀ μ, MemLp (NahmPole.weighted yMap (1 - lam) (f.cutDeriv N c χ μ)) 2 volume) →
      ∫ z in A ∩ 𝒰.region c, ‖f.rep c z‖ ^ 2 ≤
        C * ((∫ z, ‖NahmPole.weighted yMap (-lam) (f.cutReading N c χ) z‖ ^ 2) +
          ∑ μ, ∫ z, ‖NahmPole.weighted yMap (1 - lam) (f.cutDeriv N c χ μ) z‖ ^ 2) := by
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn
  obtain ⟨C, hC, hle⟩ := EdgeSobolev.exists_norm_rep_le (lam := lam) (B := B) (R := R) h.left_inv
  refine ⟨5 * C ^ 2, by positivity, fun f hv hw => ?_⟩
  set V := NahmPole.weighted yMap (-lam) (f.cutReading N c χ)
  set U := fun μ => NahmPole.weighted yMap (1 - lam) (f.cutDeriv N c χ μ)
  have iV : Integrable fun z => ‖V z‖ ^ 2 := hv.norm.integrable_sq
  have iU : ∀ μ, Integrable fun z => ‖U μ z‖ ^ 2 := fun μ => (hw μ).norm.integrable_sq
  have hnn : ∀ z, 0 ≤ 5 * C ^ 2 * (‖V z‖ ^ 2 + ∑ μ, ‖U μ z‖ ^ 2) := fun z => by positivity
  have hint : Integrable fun z => 5 * C ^ 2 * (‖V z‖ ^ 2 + ∑ μ, ‖U μ z‖ ^ 2) :=
    (iV.add (integrable_finsetSum _ fun μ _ => iU μ)).const_mul _
  have e : 5 * C ^ 2 * ((∫ z, ‖V z‖ ^ 2) + ∑ μ, ∫ z, ‖U μ z‖ ^ 2) =
      ∫ z, 5 * C ^ 2 * (‖V z‖ ^ 2 + ∑ μ, ‖U μ z‖ ^ 2) := by
    rw [integral_const_mul, integral_add iV (integrable_finsetSum _ fun μ _ => iU μ),
      integral_finsetSum _ fun μ _ => iU μ]
  refine le_trans ?_ e.ge
  refine le_trans ?_ (setIntegral_le_integral (s := A ∩ 𝒰.region c) hint
    (Eventually.of_forall hnn))
  have hmeas : MeasurableSet (A ∩ 𝒰.region c) :=
    hA.measurableSet.inter (𝒰.isOpen_region c).measurableSet
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hint.integrableOn ?_
  filter_upwards [ae_restrict_mem hmeas,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (f.pairs_mem_fieldValues c)]
    with z ⟨hzA, hz⟩ ⟨hp, hq⟩
  have hz3 : 0 < yMap z := hz.2
  have hs : z ∈ tsupport χ := subset_tsupport _ (by simp [(hAχ z hzA).eq_of_nhds])
  obtain ⟨hBM, hBN⟩ := hB z ⟨hs, hz⟩
  have hle' := hle f χ z hz ((le_abs_self _).trans (hR z hzA)) (hAχ z hzA) hBM hBN hp hq
  rw [show z 3 ^ (-lam) * ‖f.cutReading N c χ z‖ = ‖V z‖ from
      (NahmPole.norm_weighted (t := yMap) (-lam) _ hz3).symm,
    show ∑ μ, z 3 ^ (1 - lam) * ‖f.cutDeriv N c χ μ z‖ = ∑ μ, ‖U μ z‖ from
      Finset.sum_congr rfl fun μ _ => (NahmPole.norm_weighted (t := yMap) (1 - lam) _ hz3).symm]
    at hle'
  refine (pow_le_pow_left₀ (norm_nonneg _) hle' 2).trans ?_
  have hcs : (‖V z‖ + ∑ μ, ‖U μ z‖) ^ 2 ≤ 5 * (‖V z‖ ^ 2 + ∑ μ, ‖U μ z‖ ^ 2) := by
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (‖V z‖ - ‖U 0 z‖), sq_nonneg (‖V z‖ - ‖U 1 z‖),
      sq_nonneg (‖V z‖ - ‖U 2 z‖), sq_nonneg (‖V z‖ - ‖U 3 z‖),
      sq_nonneg (‖U 0 z‖ - ‖U 1 z‖), sq_nonneg (‖U 0 z‖ - ‖U 2 z‖),
      sq_nonneg (‖U 0 z‖ - ‖U 3 z‖), sq_nonneg (‖U 1 z‖ - ‖U 2 z‖),
      sq_nonneg (‖U 1 z‖ - ‖U 3 z‖), sq_nonneg (‖U 2 z‖ - ‖U 3 z‖)]
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg C)).trans_eq (by ring)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ 𝔸] in
include h in
/-- The weighted image of a cut-off reading is bounded by the linearisation and by `y u` where
`θ` is one. -/
theorem exists_integral_system_le (hT : IsLinearisationOn g Fl T) {χ θ : Coord → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hθ : Continuous θ)
    (hθc : HasCompactSupport θ) (hθ1 : ∀ z ∈ tsupport χ, θ z = 1) {B : ℝ}
    (hB : ∀ z ∈ tsupport χ ∩ 𝒰.region c, ‖N z‖ ≤ B ∧ ‖I z‖ ≤ B ∧ ∀ μ : Fin 4, ‖a μ z‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EdgeSobolev 𝒰 lam,
      ∫ z, ‖NahmPole.weighted yMap (1 - lam)
          (fun z => ∑ μ, a μ z (f.cutDeriv N c χ μ z) + b z (f.cutReading N c χ z)) z‖ ^ 2 ≤
        C * ((∫ z in 𝒰.region c, ‖(T f).rep c z‖ ^ 2) +
          ∫ z in 𝒰.region c, (θ z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) ^ 2) := by
  obtain ⟨M₀, hM₀⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  choose M₁ hM₁ using fun μ : Fin 4 =>
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const :
      Continuous fun z => fderiv ℝ χ z (Pi.single μ 1)).bounded_above_of_compact_support
    (hχc.fderiv_apply ℝ (Pi.single μ 1))
  set C₁ := |M₀| * |B| + (∑ μ, |M₁ μ| * |B|) * |B| with hC₁
  refine ⟨2 * C₁ ^ 2, by positivity, fun f => ?_⟩
  have hO := 𝒰.isOpen_region c
  obtain ⟨S, hS⟩ := (hθ.mul (continuous_apply (A := fun _ : Fin 4 => ℝ) 3)).bounded_above_of_compact_support
    hθc.mul_right
  have iT : IntegrableOn (fun z => ‖(T f).rep c z‖ ^ 2) (𝒰.region c) :=
    (Lp.memLp ((T f).1 c)).norm.integrable_sq
  have iK : IntegrableOn
      (fun z => (θ z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) ^ 2) (𝒰.region c) := by
    refine (MemLp.of_le_mul (c := |S|) ((f.memLp_rep c).norm) ?_ ?_).integrable_sq
    · exact ((hθ.mul (continuous_apply (A := fun _ : Fin 4 => ℝ) 3)).aestronglyMeasurable).mul
        ((((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
          |>.comp_aestronglyMeasurable (f.memLp_rep c).aestronglyMeasurable).norm)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_norm, norm_norm]
      exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (hS z)).trans (le_abs_self _))
        (norm_prod_le_iff.2 ⟨(norm_fst_le (f.rep c z).1).trans (norm_fst_le (f.rep c z)),
          (norm_fst_le (f.rep c z).2).trans (norm_snd_le (f.rep c z))⟩) (norm_nonneg _)
        (abs_nonneg _)
  set q := fun z => ‖(T f).rep c z‖
  set k := fun z => θ z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖
  set Φ := fun z => ∑ μ, a μ z (f.cutDeriv N c χ μ z) + b z (f.cutReading N c χ z)
  rw [← integral_add iT iK, ← integral_const_mul, ← integral_indicator hO.measurableSet]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
    (IntegrableOn.integrable_indicator (Integrable.const_mul (iT.add iK) _) hO.measurableSet) ?_
  filter_upwards [(ae_restrict_iff' hO.measurableSet).1 (h.norm_system_le hT f χ)] with z hsys
  have hnn : 0 ≤ (𝒰.region c).indicator (fun z => 2 * C₁ ^ 2 * (q z ^ 2 + k z ^ 2)) z :=
    indicator_nonneg (fun z _ => by positivity) z
  by_cases hz : z ∈ 𝒰.region c
  · have hz3 : 0 < yMap z := hz.2
    rw [indicator_of_mem hz, NahmPole.norm_weighted _ _ hz3]
    have hle := hsys hz
    by_cases hs : z ∈ tsupport χ
    · obtain ⟨hBN, hBI, hBa⟩ := hB z ⟨hs, hz⟩
      have hk : z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖ = k z := by
        simp [k, hθ1 z hs]
      rw [hk] at hle
      have h1 : |χ z| * ‖I z‖ ≤ |M₀| * |B| := mul_le_mul
        (((Real.norm_eq_abs _).symm.le.trans (hM₀ z)).trans (le_abs_self _))
        (hBI.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
      have h2 : (∑ μ, |fderiv ℝ χ z (Pi.single μ 1)| * ‖a μ z‖) * ‖N z‖ ≤
          (∑ μ, |M₁ μ| * |B|) * |B| :=
        mul_le_mul (Finset.sum_le_sum fun μ _ => mul_le_mul
          (((Real.norm_eq_abs _).symm.le.trans (hM₁ μ z)).trans (le_abs_self _))
          ((hBa μ).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
          (hBN.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      have hk0 : 0 ≤ k z := hk ▸ mul_nonneg hz.2.le (norm_nonneg _)
      have h3 : yMap z ^ (1 - lam) * ‖Φ z‖ ≤ C₁ * (q z + k z) := by
        refine hle.trans ?_
        have hA0 : 0 ≤ |M₀| * |B| := by positivity
        have hB0 : 0 ≤ (∑ μ, |M₁ μ| * |B|) * |B| := by positivity
        rw [hC₁]
        nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg ((T f).rep c z)),
          mul_le_mul_of_nonneg_right h2 hk0, mul_nonneg hA0 hk0,
          mul_nonneg hB0 (norm_nonneg ((T f).rep c z))]
      refine (pow_le_pow_left₀ (by positivity) h3 2).trans ?_
      nlinarith [sq_nonneg (q z - k z), sq_nonneg C₁,
        mul_nonneg (sq_nonneg C₁) (sq_nonneg (q z - k z))]
    · have h0 : Φ z = 0 := by
        simp [Φ, EdgeSobolev.cutDeriv, EdgeSobolev.cutReading, indicator_of_mem hz,
          image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs]
      rw [show ‖Φ z‖ = 0 by rw [h0, norm_zero], mul_zero, zero_pow two_ne_zero]
      positivity
  · refine le_of_eq_of_le ?_ hnn
    rw [NahmPole.weighted_eq_zero yMap (1 - lam), norm_zero, zero_pow two_ne_zero]
    simp [Φ, EdgeSobolev.cutDeriv, EdgeSobolev.cutReading, indicator_of_notMem hz]

include h in
/-- **The interior estimate.**  On a compact subset of the region a system of Dirac type shows
that the linearisation and `y u` bound an element. -/
theorem exists_interior_estimate (hT : IsLinearisationOn g Fl T)
    {Γ : Fin 4 → Fin 4 → Coord → ℝ} (hΓ : ∀ i j, ContDiffOn ℝ ∞ (Γ i j) (𝒰.region c))
    (haΓ : ∀ i j, ∀ x ∈ 𝒰.region c, ∀ p q,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * Γ i j x * ⟪p, q⟫)
    (hpos : ∀ x ∈ 𝒰.region c, ∀ p : Fin 4 → X, p ≠ 0 → 0 < ∑ i, ∑ j, Γ i j x * ⟪p i, p j⟫)
    {A : Set Coord} (hA : IsCompact A) (hAc : A ⊆ 𝒰.region c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ θ : Coord → ℝ, ContDiff ℝ ∞ θ ∧
      HasCompactSupport θ ∧ tsupport θ ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
      ∀ f : EdgeSobolev 𝒰 lam, ∫ z in A ∩ 𝒰.region c, ‖f.rep c z‖ ^ 2 ≤
        C * ((∫ z in 𝒰.region c, ‖(T f).rep c z‖ ^ 2) +
          ∫ z in 𝒰.region c, (θ z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) ^ 2) := by
  have hO := 𝒰.isOpen_region c
  obtain ⟨χ, hχ, hχc, hχO, hχI, Wχ, hWχ, hAW, hχ1⟩ := DiracSystem.exists_cutoff hA hO hAc
  obtain ⟨θ, hθ, hθc, hθO, -, Wθ, -, hLW, hθ1⟩ := DiracSystem.exists_cutoff hχc.isCompact hO hχO
  set L := tsupport χ
  have hL : IsCompact L := hχc.isCompact
  have hpL : ∀ z ∈ L, 0 < z 3 := fun z hz => (hχO hz).2
  have hbd : ∀ {k : Coord → ℝ}, ContinuousOn k (𝒰.region c) →
      ∃ C, 0 ≤ C ∧ ∀ z ∈ L, k z ≤ C := fun {k} hk => by
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (hk.mono hχO)
    exact ⟨max C 0, le_max_right _ _,
      fun z hz => ((le_abs_self _).trans (hC z hz)).trans (le_max_left _ _)⟩
  obtain ⟨BN, hBN0, hBN⟩ := hbd h.contDiffOn.continuousOn.norm
  obtain ⟨BM, hBM0, hBM⟩ := hbd h.continuousOn_inv.norm
  obtain ⟨BI, hBI0, hBI⟩ := hbd h.continuousOn_value.norm
  obtain ⟨Bb, hBb0, hBb⟩ := hbd h.continuousOn_zero.norm
  choose Ba hBa0 hBa using fun μ => hbd (h.contDiffOn_symbol μ).continuousOn.norm
  choose Bd hBd0 hBd using fun μ : Fin 4 => hbd
    ((h.contDiffOn.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const :
      ContinuousOn (fun z => fderiv ℝ N z (Pi.single μ 1)) (𝒰.region c)).norm
  obtain ⟨Bθ, hBθ0, hBθ⟩ := hbd (k := fun z => z 3 ^ (lam - 1))
    ((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.rpow_const fun z hz =>
      Or.inl (show (0 : ℝ) < z 3 from hz.2).ne')
  set B := BN + BM + BI + ∑ μ, (Ba μ + Bd μ)
  have hle : ∀ μ, Ba μ + Bd μ ≤ ∑ μ, (Ba μ + Bd μ) := fun μ =>
    Finset.single_le_sum (fun μ _ => add_nonneg (hBa0 μ) (hBd0 μ)) (Finset.mem_univ μ)
  have hS0 : 0 ≤ ∑ μ, (Ba μ + Bd μ) := Finset.sum_nonneg fun μ _ => add_nonneg (hBa0 μ) (hBd0 μ)
  have hB : ∀ z ∈ L ∩ 𝒰.region c, ‖N z‖ ≤ B ∧ ‖M z‖ ≤ B ∧ ‖I z‖ ≤ B ∧
      ∀ μ : Fin 4, ‖a μ z‖ ≤ B ∧ ‖fderiv ℝ N z (Pi.single μ 1)‖ ≤ B := fun z hz =>
    ⟨by linarith [hBN z hz.1], by linarith [hBM z hz.1], by linarith [hBI z hz.1], fun μ =>
      ⟨by linarith [hBa μ z hz.1, hle μ, hBd0 μ], by linarith [hBd μ z hz.1, hle μ, hBa0 μ]⟩⟩
  obtain ⟨C₀', hC₀', hrep⟩ := exists_integral_rep_le (lam := lam) h hA
    (fun z hz => eventually_of_mem (hWχ.mem_nhds (hAW hz)) hχ1)
    fun z hz => ⟨(hB z hz).2.1, fun μ => ((hB z hz).2.2.2 μ).2⟩
  obtain ⟨C₁, hC₁, hsysle⟩ := exists_integral_system_le h hT hχ hχc hθ.continuous hθc
    (fun z hz => hθ1 z (hLW hz))
    fun z hz => ⟨(hB z hz).1, (hB z hz).2.2.1, fun μ => ((hB z hz).2.2.2 μ).1⟩
  obtain ⟨C₂, hC₂, hgard⟩ := exists_integral_gradient_sq_le hO hL hχO h.contDiffOn_symbol hΓ haΓ hpos
  obtain ⟨Cv, hCv, hwv⟩ := exists_integral_sq_le_weighted (V := X) hL hpL (-lam)
  obtain ⟨Cw, hCw, hww⟩ := exists_integral_sq_le_weighted (V := X) hL hpL (1 - lam)
  refine ⟨C₀' * (Cv * (Bθ * B) ^ 2 + Cw * C₂ * (2 * Cw * C₁ + (2 * Bb ^ 2 + 1) * (Bθ * B) ^ 2)),
    by positivity, θ, hθ, hθc, inter_subset_left.trans hθO, fun f => ?_⟩
  obtain ⟨hv, hw⟩ := f.memLp_weighted_cutReading c h.contDiffOn hχ hχc
    fun z hz => ⟨(hB z hz).1, fun μ => ((hB z hz).2.2.2 μ).2⟩
  set v := f.cutReading N c χ with hvdef
  set w := f.cutDeriv N c χ with hwdef
  set Φ := fun z => ∑ μ, a μ z (w μ z) + b z (v z)
  set k := fun z => θ z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖
  set Q := ∫ z in 𝒰.region c, ‖(T f).rep c z‖ ^ 2
  set S := ∫ z in 𝒰.region c, k z ^ 2
  have hQ : 0 ≤ Q := integral_nonneg fun z => sq_nonneg _
  have hS : 0 ≤ S := integral_nonneg fun z => sq_nonneg _
  have hv0 : ∀ z ∉ L, v z = 0 := fun z hz => by
    simp [hvdef, EdgeSobolev.cutReading, image_eq_zero_of_notMem_tsupport hz]
  have hw0 : ∀ μ, ∀ z ∉ L, w μ z = 0 := fun μ z hz => by
    simp [hwdef, EdgeSobolev.cutDeriv, image_eq_zero_of_notMem_tsupport hz,
      fderiv_of_notMem_tsupport ℝ hz]
  have hΦ0 : ∀ z ∉ L, Φ z = 0 := fun z hz => by simp [Φ, hv0 z hz, fun μ => hw0 μ z hz]
  have hv2 := (hwv v hv0).1 hv
  have hw2 : ∀ μ, MemLp (w μ) 2 volume := fun μ => ((hww (w μ) (hw0 μ)).1 (hw μ)).1
  have iv : Integrable fun z => ‖v z‖ ^ 2 := hv2.1.norm.integrable_sq
  have hk : Integrable ((𝒰.region c).indicator fun z => k z ^ 2) := by
    refine IntegrableOn.integrable_indicator ?_ hO.measurableSet
    obtain ⟨R, hR⟩ := (hθ.continuous.mul
      (continuous_apply (A := fun _ : Fin 4 => ℝ) 3)).bounded_above_of_compact_support hθc.mul_right
    refine (MemLp.of_le_mul (c := |R|) ((f.memLp_rep c).norm) ?_ ?_).integrable_sq
    · exact ((hθ.continuous.mul (continuous_apply (A := fun _ : Fin 4 => ℝ) 3)).aestronglyMeasurable).mul
        ((((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
          |>.comp_aestronglyMeasurable (f.memLp_rep c).aestronglyMeasurable).norm)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_norm, norm_norm]
      exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (hR z)).trans (le_abs_self _))
        (norm_prod_le_iff.2 ⟨(norm_fst_le (f.rep c z).1).trans (norm_fst_le (f.rep c z)),
          (norm_fst_le (f.rep c z).2).trans (norm_snd_le (f.rep c z))⟩) (norm_nonneg _)
        (abs_nonneg _)
  -- the reading itself is bounded by `y u`
  have hvS : ∫ z, ‖v z‖ ^ 2 ≤ (Bθ * B) ^ 2 * S := by
    simp only [S]
    rw [← integral_indicator hO.measurableSet, ← integral_const_mul]
    refine integral_mono iv (hk.const_mul _) fun z => ?_
    by_cases hz : z ∈ L
    · have hzc : z ∈ 𝒰.region c := hχO hz
      have hz3 : 0 < z 3 := hzc.2
      rw [indicator_of_mem hzc, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hy : z 3 ^ lam = z 3 ^ (lam - 1) * z 3 := by
        rw [← Real.rpow_add_one hz3.ne', sub_add_cancel]
      rw [hvdef, EdgeSobolev.cutReading, indicator_of_mem hzc, norm_smul,
        show f.pairs c z = z 3 ^ lam • ((f.rep c z).1.1, (f.rep c z).2.1) from rfl, map_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz3 _), hy]
      simp only [k, hθ1 z (hLW hz), one_mul]
      calc |χ z| * (z 3 ^ (lam - 1) * z 3 * ‖N z ((f.rep c z).1.1, (f.rep c z).2.1)‖)
          ≤ 1 * (Bθ * z 3 * (B * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖)) := by
            refine mul_le_mul ?_ (mul_le_mul (mul_le_mul_of_nonneg_right
              (hBθ z hz) hz3.le)
              (((N z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB z ⟨hz, hzc⟩).1
                (norm_nonneg _))) (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
            rw [abs_of_nonneg (hχI z).1]
            exact (hχI z).2
        _ = _ := by ring
    · rw [hv0 z hz, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun z _ => sq_nonneg _) z)
  have hΦ2 : MemLp Φ 2 volume := by
    have hLb : ∀ (k : Coord → X →L[ℝ] X) (u : Coord → X), ContinuousOn k (𝒰.region c) →
        MemLp u 2 volume → (∀ z ∉ L, u z = 0) → MemLp (fun z => k z (u z)) 2 volume := by
      intro k u hk hu hu0
      obtain ⟨Ck, -, hCk⟩ := hbd hk.norm
      have hbil : MemLp (fun z => L.indicator k z (u z)) 2 volume := hu.of_le_mul (c := max Ck 0)
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (((aestronglyMeasurable_indicator_iff hL.measurableSet).2
            ((hk.mono hχO).aestronglyMeasurable hL.measurableSet)).prodMk hu.aestronglyMeasurable))
        (Eventually.of_forall fun z => ((L.indicator k z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (by
            by_cases hz : z ∈ L
            · rw [indicator_of_mem hz]; exact (hCk z hz).trans (le_max_left _ _)
            · simp [indicator_of_notMem hz]) (norm_nonneg _)))
      refine hbil.ae_eq (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ L
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz, hu0 z hz]
    exact (memLp_finsetSum _ fun μ _ => hLb (a μ) (w μ) (h.contDiffOn_symbol μ).continuousOn
      (hw2 μ) (hw0 μ)).add (hLb b v h.continuousOn_zero hv2.1 hv0)
  -- the principal part is the image less the zero order term
  have hP : ∫ z, ‖∑ μ, a μ z (w μ z)‖ ^ 2 ≤ 2 * (∫ z, ‖Φ z‖ ^ 2) + 2 * Bb ^ 2 * ∫ z, ‖v z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hΦ2.norm.integrable_sq.const_mul _) (iv.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
      ((hΦ2.norm.integrable_sq.const_mul _).add (iv.const_mul _)) (Eventually.of_forall fun z => ?_)
    have hbv : ‖b z (v z)‖ ≤ Bb * ‖v z‖ := by
      by_cases hz : z ∈ L
      · exact ((b z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBb z hz) (norm_nonneg _))
      · simp [hv0 z hz]
    have e : ∑ μ, a μ z (w μ z) = Φ z - b z (v z) := (add_sub_cancel_right _ _).symm
    simp only [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add le_rfl hbv)) 2).trans ?_
    nlinarith [sq_nonneg (‖Φ z‖ - Bb * ‖v z‖)]
  have hΦS : ∫ z, ‖Φ z‖ ^ 2 ≤ Cw * (C₁ * (Q + S)) :=
    ((hww Φ hΦ0).1 (((hww Φ hΦ0).2 hΦ2).1)).2.trans (mul_le_mul_of_nonneg_left (hsysle f) hCw)
  have hG := hgard v w hv2.1 hw2 hv0 hw0 (((f.isWeakGradientOn_cutReading c h.contDiffOn hχ
    (inter_subset_left.trans hχO))).mono fun z hz => hz.2)
  have hwS : ∑ μ, ∫ z, ‖w μ z‖ ^ 2 ≤
      C₂ * (2 * Cw * C₁ + (2 * Bb ^ 2 + 1) * (Bθ * B) ^ 2) * (Q + S) := by
    refine hG.trans ?_
    rw [mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    nlinarith [mul_le_mul_of_nonneg_left hvS (show 0 ≤ 2 * Bb ^ 2 + 1 by positivity),
      mul_nonneg (mul_nonneg (show 0 ≤ 2 * Bb ^ 2 + 1 by positivity) (sq_nonneg (Bθ * B))) hQ]
  refine (hrep f hv hw).trans ?_
  rw [mul_assoc C₀', add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₀'
  · refine ((hwv v hv0).2 hv2.1).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hvS.trans ?_) hCv
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  · refine (Finset.sum_le_sum fun μ _ => ((hww (w μ) (hw0 μ)).2 (hw2 μ)).2).trans ?_
    rw [← Finset.mul_sum, mul_assoc Cw, mul_assoc Cw]
    exact mul_le_mul_of_nonneg_left hwS hCw

end Chart

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {Fl : Fields P}

/-- **The collar estimate.**  For pole data there are bounds below which, in any chart, a system
that agrees with the data up to a zero order term small against `y⁻¹` shows that the linearisation
and `y u` bound an element. -/
theorem exists_collar_estimate {A₀ : X →L[ℝ] X}
    {a' : Fin 3 → Coord → X →L[ℝ] X} {Γ : Fin 3 → Fin 3 → Coord → ℝ} {m : ℝ}
    (hd : NahmPole.PoleData yMap (Pi.single 3 1) (fun i : Fin 3 => Pi.single i.castSucc 1) A₀ a' Γ m)
    {K : Set Coord} (hK : IsCompact K) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpos : ∀ x ∈ K, ∀ p : Fin 3 → X, c₀ * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, Γ i j x * ⟪p i, p j⟫)
    (hlam : |lam - 1 / 2| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {𝒰 : Atlas P o} {c : Fin 𝒰.size}
      {N : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X}
      {M : Coord → X →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} {a : Fin 4 → Coord → X →L[ℝ] X}
      {b : Coord → X →L[ℝ] X} {I : Coord → Target 𝔸 →L[ℝ] X}
      {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)},
      IsBlockSystem g Fl c N M a b I → IsLinearisationOn g Fl T →
      ∀ O : Set Coord, IsOpen O → O ⊆ K → O ⊆ {z | z 3 < δ} →
      O ∩ {z | 0 < z 3} ⊆ 𝒰.region c →
      (∀ L ⊆ O, IsCompact L → ∃ B, ∀ z ∈ L ∩ {z | 0 < z 3}, ‖N z‖ ≤ B ∧ ‖M z‖ ≤ B ∧ ‖I z‖ ≤ B ∧
        ∀ μ : Fin 4, ‖a μ z‖ ≤ B ∧ ‖fderiv ℝ N z (Pi.single μ 1)‖ ≤ B) →
      (∀ z ∈ O ∩ {z | 0 < z 3}, a 3 z = ContinuousLinearMap.id ℝ X ∧
        (∀ i : Fin 3, a i.castSucc z = a' i z) ∧ ‖b z - (z 3)⁻¹ • A₀‖ ≤ η * (z 3)⁻¹) →
      ∀ A ⊆ O, IsCompact A → ∃ C : ℝ, 0 ≤ C ∧ ∃ θ : Coord → ℝ, ContDiff ℝ ∞ θ ∧
        HasCompactSupport θ ∧ tsupport θ ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
        ∀ f : EdgeSobolev 𝒰 lam, ∫ z in A ∩ 𝒰.region c, ‖f.rep c z‖ ^ 2 ≤
          C * ((∫ z in 𝒰.region c, ‖(T f).rep c z‖ ^ 2) +
            ∫ z in 𝒰.region c, (θ z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) ^ 2) := by
  obtain ⟨δ, hδ, η, hη, C₂, hC₂, hest⟩ :=
    hd.exists_collar_estimate_weighted (μ := (volume : Measure Coord)) hK hc₀ hpos hlam
  refine ⟨δ, hδ, η, hη, fun {𝒰 c N M a b I T} h hT O hO hOK hOδ hOU hBd hsys A hAO hA => ?_⟩
  obtain ⟨χ, hχ, hχc, hχO, -, Wχ, hWχ, hAW, hχ1⟩ := DiracSystem.exists_cutoff hA hO hAO
  obtain ⟨θ, hθ, hθc, hθO, -, Wθ, -, hLW, hθ1⟩ := DiracSystem.exists_cutoff hχc.isCompact hO hχO
  have hχU : tsupport χ ∩ {z | 0 < z 3} ⊆ 𝒰.region c := fun z hz => hOU ⟨hχO hz.1, hz.2⟩
  obtain ⟨B, hB⟩ := hBd (tsupport χ) hχO hχc.isCompact
  have hB' : ∀ z ∈ tsupport χ ∩ 𝒰.region c, ‖N z‖ ≤ B ∧ ‖M z‖ ≤ B ∧ ‖I z‖ ≤ B ∧
      ∀ μ : Fin 4, ‖a μ z‖ ≤ B ∧ ‖fderiv ℝ N z (Pi.single μ 1)‖ ≤ B :=
    fun z hz => hB z ⟨hz.1, hz.2.2⟩
  obtain ⟨C₀', hC₀', hrep⟩ := exists_integral_rep_le (lam := lam) h hA
    (fun z hz => eventually_of_mem (hWχ.mem_nhds (hAW hz)) hχ1)
    fun z hz => ⟨(hB' z hz).2.1, fun μ => ((hB' z hz).2.2.2 μ).2⟩
  obtain ⟨C₁, hC₁, hsysle⟩ := exists_integral_system_le h hT hχ hχc hθ.continuous hθc
    (fun z hz => hθ1 z (hLW hz))
    fun z hz => ⟨(hB' z hz).1, (hB' z hz).2.2.1, fun μ => ((hB' z hz).2.2.2 μ).1⟩
  refine ⟨C₀' * (C₂ * C₁), by positivity, θ, hθ, hθc, fun z hz => hOU ⟨hθO hz.1, hz.2⟩,
    fun f => ?_⟩
  obtain ⟨hv, hw⟩ := f.memLp_weighted_cutReading c h.contDiffOn hχ hχc
    fun z hz => ⟨(hB' z hz).1, fun μ => ((hB' z hz).2.2.2 μ).2⟩
  set v := f.cutReading N c χ
  set w := f.cutDeriv N c χ
  have hgrad : IsWeakGradientOn {z : Coord | 0 < z 3} v w :=
    f.isWeakGradientOn_cutReading c h.contDiffOn hχ hχU
  have hwl := fun μ => locallyIntegrableOn_of_memLp_weighted (hw μ)
  have hvl := locallyIntegrableOn_of_memLp_weighted hv
  have hv0 : ∀ z ∉ tsupport χ, v z = 0 := fun z hz => by
    simp [v, EdgeSobolev.cutReading, image_eq_zero_of_notMem_tsupport hz]
  have hw0 : ∀ μ, ∀ z ∉ tsupport χ, w μ z = 0 := fun μ z hz => by
    simp [w, EdgeSobolev.cutDeriv, image_eq_zero_of_notMem_tsupport hz,
      fderiv_of_notMem_tsupport ℝ hz]
  have e1 : -(lam - 1 / 2) - 1 / 2 = -lam := by ring
  have e2 : -(lam - 1 / 2) + 1 / 2 = 1 - lam := by ring
  simp only [e1, e2] at hest
  obtain ⟨-, hkey⟩ := hest O (tsupport χ) v (w 3) (fun i => w i.castSucc)
    (fun z => b z - (z 3)⁻¹ • A₀) hO hOK hχc.isCompact (fun z hz => ⟨hχO hz, hOδ (hχO hz)⟩)
    hv (hw 3) (fun i => hw i.castSucc) hv0 (hw0 3) (fun i => hw0 i.castSucc)
    (fun ψ hψ hψc hψs => hgrad.integral_inner hvl hwl hψ hψc hψs 3)
    (fun i ψ hψ hψc hψs => hgrad.integral_inner hvl hwl hψ hψc hψs i.castSucc)
    ((h.continuousOn_zero.mono hOU).sub
      (((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.inv₀
        fun z hz => (show (0 : ℝ) < z 3 from hz.2).ne').smul continuousOn_const))
    fun z hz => (hsys z hz).2.2
  have hΦ : (fun z => w 3 z + (yMap z)⁻¹ • A₀ (v z) + ∑ i : Fin 3, a' i z (w i.castSucc z) +
      (b z - (z 3)⁻¹ • A₀) (v z)) = fun z => ∑ μ, a μ z (w μ z) + b z (v z) := by
    funext z
    by_cases hz : z ∈ tsupport χ ∩ 𝒰.region c
    · obtain ⟨ha3, hai, -⟩ := hsys z ⟨hχO hz.1, hz.2.2⟩
      simp [Fin.sum_univ_castSucc (f := fun μ => a μ z (w μ z)),
        show (Fin.last 3) = 3 from rfl, ha3, hai]
      abel
    · have hz' : v z = 0 ∧ ∀ μ, w μ z = 0 := by
        by_cases hzs : z ∈ tsupport χ
        · have hzc : z ∉ 𝒰.region c := fun hzc => hz ⟨hzs, hzc⟩
          exact ⟨indicator_of_notMem hzc _, fun μ => indicator_of_notMem hzc _⟩
        · exact ⟨hv0 z hzs, fun μ => hw0 μ z hzs⟩
      simp [hz'.1, hz'.2]
  rw [hΦ] at hkey
  refine (hrep f hv hw).trans ?_
  rw [mul_assoc C₀', mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left (hsysle f) hC₂)) hC₀'
  refine le_trans ?_ hkey
  rw [Fin.sum_univ_castSucc, show (Fin.last 3) = 3 from rfl]
  linarith

end IsBlockSystem

end KapustinWitten

end
