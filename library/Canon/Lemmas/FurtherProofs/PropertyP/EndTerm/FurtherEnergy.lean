/-
The energy of solutions with a slice term on a product end and a further term.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Unique
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.SlabEnergy

/-!
# The energy of solutions with a further term

On a product end let the perturbation be the gradient of a bounded function of the connections on
the slices.  If a further term begins later on the end, then the charge of a solution is bounded
below, and it bounds the energy before the further term begins, whatever this time is.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_setIntegral_energyDensity_le`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ} {S : SliceTerm hf q}
  {ρ : ℝ → ℝ} {β : ℝ}

/-- **The energy of solutions with a further term** `Q` on a product end: the charge is bounded
below, and it bounds the energy before the time at which `Q` begins, whatever this time is. -/
theorem IsProductEnd.exists_forall_setIntegral_energyDensity_le (h : IsProductEnd G f e τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Measurable τ) {P : Perturbation (I := I) e q}
    (hP : P.IsEndTerm S τ R j ρ) (hP0 : P.support ⊆ {x | 0 < τ x}) (hρ : ContDiff ℝ 1 ρ)
    (hρm : Monotone ρ) (hρ01 : ∀ t, ρ t ∈ Icc 0 1) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1)
    (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) {ε : ℝ} {D : ℝ≥0} (hε : 0 < ε)
    (hS : S.IsBoundedOnNecks ε D) (a : ℝ) (b : ℝ≥0) :
    ∃ E₀ : ℝ, ∀ (A : Fin 4 → M → ℍ[ℝ]) (Q : Fin 3 → M → ℍ[ℝ]) (T : ℝ), IsConnection I q A →
      Integrable (energyDensity he A) (frameVolume e) →
      (∀ i x, selfDualCurvature he A i x + P.toFun A i x + Q i x = 0) →
      (∀ i x, τ x ≤ T → Q i x = 0) → 1 ≤ T → eLpNorm (selfDualForm Q) 2 (frameVolume e) ≤ b →
        -E₀ ≤ charge he A ∧
        (charge he A ≤ a → ∫ x in {x | τ x ≤ T}, energyDensity he A x ∂frameVolume e ≤ E₀) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  set V : ℝ := P.bound ^ 2 * (frameVolume e).real (τ ⁻¹' Ioc 0 1)
  set C : ℝ := 2 * β + b ^ 2 / 4
  have hv : frameVolume e (τ ⁻¹' Ioc 0 1) < ⊤ := by
    have h1 := h.setLIntegral_eq hf he measurableSet_Ioc (fun t ht => ht.1) hτ
      (F := fun _ => 1) measurable_const (S := Ioc 0 1)
    rw [setLIntegral_one, lintegral_one, setLIntegral_const, Real.volume_Ioc] at h1
    rw [h1]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * Real.pi ^ 2 * a + C + V / 2 + 2 * β) / ε)
  refine ⟨max ((V / 2 + C) / (2 * Real.pi ^ 2)) (V + (n + 1) * D + 2 * (2 * Real.pi ^ 2 * a + C)),
    fun A Q T hA hi hA0 hQ0 hT hQ => ?_⟩
  -- the further term
  have hFQ : selfDualCurvature he A + P.toFun A = -Q := funext fun i => funext fun x =>
    eq_neg_of_add_eq_zero_left (hA0 i x)
  have hQc : Continuous (selfDualForm Q) := by
    have h1 := fun i j => (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
    rw [← neg_neg Q, ← hFQ]
    exact continuous_selfDualForm fun i =>
      (((h1 _ _).add (h1 _ _)).add (P.contMDiff i hA).continuous).neg
  have hQm : MemLp (selfDualForm Q) 2 (frameVolume e) :=
    ⟨hQc.aestronglyMeasurable, hQ.trans_lt ENNReal.coe_lt_top⟩
  have hQF : ∀ x, ‖selfDualForm (selfDualCurvature he A + P.toFun A) x‖ ^ 2 =
      ‖selfDualForm Q x‖ ^ 2 := fun x => by
    rw [hFQ, ← neg_one_smul ℝ Q, selfDualForm_smul, neg_one_smul, norm_neg]
  have hQb : ∫ x, ‖selfDualForm Q x‖ ^ 2 ∂frameVolume e ≤ b ^ 2 := by
    rw [integral_sq_norm_eq hQm]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_coe_of_le_coe hQ) 2
  -- the charge in a set of times
  have hic : Integrable (chargeDensity he A) (frameVolume e) :=
    hi.mono' hA.continuous_chargeDensity.aestronglyMeasurable
      (.of_forall fun x => abs_chargeDensity_le he A x)
  set c : Set ℝ → ℝ := fun Z => ∫ x in τ ⁻¹' Z, chargeDensity he A x ∂frameVolume e
  have h1 : ∀ r s, 0 < r → r ≤ s → -C ≤ c (Ioc r s) := fun r s hr hrs => by
    have h2 := hP.neg_le_setIntegral_chargeDensity (he := he) h ht ht' hτ hρ hρm hρ01 hβ hA hr hrs
    simp only [hQF] at h2
    have h3 := setIntegral_le_integral (s := τ ⁻¹' Ioc r s) (hQm.integrable_norm_pow two_ne_zero)
      (.of_forall fun x => by positivity)
    simp only [C]
    linarith
  have h2 : ∀ r, 0 < r → -C ≤ c (Ioi r) := fun r hr => by
    have h3 : Monotone fun n : ℕ => Ioc r (r + n) := fun m n hmn =>
      Ioc_subset_Ioc le_rfl (by gcongr)
    have h4 : ⋃ n : ℕ, Ioc r (r + n) = Ioi r := iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ =>
      (exists_nat_ge (x - r)).imp fun n hn => by linarith
    have h5 := tendsto_setIntegral_of_monotone (fun n => hτ measurableSet_Ioc)
      (fun m n hmn => preimage_mono (h3 hmn)) hic.integrableOn
    rw [← preimage_iUnion, h4] at h5
    exact ge_of_tendsto' h5 fun n => h1 _ _ hr (by simp)
  have hadd : ∀ {F : M → ℝ} {Z Z' : Set ℝ}, Integrable F (frameVolume e) → Disjoint Z Z' →
      MeasurableSet Z' → ∫ x in τ ⁻¹' (Z ∪ Z'), F x ∂frameVolume e =
        ∫ x in τ ⁻¹' Z, F x ∂frameVolume e + ∫ x in τ ⁻¹' Z', F x ∂frameVolume e :=
    fun hF hZ hm => by
      rw [preimage_union, setIntegral_union (hZ.preimage τ) (hτ hm) hF.integrableOn hF.integrableOn]
  -- the square of the self-dual curvature
  set p : M → ℝ := fun x => ∑ i, ‖selfDualCurvature he A i x‖ ^ 2
  have hp0 : ∀ x, 0 ≤ p x := fun x => Finset.sum_nonneg fun _ _ => by positivity
  have hpe : ∀ x, energyDensity he A x = p x + 2 * chargeDensity he A x := energyDensity_eq he A
  have hip : Integrable p (frameVolume e) :=
    (hi.sub (hic.const_mul 2)).congr (.of_forall fun x => sub_eq_iff_eq_add.2 (hpe x))
  have h3 : ∫ x in τ ⁻¹' Iic 1, p x ∂frameVolume e ≤ V := by
    have h4 : ∀ x, τ x ≤ 1 → p x = ∑ i, ‖P.toFun A i x‖ ^ 2 := fun x hx =>
      Finset.sum_congr rfl fun i _ => by
        have h5 := hA0 i x
        rw [hQ0 i x (hx.trans hT), add_zero] at h5
        rw [eq_neg_of_add_eq_zero_left h5, norm_neg]
    have h5 : ∫ x in τ ⁻¹' Iic 0, p x ∂frameVolume e = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        rw [h4 x (le_trans hx zero_le_one)]
        exact Finset.sum_eq_zero fun i _ => by
          rw [P.eq_zero i fun h => (show 0 < τ x from hP0 h).not_ge hx, norm_zero,
            zero_pow two_ne_zero]
    rw [← Iic_union_Ioc_eq_Iic zero_le_one, hadd hip (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      h5, zero_add]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hv fun x hx => ?_)
    have h6 := P.formSize_le x hA
    simp only [formSize, enorm_eq_nnnorm] at h6
    rw [Real.norm_of_nonneg (hp0 x), h4 x hx.2]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by exact_mod_cast h6) 2)
  have h4 : -(V / 2) ≤ c (Iic 1) := by
    have h5 := integral_mono (μ := (frameVolume e).restrict (τ ⁻¹' Iic 1))
      (hic.const_mul (-2)).integrableOn hip.integrableOn fun x => show _ ≤ p x by
        linarith [hpe x, energyDensity_nonneg he A x]
    rw [integral_const_mul] at h5
    simp only [c]
    linarith
  have h5 : c univ = 2 * Real.pi ^ 2 * charge he A := by
    simp only [c, preimage_univ, setIntegral_univ]
    rw [charge, mul_inv_cancel_left₀ (by positivity)]
  have h6 : ∀ t, c univ = c (Iic t) + c (Ioi t) := fun t => by
    rw [← Iic_union_Ioi (a := t)]
    exact hadd hic (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
  refine ⟨?_, fun hAa => ?_⟩
  · refine neg_le.1 (le_trans ?_ (le_max_left _ _))
    rw [le_div_iff₀ (by positivity)]
    linarith [h6 1, h2 1 one_pos]
  · have h7 : c univ ≤ 2 * Real.pi ^ 2 * a := h5 ▸ by gcongr
    have h8 : c (Iic T) = c (Iic 1) + c (Ioc 1 T) := by
      rw [← Iic_union_Ioc_eq_Iic hT]
      exact hadd hic (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    have h9 := h2 T (one_pos.trans_le hT)
    have h10 := h.isProductPart.setIntegral_selfDualCurvature_le (he := he) isOpen_Ioi ht ht' hτ hS
      hε hβ hT (fun t ht => one_pos.trans_le ht.1) hA (fun t hs i y => ?_) (n := n) ?_
    · have h11 : ∫ x in τ ⁻¹' Iic T, energyDensity he A x ∂frameVolume e =
          ∫ x in τ ⁻¹' Iic 1, p x ∂frameVolume e + ∫ x in τ ⁻¹' Ioc 1 T, p x ∂frameVolume e +
            2 * c (Iic T) := by
        rw [← hadd hip (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hT,
          ← integral_const_mul, ← integral_add hip.integrableOn (hic.const_mul 2).integrableOn]
        exact integral_congr_ae (.of_forall hpe)
      refine (h11.trans_le ?_).trans (le_max_right _ _)
      linarith [h6 T]
    · have h11 := hP.toFun_eq i y hA (one_pos.trans_le hs.1)
      rw [hρ1 t hs.1, one_smul] at h11
      rw [← h11, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h12 := hA0 k (j (t, y))
      rw [hQ0 k _ ((h.height (t, y) (one_pos.trans_le hs.1)).trans_le hs.2), add_zero] at h12
      rw [← smul_add, h12, smul_zero]
    · rw [div_le_iff₀ hε] at hn
      linarith [h6 T]

end FurtherProofs.PropertyP
