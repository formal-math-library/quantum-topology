/-
Solutions on growing parts of a half at which many conditions hold converge.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Separation

/-!
# Convergence on a half of a long neck

If as many conditions hold at solutions on growing parts of a half of a long neck as their index
allows, then they lose no energy, and a subsequence converges to a solution with the same
conditions, on parts which grow as fast.

## Main results

* `FurtherProofs.PropertyP.ConvergesOn.isGaugeEquivalent_of_eLpNorm`: limits in `L²` are unique.
* `FurtherProofs.PropertyP.IsQuietHalf.exists_isClose`: the limit on a half.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **The limit** of connections modulo gauge transformations is unique, also in `L²`. -/
theorem ConvergesOn.isGaugeEquivalent_of_eLpNorm (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {ν : Type*} {l : Filter ν} [l.NeBot] {A : ν → Fin 4 → M → ℍ[ℝ]}
    {B B' : Fin 4 → M → ℍ[ℝ]} (h : ConvergesOn e q l A B univ) (hA : ∀ n, IsConnection I q (A n))
    (hB : IsConnection I q B) (hB' : IsConnection I q B')
    (h' : ∀ K, IsCompact K → ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in l,
      ∃ g ∈ gaugeGroup I q, eLpNorm (toForm (gaugeTransform e g (A n) - B')) 2
        ((frameVolume e).restrict K) ≤ ε) :
    IsGaugeEquivalent e q B B' := by
  have := isLocallyFiniteMeasure_frameVolume he
  by_contra hBB
  obtain ⟨K, ε, hK, hε, H⟩ := exists_le_eLpNorm_gaugeTransform_sub he ht (fun i => (hB i).1)
    (fun i => (hB' i).1) hBB
  set μ := (frameVolume e).restrict K
  have hμ : μ univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧
      (4 * δ : ℝ≥0) * μ univ ^ (1 / 2 : ℝ) + (4 * δ : ℝ≥0) < ε := by
    have h1 : μ univ ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ
    have h2 : Tendsto (fun δ : ℝ≥0 => ((4 * δ : ℝ≥0) : ℝ≥0∞)) (𝓝 0) (𝓝 ((4 * 0 : ℝ≥0) : ℝ≥0∞)) :=
      ENNReal.tendsto_coe.2 (tendsto_id.const_mul 4)
    have h3 := (ENNReal.Tendsto.mul_const h2 (.inr h1)).add h2
    rw [mul_zero, ENNReal.coe_zero, zero_mul, zero_add] at h3
    obtain ⟨δ, hδ, hδ0⟩ := ((h3.eventually (gt_mem_nhds (ENNReal.coe_pos.2 hε))).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)))).exists
    exact ⟨δ, hδ0, hδ⟩
  obtain ⟨n, ⟨f, hf, hfB⟩, g, hg, hgB⟩ := ((h K (subset_univ K) hK δ hδ).and (h' K hK δ hδ)).exists
  have hf0 : ∀ x ∈ K, f x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (by simp [(hfB x hx).2.1])
  have hinv : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (f x)⁻¹) x := fun x hx =>
    contMDiffAt_inv (hfB x hx).1 (hf0 x hx)
  set w : M → ℍ[ℝ] := fun x => (f x)⁻¹ * g x
  have hw : IsTwisted q w := hf.inv.mul ht.ne_zero (isTwisted_of_mem_gaugeGroup ht hg)
  have hw1 : ∀ x ∈ K, ‖w x‖ = 1 := fun x hx => by
    rw [norm_mul, norm_inv, (hfB x hx).2.1, hg.2.1, inv_one, one_mul]
  refine (H w fun x hx => ⟨?_, hw1 x hx, fun a _ => ?_⟩).not_gt (lt_of_le_of_lt ?_ hδε)
  · exact (contDiff_mul.comp_contMDiffAt ((hinv x hx).prodMk_space (hg.1 x))).of_le (by simp)
  · rw [hw a, inv_mul_cancel_right₀ (ht.ne_zero a)]
  · set F := toForm (gaugeTransform e g (A n) - B')
    have hF : Continuous F := ((hA n).gaugeTransform ht he hg).continuous_toForm_sub hB'
    have h1 : ∀ᵐ x ∂μ, ‖toForm (gaugeTransform e w B - B') x‖ ≤ ‖4 * (δ : ℝ) + 4 * ‖F x‖‖ := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have h1 : ∀ i, ‖toForm (gaugeTransform e w B - B') x i‖ ≤ δ + ‖F x‖ := fun i => by
        show ‖gaugeTransform e w B i x - B' i x‖ ≤ δ + ‖F x‖
        rw [norm_gaugeTransform_sub (hw1 x hx)]
        refine (norm_defect_inv_mul_le (A := A n) ((hfB x hx).1.mdifferentiableAt (by simp))
          ((hinv x hx).mdifferentiableAt (by simp)) (hfB x hx).2.1
          (hg.1.mdifferentiableAt (by simp)) (hg.2.1 x) i).trans
            (add_le_add ((hfB x hx).2.2 i) (PiLp.norm_apply_le (F x) i))
      rw [PiLp.norm_eq_of_L2, Real.norm_of_nonneg (by positivity)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [δ.coe_nonneg, norm_nonneg (F x)]
    refine (eLpNorm_mono_ae h1).trans ((eLpNorm_add_le aestronglyMeasurable_const
      (continuous_const.mul hF.norm).aestronglyMeasurable one_le_two).trans (add_le_add ?_ ?_))
    · rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
      refine le_of_eq (congrArg (· * _) ?_)
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    · refine (eLpNorm_const_smul (4 : ℝ) (fun x => ‖F x‖) 2 μ).trans_le ?_
      rw [eLpNorm_norm, ENNReal.coe_mul]
      gcongr
      exact le_of_eq (by rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]; norm_num)

end Unique

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}

section Asymptotic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x} {s : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Transforms of a connection** have the same limit on the end. -/
theorem IsAsymptotic.gaugeTransform (h : IsProductEnd G f e s R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {B : Fin 4 → M → ℍ[ℝ]}
    {X : Fin 3 → N → ℍ[ℝ]} (hX : IsAsymptotic q hf R j B X) (hB : IsConnection I q B) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup I q) : IsAsymptotic q hf R j (gaugeTransform e g B) X := fun ε hε => by
  obtain ⟨a, ha, H⟩ := hX ε hε
  refine ⟨a, ha, fun t hat => ?_⟩
  have ht0 := ha.trans_le hat
  have hg' := inv_mem_gaugeGroup hg
  refine h.isNearSlice (he := he) ht.ne_zero ht0 (δ := 0) (isTwisted_of_mem_gaugeGroup ht hg')
    (fun x _ => ⟨hg'.1 x, hg'.2.1 x, fun i => ?_⟩) (fun x hx => ?_)
    (fun i => ((hB.gaugeTransform ht he hg) i).1.mdifferentiable (by simp)) (H t hat) (by simp)
  · rw [gaugeTransform_inv_eq hg rfl, sub_self, norm_zero]
  · have hx0 : 0 < s x := ht0.trans_eq hx.symm
    obtain ⟨y, rfl⟩ : ∃ y, j (t, y) = x := ⟨(j.symm x).2, by
      rw [← hx, ← h.fst_symm hx0, Prod.mk.eta, j.right_inv (h.target_eq ▸ hx0)]⟩
    have h1 := (H t hat).energyDensity_le y
    rwa [h.energyDensity_productForm hf he ht0 fun i => (hB i).1.mdifferentiable (by simp) _,
      ← energyDensity_gaugeTransform hg hB] at h1

end Asymptotic

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [CompactSpace N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [MulAction G M] [Fintype G]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e univ} {P : Perturbation (I := I) e q}
  {s τ τ₁ : M → ℝ} {S : SliceTerm hf q} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ}

/-- **Solutions on growing parts of a half at which as many conditions hold as the index allows**
are close to a solution with these conditions, on parts which grow as fast. -/
theorem IsQuietHalf.exists_isClose (hH : IsQuietHalf he P τ₁ s τ S x R j) {m : κ → ℝ}
    (hS : S.IsSteep x m) {c : ℝ} (hC : IsGenericHalf he P hf x R j C m c) {ν : Type*}
    {l : Ultrafilter ν} {r b : ν → ℝ} {A : ν → Fin 4 → M → ℍ[ℝ]}
    (hA : IsGrowingSolution he P s l r A) (hb : Tendsto b l atTop) (hbr : ∀ᶠ n in l, b n < r n)
    {k : κ} (hk : ∀ ε > 0, ∀ᶠ n in l, IsNearSlice q hf (productForm R j (A n)) (x k) (b n) ε)
    {y : ν → ι → M} (hy : ∀ n i, y n i ∈ C.domain i) (h0 : ∀ n, C.value q (A n) (y n) = 0)
    (hup : ∀ δ > 0, ∀ᶠ n in l,
      2 * chargeBefore he s (A n) (b n) + m k - c ≤ 2 * (Fintype.card ι : ℝ) + δ)
    (hneck : ∀ δ > 0, ∀ᶠ n in l, ∫⁻ y in {y | b n ≤ s y ∧ s y < r n},
      ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ) :
    ∃ (A' : ν → Fin 4 → M → ℍ[ℝ]) (B : Fin 4 → M → ℍ[ℝ]) (y' : ι → M),
      (∀ n, IsConnection I q (A' n)) ∧
      (∀ᶠ n in l, ∀ y, s y ≤ 3 / 4 * r n → ∀ i, A' n i y = A n i y) ∧
      IsSolution he P B ∧ (∃ K : ℝ, ∀ i y, ‖B i y‖ ≤ K) ∧ IsAsymptotic q hf R j B (x k) ∧
      (∃ K, HasGap (I := I) e q B K) ∧
      (∀ i, Tendsto (fun n => y n i) l (𝓝 (y' i)) ∧ y' i ∈ C.domain i) ∧ C.value q B y' = 0 ∧
      2 * charge he B + m k - c = 2 * (Fintype.card ι : ℝ) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
        ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A' n)) B ε := by
  have ht := hH.isTwist
  have hs := hH.isNeckTimeFunction
  have hsc := hs.contMDiff.continuous
  obtain ⟨𝓑₁, 𝓑, hQ₁, hQ, hQ'⟩ := hH.exists_hasQuietEnds
  obtain ⟨χ, hχ⟩ := hH.exists_isSlowCutoff
  obtain ⟨N₀, hN₀⟩ := hH.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := hH.exists_isSobolevPiece
  obtain ⟨hE, hfar, B₀, y', hB₀, hB₀K, hB₀k, hconv, hlim, hval, hcharge⟩ :=
    (hH.two_mul_card_le hS hC hA hb hbr hk hy h0).2 hup
  obtain ⟨A', B, hA', hAA', hB, hBK, hgap, hclose⟩ := hA.exists_isClose hQ₁ hQ hQ' hH.isTimeUnion
    hH.continuous_left hH.left_smul hH.isProductEnd hs ht hH.isEndTerm.isLocalOver hχ
    hH.isExhaustion hH.time_smul hN₀ hC₁ hE fun ε hε => by
      obtain ⟨t, ht⟩ := hfar (ε / 2) (by positivity)
      refine ⟨t, ?_⟩
      filter_upwards [ht, hneck (ε / 2) (by positivity)] with n h1 h2
      refine (lintegral_mono_set (t := {y | t < τ y ∧ s y < b n} ∪ {y | b n ≤ s y ∧ s y < r n})
        fun y hy => ?_).trans ((lintegral_union_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_))
      · exact (lt_or_ge (s y) (b n)).imp (⟨hy.1, ·⟩) (⟨·, hy.2⟩)
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_coe_nnreal]
  have hBB : IsGaugeEquivalent e q B₀ B := by
    refine hconv.isGaugeEquivalent_of_eLpNorm he ht hA.isConnection hB₀.isConnection hB.isConnection
      fun K hK ε hε => ?_
    obtain ⟨t, ht'⟩ := (hK.image hsc).bddAbove
    obtain ⟨K', -, hK'⟩ := hclose ε (ENNReal.coe_pos.2 hε)
    filter_upwards [hK', hAA', hA.tendsto.eventually_ge_atTop (4 / 3 * t)] with n ⟨g, hg, hn⟩ hn' hr
    refine ⟨g, hg, ?_⟩
    have h1 : toForm (gaugeTransform e g (A n) - B) =ᵐ[(frameVolume e).restrict K]
        toForm (gaugeTransform e g (A' n) - B) := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
      have h2 := hn' z ((ht' (mem_image_of_mem s hz)).trans (by linarith)) i
      simp only [Pi.sub_apply, PropertyP.gaugeTransform, h2]
    rw [eLpNorm_congr_ae h1]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hn.eLpNorm_le 2 (by simp))
  obtain ⟨g, hg, rfl⟩ := hBB
  have hBk := hB₀k.gaugeTransform hH.isProductEnd he ht hB₀.isConnection hg
  exact ⟨A', _, y', hA', hAA', hB, hBK, hBk, hgap, hlim, by
      rw [hC.isAdmissible.value_gaugeTransform ht he hB₀.isConnection hg, hval, map_zero], by
      rwa [charge_gaugeTransform hg hB₀.isConnection], hclose⟩

end FurtherProofs.PropertyP
