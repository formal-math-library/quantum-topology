/-
The energy of solutions on unions of two halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Carry
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietNecks

/-!
# The energy on unions

On a union of two halves along a neck let the perturbation be made from perturbations of the halves,
which are the same term of the slices on the neck.  Then the charge of a solution bounds its energy,
whatever the length of the neck.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isProductPart_trans`: the neck is a product part.
* `FurtherProofs.PropertyP.TwistedHalf.exists_energy_le`: the charge bounds the energy.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [MulAction G L]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {e' : Fin 4 → (x : L) → TangentSpace I x} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) L}
  {i : OpenPartialHomeomorph L M}

/-- **The neck is a product part.** -/
theorem IsProductEnd.isProductPart_trans (h : IsProductEnd G f e' s R j)
    (hi : IsNeckHalf G e' e i s σ T) :
    IsProductPart G f e (Ioo 0 (2 * T)) (fun y => σ y + T) R (j.trans i) := by
  have h1 : ∀ p : ℝ × N, p.1 ∈ Ioo 0 (2 * T) → p ∈ j.source ∧ j p ∈ i.source := fun p hp => by
    refine ⟨h.mem_source hp.1, ?_⟩
    rw [hi.source_eq]
    exact (h.height p hp.1).trans_lt hp.2
  refine ⟨?_, ?_, ?_, ?_, h.contMDiff_turn, h.turn_mem, fun p k hp => ?_, fun p hp => ?_,
    fun g t y ht => ?_⟩
  · ext p
    refine ⟨fun hp => ?_, fun hp => ⟨(h1 p hp.1).1, (h1 p hp.1).2⟩⟩
    have h2 : 0 < p.1 := (h.source_eq.subset hp.1).1
    have h3 : s (j p) < 2 * T := hi.source_eq.subset hp.2
    exact ⟨⟨h2, (h.height p h2).symm.trans_lt h3⟩, mem_univ _⟩
  · ext y
    have h2 : y ∈ i.target → σ y = s (i.symm y) - T := fun hy => by
      rw [← hi.apply_eq _ (hi.source_eq.subset (i.map_target hy)), i.right_inv hy]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have h3 : 0 < s (i.symm y) := h.target_eq.subset hy.2
      have h4 : σ y < T := hi.target_eq.subset hy.1
      have h5 := h2 hy.1
      exact ⟨by linarith, by linarith⟩
    · have h3 : y ∈ i.target := hi.target_eq.superset (show σ y < T by linarith [hy.2])
      have h4 := h2 h3
      exact ⟨h3, h.target_eq.superset (show 0 < s (i.symm y) by linarith [hy.1])⟩
  · exact hi.identification.contMDiffOn.comp (h.contMDiffOn.mono fun p hp => hp.1)
      fun p hp => hp.2
  · exact h.contMDiffOn_symm.comp (hi.identification.contMDiffOn_symm.mono fun y hy => hy.1)
      fun y hy => hy.2
  · obtain ⟨-, h3⟩ := h1 p hp
    have h4 := mfderiv_comp_apply p (hi.identification.mdifferentiableAt h3)
      ((h.contMDiffAt hp.1).mdifferentiableAt (by simp)) (cylinderFrame f k p)
    refine h4.trans ?_
    rw [h.mfderiv_eq p k hp.1, map_sum]
    simp only [map_smul, hi.identification.mfderiv_eq _ h3]
    rfl
  · show σ (i (j p)) + T = p.1
    rw [hi.apply_eq _ (hi.source_eq.subset (h1 p hp).2), h.height p hp.1, sub_add_cancel]
  · show i (j (t, g • y)) = g • i (j (t, y))
    rw [h.smul g t y ht.1, hi.map_smul g _ (hi.source_eq.subset (h1 (t, y) ht).2)]

end Neck

section Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {i : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}

/-- **The square of the perturbation** on a half, off the neck. -/
theorem IsNeckHalf.setLIntegral_toFun_eq (h : IsNeckHalf G e' e i s σ T)
    (hs : IsNeckTimeFunction G e' s) (hσ : Measurable σ) (hT : 1 ≤ T)
    {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) e' q}
    (hP : P'.IsCarriedBy P (fun x => max 0 (s x)) i) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) :
    ∫⁻ y in {y | σ y + T ≤ 1}, ENNReal.ofReal (∑ k, ‖P.toFun A k y‖ ^ 2) ∂frameVolume e =
      ∫⁻ x in {x | s x ≤ 1}, ENNReal.ofReal (∑ k, ‖P'.toFun (fun k => carry i s T (A k)) k x‖ ^ 2)
        ∂frameVolume e' := by
  have h0 : Continuous fun y => ∑ k, ‖P.toFun A k y‖ ^ 2 :=
    continuous_finsetSum _ fun k _ => (P.contMDiff k hA).continuous.norm.pow 2
  obtain ⟨h1, h2⟩ := h.map_restrict (e := e) (e' := e') hσ (K := Iic 1) measurableSet_Iic
    fun t ht => (show t ≤ 1 from ht).trans_lt (by linarith)
  change ∫⁻ y in {y | σ y + T ∈ Iic 1}, _ ∂_ = ∫⁻ x in s ⁻¹' Iic 1, _ ∂_
  rw [← h2, lintegral_map' h0.measurable.ennreal_ofReal.aemeasurable h1]
  refine setLIntegral_congr_fun (hs.contMDiff.continuous.measurable measurableSet_Iic)
    fun x hx => ?_
  have hx1 : s x ≤ 1 := hx
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hP.toFun_eq k hA (h.isConnection_carry hs hA) (h.source_eq.superset (hx1.trans_lt
    (by linarith))) fun z hz k => (carry_eq ?_).symm]
  exact (le_max_right 0 (s z)).trans (hz.trans_le (max_le (by linarith) (by linarith)))

end Square

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

section Half

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {κ : Type*}
  {P : Perturbation (I := I) e q} {s τ τ₁ : M → ℝ} {S : SliceTerm hf q}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The square of the perturbation** off the neck is bounded in the mean. -/
theorem IsQuietHalf.exists_setLIntegral_toFun_le (hH : IsQuietHalf he P τ₁ s τ S x R j) :
    ∃ V : ℝ≥0, ∀ A, IsConnection I q A →
      ∫⁻ y in {y | s y ≤ 1}, ENNReal.ofReal (∑ i, ‖P.toFun A i y‖ ^ 2) ∂frameVolume e ≤ V := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hsc := hH.isNeckTimeFunction.contMDiff.continuous
  obtain ⟨r, hr⟩ := hH.exists_toFun_eq_zero
  set L := {y | τ y ≤ max 1 r}
  have hL : IsCompact L := hH.isExhaustion.isCompact_le _
  refine ⟨P.bound ^ 2 * (frameVolume e L).toNNReal, fun A hA => ?_⟩
  have h1 : ∀ y ∈ {y | s y ≤ 1}, ENNReal.ofReal (∑ i, ‖P.toFun A i y‖ ^ 2) ≤
      L.indicator (fun _ => (P.bound : ℝ≥0∞) ^ 2) y := fun y hy => by
    by_cases hyL : y ∈ L
    · rw [indicator_of_mem hyL]
      refine ENNReal.ofReal_le_of_le_toReal ((Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ =>
        norm_nonneg _).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (P.sum_norm_le hA y) 2))
    · have h1 : max 1 r < τ y := not_le.1 hyL
      have h2 : r < τ₁ y := by
        rcases hH.isTimeUnion.pos_or_pos y ((le_max_left _ _).trans_lt h1) with h3 | h3
        · exact ((le_max_right _ _).trans_lt h1).trans_eq (hH.isTimeUnion.left y h3)
        · have h4 := hH.isTimeUnion.right y h3
          linarith [le_max_left 1 r, show s y ≤ 1 from hy]
      simp [hr A hA _ y h2]
  refine (setLIntegral_mono' (measurableSet_le hsc.measurable measurable_const) h1).trans
    ((setLIntegral_le_lintegral _ _).trans_eq ?_)
  rw [lintegral_indicator_const hL.measurableSet, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hL.measure_ne_top, ENNReal.coe_pow]

end Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece]

/-- **The energy of solutions on unions** of two halves along a neck is bounded by the charge,
whatever the length of the neck. -/
theorem TwistedHalf.exists_energy_le {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}
    {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist}
    {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P₁ L.time L.neckTime L.endTime S x A L.neck)
    (hR : IsQuietHalf R.toPiece.isLocalFrameOn P₂ R.time R.neckTime R.endTime S'
      (fun k => -x k) (fun y => -A y) R.neck) {β : ℝ}
    (hβ : ∀ B, IsConnection J pairTwist B → |S.function B| ≤ β) (a : ℝ) :
    ∃ K : ℝ≥0, ∀ (X : TwistedSpace) i k σ T, 1 ≤ T →
      IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime
        σ T →
      ∀ P : Perturbation (I := 𝓡 4) X.frame pairTwist,
        P₁.IsCarriedBy P (fun x => max 0 (L.neckTime x)) i →
        P₂.IsCarriedBy P (fun x => max 0 (R.neckTime x)) k →
        ∀ B, IsSolution X.isLocalFrameOn P B → charge X.isLocalFrameOn B ≤ a →
          ∫⁻ y, ENNReal.ofReal (energyDensity X.isLocalFrameOn B y) ∂frameVolume X.frame ≤ K := by
  obtain ⟨ε, hε, D, hD⟩ := hL.isQuietSystem.exists_isBoundedOnNecks hL.isTwist_slice
  obtain ⟨V₁, hV₁⟩ := hL.exists_setLIntegral_toFun_le
  obtain ⟨V₂, hV₂⟩ := hR.exists_setLIntegral_toFun_le
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * Real.pi ^ 2 * a + (V₁ + V₂ : ℝ≥0) / 2 + 2 * β) / ε)
  refine ⟨(4 * Real.pi ^ 2 * a + (V₁ + V₂ : ℝ≥0) + (n + 1) * D).toNNReal,
    fun X i₀ k σ T hT h P hP₁ hP₂ B hB hBa => ?_⟩
  have hB' := hB.isConnection
  have hσ := h.time.contMDiff.continuous.measurable
  rw [← ofReal_integral_eq_lintegral_ofReal hB.integrable (.of_forall (energyDensity_nonneg _ _))]
  refine ENNReal.ofReal_le_ofReal ((hL.isProductEnd.isProductPart_trans
    h.left).integral_energyDensity_le isOpen_Ioo X.isTwist hL.isTwist_slice (hσ.add_const T) hD hε
      hβ (a := 1) (b := 2 * T - 1) (by linarith) (Icc_subset_Ioo one_pos (by linarith)) hB
      (fun t ht i y => ?_) ?_ hBa (by
        rw [div_le_iff₀ hε] at hn
        linarith))
  · have hC := h.left.isConnection_carry h.time_left hB'
    have ht0 : 0 < t := one_pos.trans_le ht.1
    have h1 : ∀ y, L.neckTime (L.neck (t, y)) = t := fun y => L.isProductEnd.height (t, y) ht0
    have h2 := hL.isEndTerm.toFun_eq i y hC ht0
    rw [one_smul] at h2
    refine (Finset.sum_congr rfl fun m _ => ?_).trans (h2.trans ?_)
    · refine congrArg (selfDualTurn (A y) i m • ·) (hP₁.toFun_eq m hB' hC (h.left.source_eq.superset
        ((h1 y).trans_lt (by linarith [ht.2]))) fun z hz m => (carry_eq ?_).symm)
      exact (le_max_right 0 _).trans ((hz.trans (congrArg (max 0) (h1 y))).trans_le
        (max_le (by linarith) ht.2))
    · have h3 : ∀ n z, carry i₀ L.neckTime T (B n) (L.neck (t, z)) = B n (i₀ (L.neck (t, z))) :=
        fun n z => carry_eq ((h1 z).trans_le ht.2)
      refine congrArg (S.toFun · i y) (funext fun m => funext fun z => ?_)
      simp only [sliceForm, productForm, h3]
      rfl
  · have h0 : Continuous fun y => ∑ k, ‖P.toFun B k y‖ ^ 2 :=
      continuous_finsetSum _ fun k _ => (P.contMDiff k hB').continuous.norm.pow 2
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => by positivity)
      h0.aestronglyMeasurable]
    refine ENNReal.toReal_le_coe_of_le_coe ((lintegral_mono_set
      (t := {y | σ y + T ≤ 1} ∪ {y | -σ y + T ≤ 1}) fun y hy => ?_).trans
        ((lintegral_union_le _ _ _).trans ((add_le_add ?_ ?_).trans_eq (by push_cast; rfl))))
    · by_contra h1
      obtain ⟨h2, h3⟩ : ¬σ y + T ≤ 1 ∧ ¬-σ y + T ≤ 1 := not_or.1 h1
      exact hy ⟨not_le.1 h2, by linarith⟩
    · exact (h.left.setLIntegral_toFun_eq h.time_left hσ hT hP₁ hB').trans_le
        (hV₁ _ (h.left.isConnection_carry h.time_left hB'))
    · exact (h.right.setLIntegral_toFun_eq h.time_right hσ.neg hT hP₂ hB').trans_le
        (hV₂ _ (h.right.isConnection_carry h.time_right hB'))

end FurtherProofs.PropertyP
