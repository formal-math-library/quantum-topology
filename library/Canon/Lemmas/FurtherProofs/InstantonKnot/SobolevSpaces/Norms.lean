/-
The norms of the weighted Sobolev spaces over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ChartVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.PairReading

/-!
# The norms of the weighted Sobolev spaces

The norms in the charts of a smooth path of pairs with compact support are comparable to the norms
of the section over the cylinder that it gives after the weight, and these sections are dense in
those of class `L²_1`.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_testJet`: the norms.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.ConvexCharts InstantonFloer.Admissible

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

namespace MetricBundle.IsJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : M → V} {J : F.jets}

/-- The norm of the section of a pair. -/
theorem enorm_jetValue_sq (h : F.IsJet J.1 w) :
    ‖F.jetValue J‖ₑ ^ 2 = ∫⁻ x, F.orderSize 0 w x ^ 2 ∂T.volume := by
  rw [Lp.enorm_def, eLpNorm_two_sq]
  exact lintegral_congr_ae (h.fst_ae_eq.mono fun x hx => by
    simp only [MetricBundle.orderSize_zero]; rw [← hx]; rfl)

/-- The norm of a pair. -/
private theorem enorm_sq (h : F.IsJet J.1 w) :
    ‖J‖ₑ ^ 2 = ∫⁻ x, (‖w x‖ₑ ^ 2 + ‖F.gradient w x‖ₑ ^ 2) ∂T.volume := by
  have h1 : ‖J‖ₑ ^ 2 = ‖J.1.fst‖ₑ ^ 2 + ‖J.1.snd‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have h2 : Measurable fun x => ‖w x‖ₑ ^ 2 := (measurable_orderSize 0 h.isSmooth).pow_const 2
  rw [h1, Lp.enorm_def, Lp.enorm_def, eLpNorm_two_sq, eLpNorm_two_sq, lintegral_add_left h2]
  exact congrArg₂ (· + ·) (lintegral_congr_ae (h.fst_ae_eq.mono fun x hx => by simp only [hx]))
    (lintegral_congr_ae (h.snd_ae_eq.mono fun x hx => by simp only [hx]))

/-- The norm of a pair is at most the size of the section with its derivative. -/
theorem enorm_sq_le (h : F.IsJet J.1 w) :
    ‖J‖ₑ ^ 2 ≤ ∫⁻ x, F.orderSize 1 w x ^ 2 ∂T.volume := by
  rw [h.enorm_sq]
  refine lintegral_mono fun x => ?_
  rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, add_sq]
  exact add_le_add le_self_add le_rfl

/-- The size of a section with its derivative is at most twice the norm of the pair. -/
theorem lintegral_le (h : F.IsJet J.1 w) :
    ∫⁻ x, F.orderSize 1 w x ^ 2 ∂T.volume ≤ 2 * ‖J‖ₑ ^ 2 := by
  rw [h.enorm_sq, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  have h1 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖w x‖ₑ ‖F.gradient w x‖ₑ one_le_two
  norm_num at h1
  exact h1

end MetricBundle.IsJet

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [CompactSpace M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} {ε : ℝ}

theorem weightedPair_add (u v : ℝ → FramePair A) : weightedPair (I := I) g ho hA ε (u + v) =
    fun q => weightedPair (I := I) g ho hA ε u q + weightedPair (I := I) g ho hA ε v q :=
  funext fun q => (congrArg (Real.exp (ε * q.1) • ·) (Subtype.ext <| WithLp.ofLp_injective 2 <|
    Prod.ext (congrFun (toSection_add g ho hA (u q.1).1 (v q.1).1) q.2)
      (congrFun (toForm_add g ho hA (u q.1).2 (v q.1).2) q.2))).trans (smul_add _ _ _)

theorem weightedPair_smul (c : ℝ) (u : ℝ → FramePair A) :
    weightedPair (I := I) g ho hA ε (c • u) = fun q => c • weightedPair (I := I) g ho hA ε u q :=
  funext fun q => (congrArg (Real.exp (ε * q.1) • ·) (Subtype.ext <| WithLp.ofLp_injective 2 <|
    Prod.ext (congrFun (toSection_smul g ho hA c (u q.1).1) q.2)
      (congrFun (toForm_smul g ho hA c (u q.1).2) q.2))).trans (smul_comm _ _ _)

variable [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] in
theorem hasCompactSupport_weightedPair {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) :
    HasCompactSupport (weightedPair (I := I) g ho hA ε φ) := by
  obtain ⟨R, hR⟩ := hφ.2.2
  refine .intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun q hq => ?_
  have h : R < |q.1| := not_le.1 fun h => hq ⟨abs_le.1 h, mem_univ _⟩
  have h0 := congrFun (weightedPair_smul (I := I) g ho hA (ε := ε) 0 0) q
  rw [zero_smul, zero_smul] at h0
  exact (congrArg (fun u => Real.exp (ε * q.1) • toPair (I := I) g ho hA u q.2) (hR _ h)).trans h0

variable (hB : P.IsConnection B)

/-- **Smooth sections with compact support** come from paths of pairs. -/
theorem exists_weightedPair_eq {w : ℝ × M → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsSmooth w)
    (hc : HasCompactSupport w) (ε : ℝ) :
    ∃ φ : testSubmodule P, weightedPair (I := I) g ho hA ε φ = w := by
  obtain ⟨R, hR⟩ := (hc.isCompact.image continuous_fst).isBounded.exists_norm_le
  let u (t : ℝ) : pairForms P := (pairEquiv (I := I) g ho hA hB).symm (hw.path t)
  have hu (t : ℝ) (h : R < |t|) : u t = 0 := by
    have h' : hw.path t = 0 := DFunLike.ext _ _ fun x => by_contra fun hx =>
      (hR t ⟨(t, x), subset_tsupport _ hx, rfl⟩).not_gt h
    rw [← map_zero (pairEquiv (I := I) g ho hA hB).symm, ← h']
  refine ⟨⟨fun t => Real.exp (-ε * t) • (u t).1, fun t => (pairForms P).smul_mem _ (u t).2,
    fun i => contDiffOn_weighted (u := fun t => (u t).1) ?_, R, fun t ht => ?_⟩,
    funext fun q => ?_⟩
  · exact (contDiffOn_components_path g ho hA hB i hw).congr fun q hq =>
      Prod.ext (if_pos hq.2) (funext fun μ => if_pos hq.2)
  · exact (congrArg (fun v : pairForms P => Real.exp (-ε * t) • v.1) (hu t ht)).trans (smul_zero _)
  · have h := congrArg (fun v => v q.2) (map_smul (pairEquiv (I := I) g ho hA hB)
      (Real.exp (-ε * q.1)) (u q.1))
    refine (congrArg (Real.exp (ε * q.1) • ·) h).trans ?_
    rw [LinearEquiv.apply_symm_apply, SmoothSection.coe_smul, Pi.smul_apply, smul_smul,
      ← Real.exp_add]
    simp

omit [I.Boundaryless] in
include hA in
/-- Finitely many compact parts of the charts of the cover fill the manifold. -/
theorem exists_compact_cover : ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3)),
    (s : Set A.Index) ⊆ charts A ∧ (∀ i, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧
      univ ⊆ ⋃ i ∈ s, A.chart i '' C i := by
  have hO (i : A.Index) := A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  obtain ⟨b, hb, hbf, h⟩ := isCompact_univ.elim_finite_subcover_image (b := charts A)
    (fun i _ => hO i) fun p _ => by
      obtain ⟨i, hi, hp⟩ := (exists_countable_cover A).choose_spec.2 p
      exact mem_biUnion hi hp
  obtain ⟨K, hK, hKi, h⟩ := isCompact_univ.finite_compact_cover hbf.toFinset _
    (fun i _ => hO i) (by simpa using h)
  refine ⟨hbf.toFinset, fun i => inv A i '' K i, by simpa using hb, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hK i).image_of_continuousOn
      ((wholeSection (I := I) (hA i)).contMDiffOn_toFun.continuousOn.mono (hKi i))
  · rintro _ ⟨p, hp, rfl⟩
    exact (inv_spec (hKi i hp)).1
  · rw [h]
    exact iUnion₂_mono fun i _ p hp => ⟨_, ⟨p, hp, rfl⟩, (inv_spec (hKi i hp)).2⟩

section Bounds

variable {C : Set (Coord 3)} (hC : IsCompact C) (m : ℕ)
include hC

/-- The norms in a chart are bounded by the covariant derivatives. -/
theorem exists_normSq_le {i : A.Index} (hCi : C ⊆ A.domain i) : ∃ K : ℝ≥0, ∀ ε,
    ∀ φ ∈ testSections P, normSq ε m i C φ ≤
      K * ∫⁻ q, (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.orderSize m
        (weightedPair (I := I) g ho hA ε φ) q ^ 2
          ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume := by
  set F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs
  obtain ⟨K, hK⟩ := exists_enorm_iteratedFDeriv_valueAt_le (I := I) g ho hA hB hC hCi m
  obtain ⟨K', hK'⟩ := exists_lintegral_chart_le (I := I) g ho hA hC hCi
  refine ⟨(m + 1 : ℕ) * (K ^ 2 * K'), fun ε φ hφ => ?_⟩
  set w := weightedPair (I := I) g ho hA ε φ
  have hw : F.cylinder.IsSmooth w := isSmooth_weightedPair (I := I) g ho hA hφ hB
  have h1 := hK' _ ((MetricBundle.measurable_orderSize m hw).pow_const 2)
  refine (Finset.sum_le_card_nsmul _ _ (K ^ 2 * (K' * ∫⁻ q, F.cylinder.orderSize m w q ^ 2
    ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume)) fun l hl => ?_).trans_eq
      (by simp [mul_assoc])
  refine le_trans ?_ (mul_le_mul' le_rfl h1)
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono' (MeasurableSet.univ.prod hC.measurableSet) fun p hp => ?_
  rw [← mul_pow]
  exact pow_le_pow_left' (hK ε φ hφ p.1 p.2 hp.2 l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) 2

/-- The covariant derivatives are bounded by the norms in a chart. -/
theorem exists_lintegral_orderSize_le (k : (frameCover (I := I) g ho hA).Index)
    (hCk : C ⊆ A.domain k.1) : ∃ K : ℝ≥0, ∀ ε, ∀ φ ∈ testSections P,
      ∫⁻ q in univ ×ˢ (A.chart k.1 '' C),
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.orderSize m
          (weightedPair (I := I) g ho hA ε φ) q ^ 2
            ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume ≤
        K * normSq ε m k.1 C φ := by
  set F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs
  obtain ⟨K, hK⟩ := exists_orderSize_weightedPair_le (I := I) g ho hA hB hC k hCk m
  obtain ⟨K', hK'⟩ := exists_lintegral_image_le (I := I) g ho hA hC hCk
  refine ⟨K' * (K ^ 2 * (m + 1 : ℕ)), fun ε φ hφ => ?_⟩
  set w := weightedPair (I := I) g ho hA ε φ
  have hw : F.cylinder.IsSmooth w := isSmooth_weightedPair (I := I) g ho hA hφ hB
  refine (hK' _ ((MetricBundle.measurable_orderSize m hw).pow_const 2)).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [normSq, ← lintegral_finsetSum' _ fun l _ => aemeasurable_derivs (hφ.2.1 k.1) hC hCk l,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' (MeasurableSet.univ.prod hC.measurableSet) fun p hp => ?_
  refine (pow_le_pow_left' (hK ε φ hφ p.1 p.2 hp.2) 2).trans ?_
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.range (m + 1)) (fun l =>
    ‖iteratedFDeriv ℝ l (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ k.1 q) p‖ₑ)
      one_le_two
  norm_num at h
  rw [mul_pow]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul' le_rfl h

end Bounds

/-- The norms in a chart are bounded by the norms over the cylinder. -/
theorem exists_normSq_le_enorm {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) : ∃ K : ℝ≥0, ∀ ε, ∀ φ ∈ testSections P,
      ∀ J : PairJets (I := I) g ho hA hB,
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
          (weightedPair (I := I) g ho hA ε φ) → normSq ε 1 i C φ ≤ K * ‖J‖ₑ ^ 2 ∧
        normSq ε 0 i C φ ≤ K *
          ‖(quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue J‖ₑ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_normSq_le (I := I) g ho hA hB hC 1 hCi
  obtain ⟨K', hK'⟩ := exists_normSq_le (I := I) g ho hA hB hC 0 hCi
  refine ⟨K * 2 + K', fun ε φ hφ J hJ => ⟨(hK ε φ hφ).trans ?_, (hK' ε φ hφ).trans ?_⟩⟩
  · refine (mul_le_mul' le_rfl hJ.lintegral_le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' (by push_cast; exact le_self_add) le_rfl
  · rw [← hJ.enorm_jetValue_sq]
    exact mul_le_mul' (by push_cast; exact le_add_self) le_rfl

/-- **Smooth sections with compact support** as sections over the cylinder of class `L²_1`. -/
theorem exists_linearMap_isJet (ε : ℝ) : ∃ J : testSubmodule P →ₗ[ℝ] PairJets (I := I) g ho hA hB,
    DenseRange J ∧ ∀ φ : testSubmodule P,
      (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsJet (J φ).1
        (weightedPair (I := I) g ho hA ε φ) := by
  have h (φ : testSubmodule P) := (isSmooth_weightedPair (I := I) g ho hA φ.2 (ε := ε)
    hB).exists_isJet (hasCompactSupport_weightedPair g ho hA φ.2)
  choose J hJ using h
  refine ⟨{ toFun := J, map_add' := fun φ ψ => ?_, map_smul' := fun c φ => ?_ }, fun K => ?_, hJ⟩
  · exact Subtype.ext ((hJ (φ + ψ)).eq (weightedPair_add g ho hA φ ψ ▸ (hJ φ).add (hJ ψ)))
  · exact Subtype.ext ((hJ (c • φ)).eq (weightedPair_smul g ho hA c φ ▸ (hJ φ).smul c))
  · refine MetricBundle.jets_induction (P := fun K => K ∈ closure (range J)) isClosed_closure
      (fun K w hc hK => ?_) K
    obtain ⟨φ, rfl⟩ := exists_weightedPair_eq g ho hA hB hK.isSmooth hc ε
    exact subset_closure ⟨φ, Subtype.ext ((hJ φ).eq hK)⟩

/-- The integrals over the cylinder are bounded by the norms in the charts of a cover. -/
theorem exists_lintegral_le_sum {s : Finset A.Index} {C : A.Index → Set (Coord 3)}
    (hs : (s : Set A.Index) ⊆ charts A) (hC : ∀ i, IsCompact (C i) ∧ C i ⊆ A.domain i)
    (h : univ ⊆ ⋃ i ∈ s, A.chart i '' C i) (m : ℕ) : ∃ K : ℝ≥0, ∀ ε, ∀ φ ∈ testSections P,
      ∫⁻ q, (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.orderSize m
        (weightedPair (I := I) g ho hA ε φ) q ^ 2
          ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume ≤
        K * ∑ i ∈ s, normSq ε m i (C i) φ := by
  choose K hK using fun k : s => exists_lintegral_orderSize_le (I := I) g ho hA hB (hC k).1 m
    ⟨k, hs k.2⟩ (hC k).2
  refine ⟨∑ k, K k, fun ε φ hφ => ?_⟩
  have h' : (univ : Set (ℝ × M)) ⊆ ⋃ k : s, univ ×ˢ (A.chart k '' C k) := fun q _ => by
    obtain ⟨i, hi, hq⟩ := mem_iUnion₂.1 (h (mem_univ q.2))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, mem_univ _, hq⟩
  rw [← setLIntegral_univ, ← Finset.sum_coe_sort s fun i => normSq ε m i (C i) φ, Finset.mul_sum]
  refine (lintegral_mono_set h').trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun k _ => (hK k ε φ hφ).trans (mul_le_mul'
    (mod_cast Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ k)) le_rfl)

/-- The norms over the cylinder are bounded by the norms in finitely many charts. -/
theorem exists_enorm_le_sum : ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3)) (K : ℝ≥0),
    (∀ i ∈ s, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ ε, ∀ φ ∈ testSections P,
      ∀ J : PairJets (I := I) g ho hA hB,
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
          (weightedPair (I := I) g ho hA ε φ) → ‖J‖ₑ ^ 2 ≤ K * ∑ i ∈ s, normSq ε 1 i (C i) φ ∧
        ‖(quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue J‖ₑ ^ 2 ≤
          K * ∑ i ∈ s, normSq ε 0 i (C i) φ := by
  obtain ⟨s, C, hs, hC, h⟩ := exists_compact_cover (I := I) hA
  obtain ⟨K, hK⟩ := exists_lintegral_le_sum (I := I) g ho hA hB hs hC h 1
  obtain ⟨K', hK'⟩ := exists_lintegral_le_sum (I := I) g ho hA hB hs hC h 0
  refine ⟨s, C, K + K', fun i _ => hC i, fun ε φ hφ J hJ => ⟨?_, ?_⟩⟩
  · exact (hJ.enorm_sq_le.trans (hK ε φ hφ)).trans
      (mul_le_mul' (by push_cast; exact le_self_add) le_rfl)
  · exact (hJ.enorm_jetValue_sq.trans_le (hK' ε φ hφ)).trans
      (mul_le_mul' (by push_cast; exact le_add_self) le_rfl)

/-- **The norms in the charts** of smooth sections with compact support are those over the
cylinder. -/
theorem exists_testJet (ε : ℝ) : ∃ J : testSubmodule P →ₗ[ℝ] PairJets (I := I) g ho hA hB,
    DenseRange J ∧ (∀ φ : testSubmodule P,
      (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsJet (J φ).1
        (weightedPair (I := I) g ho hA ε φ)) ∧
    (∀ i C, IsCompact C → C ⊆ A.domain i → ∃ K : ℝ≥0, ∀ φ : testSubmodule P,
      normSq ε 1 i C φ ≤ K * ‖J φ‖ₑ ^ 2 ∧ normSq ε 0 i C φ ≤ K *
        ‖(quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue (J φ)‖ₑ ^ 2) ∧
    ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3)) (K : ℝ≥0),
      (∀ i ∈ s, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ φ : testSubmodule P,
        ‖J φ‖ₑ ^ 2 ≤ K * ∑ i ∈ s, normSq ε 1 i (C i) φ ∧
        ‖(quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue (J φ)‖ₑ ^ 2 ≤
          K * ∑ i ∈ s, normSq ε 0 i (C i) φ := by
  refine (exists_linearMap_isJet (I := I) g ho hA hB ε).imp fun J h => ⟨h.1, h.2, fun i C hC hCi =>
    (exists_normSq_le_enorm (I := I) g ho hA hB hC hCi).imp fun K hK φ => hK ε φ φ.2 _ (h.2 φ), ?_⟩
  exact (exists_enorm_le_sum (I := I) g ho hA hB).imp fun s hs => hs.imp fun C hC => hC.imp
    fun K hK => ⟨hK.1, fun φ => hK.2 ε φ φ.2 _ (h.2 φ)⟩

end Official

end FurtherProofs.InstantonKnot
