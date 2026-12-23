/-
Solutions which converge uniformly on compact sets have transforms which converge with all
derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.SmoothTransforms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.QuietCut

/-!
# Transforms which converge on compact sets

Connections solve the perturbed equation of anti-self-duality on larger and larger sets, and they
converge to a solution, uniformly on compact sets and modulo gauge transformations.  Then they have
transforms which converge to it with all derivatives on compact sets.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.IsSliceBound.exists_isSmoothLimit_of_norm_sub_le`: the
  transforms.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter AffineMap
open FurtherProofs.PropertyP (FormSpace IsExhaustion selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {B : M → FormSpace}

/-- **Solutions near a solution on a compact set** agree on a smaller one with connections which are
near it everywhere. -/
private theorem exists_isConnection_of_norm_sub_le (hB : F.IsSolution P.toFun B) {K : Set M}
    (hK : IsCompact K) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ L, IsCompact L ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A,
      F.IsConnection A → (∀ x ∈ L, P.equation A x = 0 ∧ ‖A x - B x‖ ≤ δ) → ∃ A',
        F.IsConnection A' ∧ (∀ᶠ x in 𝓝ˢ K, A' x = A x) ∧
          (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (A' - B) p T.volume ≤ ε) ∧
            eLpNorm (P.equation A') 2 T.volume ≤ ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K₁, hK₁, hKK⟩ := exists_compact_superset hK
  obtain ⟨φ, hφ1, hφ0, hφ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK.isClosed hKK
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := φ.contMDiff
  obtain ⟨D, hD⟩ := (MetricBundle.isSmooth_trivial (T := T).2 hφ).exists_orderSize_le_of_isCompact
    hK₁ 1
  have hD' (x : M) (hx : x ∈ K₁) (i : Fin 4) : |frameDeriv T.frame i φ x| ≤ D := by
    have h1 : ‖(MetricBundle.trivial T ℝ).gradient φ x‖ₑ ≤ D := le_add_self.trans (hD x hx)
    have h2 := (PiLp.norm_apply_le ((MetricBundle.trivial T ℝ).gradient φ x) i).trans
      (enorm_le_coe.1 h1)
    rwa [MetricBundle.gradient_apply, MetricBundle.deriv_trivial] at h2
  obtain ⟨L, hL, hLK⟩ := P.exists_isCompact hK₁
  have hS : IsCompact (K₁ ∪ L) := hK₁.union hL
  set g : M → ℝ≥0∞ := (K₁ ∪ L).indicator fun _ => 1
  have hg : Measurable g := measurable_const.indicator hS.measurableSet
  have hgp (p : ℝ≥0∞) (hp : p ≠ 0) : eLpNorm g p T.volume ≠ ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet]
    have := isFiniteMeasure_restrict.2 (hS.measure_ne_top (μ := T.volume))
    exact (memLp_const_enorm (by simp)).2.ne
  have hg1 (y : M) (hy : y ∈ K₁ ∪ L) : g y = 1 := indicator_of_mem hy _
  set c : ℝ≥0 := 12 * (D + 1) + 2 * P.majorant.bound
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (c + 1) * (eLpNorm g 2 T.volume + eLpNorm g 4 T.volume)) (b := ε) (by
      have h2 := hgp 2 (by simp)
      have h4 := hgp 4 (by simp)
      finiteness) hε.ne'
  refine ⟨K₁ ∪ L, hS, min δ 1, lt_min hδ one_pos, fun A hA hAB => ?_⟩
  set A' : M → FormSpace := fun y => lineMap (B y) (A y) (φ y)
  have hA' : F.IsConnection A' := hB.1.lineMap hA hφ
  have hA'B (y : M) : A' y - B y = φ y • (A y - B y) := by
    simp [A', lineMap_apply_module']
  have h1 (y : M) (hy : y ∈ K₁ ∪ L) : ‖A y - B y‖ₑ ≤ δ * g y := by
    rw [hg1 y hy, mul_one]
    exact enorm_le_coe.2 ((hAB y hy).2.trans (min_le_left _ _))
  have h2 (y : M) : ‖A' y - B y‖ₑ ≤ δ * g y := by
    by_cases hy : y ∈ K₁
    · rw [hA'B, enorm_smul]
      refine (mul_le_of_le_one_left' ?_).trans (h1 y (.inl hy))
      rw [Real.enorm_of_nonneg (hφ01 y).1]
      exact ENNReal.ofReal_le_one.2 (hφ01 y).2
    · rw [hA'B, hφ0 y hy, zero_smul, enorm_zero]
      exact zero_le
  have hBy (y : M) : selfDualForm (F.selfDualCurvature B) y + P.toFun B y = 0 :=
    congrFun (isSolution_iff.1 hB).2 y
  have h3 (y : M) : ‖P.equation A' y‖ₑ ≤
      (12 * (D + 1) : ℝ≥0) * (δ * g y) + 2 * P.majorant.toFun (fun y => δ * g y) y := by
    by_cases hy : y ∈ K₁
    · refine (enorm_lineMap_le hB.1 hA hφ hφ01 (D := D) (m := 1) (hD' y hy)
        ((hAB y (.inl hy)).2.trans (min_le_right _ _)) (hBy y) (hAB y (.inl hy)).1).trans
          (add_le_add (mul_le_mul_right (h1 y (.inl hy)) _) (mul_le_mul_right ?_ _))
      rw [hLK _ _ (eqOn_indicator.symm) hy]
      exact P.majorant.mono (fun z => indicator_le' (fun z hz => h1 z (.inr hz))
        (fun _ _ => zero_le) z) y
    · have h4 : A' =ᶠ[𝓝 y] B := eventually_of_mem (hK₁.isClosed.isOpen_compl.mem_nhds hy)
        fun z hz => by simp [A', hφ0 z hz]
      have h5 : selfDualForm (F.selfDualCurvature A') y =
          selfDualForm (F.selfDualCurvature B) y := by
        simp [selfDualForm, QuaternionBundle.selfDualCurvature,
          QuaternionBundle.curvature_congr h4]
      have h6 : P.equation A' y = P.toFun A' y - P.toFun B y := by
        show selfDualForm (F.selfDualCurvature A') y + P.toFun A' y = _
        rw [h5, eq_neg_of_add_eq_zero_left (hBy y)]
        abel
      rw [h6]
      refine (enorm_toFun_sub_le hA' hB.1 y).trans ((P.majorant.mono h2 y).trans
        (le_add_left (le_mul_of_one_le_left' one_le_two)))
  have hδg : Measurable fun y => δ * g y := hg.const_mul _
  have h4 (p : ℝ≥0∞) : eLpNorm (fun y => δ * g y) p T.volume ≤ δ * eLpNorm g p T.volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun _ => le_rfl) p
  refine ⟨A', hA', ?_, fun p hp => ?_, ?_⟩
  · filter_upwards [hφ1] with x hx
    simp [A', hx]
  · refine (eLpNorm_mono_enorm h2).trans ((h4 p).trans (le_trans ?_ hδε.le))
    refine mul_le_mul_right (le_trans ?_ (le_mul_of_one_le_left' le_add_self)) _
    rcases hp with rfl | rfl
    exacts [le_self_add, le_add_self]
  · have h5 := P.majorant.eLpNorm_le hδg one_le_two
    have h6 (b : ℝ≥0) (f : M → ℝ≥0∞) :
        eLpNorm (fun y => b * f y) 2 T.volume ≤ b * eLpNorm f 2 T.volume :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun _ => le_rfl) 2
    calc eLpNorm (P.equation A') 2 T.volume
      _ ≤ (12 * (D + 1) : ℝ≥0) * eLpNorm (fun y => δ * g y) 2 T.volume +
          (2 : ℝ≥0) * (P.majorant.bound * eLpNorm (fun y => δ * g y) 2 T.volume) :=
        (eLpNorm_mono_enorm h3).trans ((eLpNorm_add_le (hδg.const_mul _).aestronglyMeasurable
          ((P.majorant.measurable hδg).const_mul _).aestronglyMeasurable one_le_two).trans
            (add_le_add (h6 _ _) ((h6 2 _).trans (mul_le_mul_right h5 _))))
      _ = c * eLpNorm (fun y => δ * g y) 2 T.volume := by
        push_cast [c]
        ring
      _ ≤ (c + 1) * (δ * (eLpNorm g 2 T.volume + eLpNorm g 4 T.volume)) :=
        mul_le_mul' le_self_add ((h4 2).trans (mul_le_mul_right le_self_add _))
      _ = δ * ((c + 1) * (eLpNorm g 2 T.volume + eLpNorm g 4 T.volume)) := mul_left_comm _ _ _
      _ ≤ ε := hδε.le

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The equation on a compact set only depends on the connection near a larger one. -/
theorem exists_equation_congr (P : Perturbation F) {K : Set M} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ A A', F.IsConnection A → F.IsConnection A' → (∀ᶠ x in 𝓝ˢ L, A' x = A x) →
      ∀ x ∈ K, P.equation A' x = P.equation A x := by
  obtain ⟨L, hL, hLK⟩ := P.exists_isCompact hK
  refine ⟨K ∪ L, hK.union hL, fun A A' hA hA' h x hx => ?_⟩
  have h1 : selfDualForm (F.selfDualCurvature A') x = selfDualForm (F.selfDualCurvature A) x := by
    simp [selfDualForm, QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr
      (h.filter_mono (nhds_le_nhdsSet (mem_union_left L hx)))]
  have h2 := enorm_toFun_sub_le (P := P) hA' hA x
  rw [hLK _ 0 (fun z hz => by simp [h.self_of_nhdsSet z (.inr hz)]) hx, P.majorant.toFun_zero,
    Pi.zero_apply, nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at h2
  exact congrArg₂ (· + ·) h1 h2

variable {K : ℝ≥0} {ι : Type*} {l : Filter ι} {A : ι → M → FormSpace}

/-- **Solutions which converge** uniformly on compact sets, modulo gauge transformations, have
transforms which converge with all derivatives. -/
theorem IsSliceBound.exists_isSmoothLimit_of_norm_sub_le (h : P.IsSliceBound B K)
    (hE : finrank ℝ E = 4) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ}
    (hτ : IsExhaustion T.frame τ) (hB : F.IsSolution P.toFun B) {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop) (hA : ∀ i, F.IsConnection (A i))
    (hA0 : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, P.equation (A i) x = 0)
    (hAB : ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup, ∀ x ∈ K,
      ‖F.gaugeTransform g (A i) x - B x‖ ≤ δ) :
    ∃ g : ι → M → ℍ[ℝ], (∀ i, g i ∈ F.gaugeGroup) ∧
      F.forms.IsSmoothLimit l (fun i => F.gaugeTransform (g i) (A i)) B := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let S := CompactExhaustion.choice M
  let p (m : ℕ) (i : ι) (g : M → ℍ[ℝ]) (A' : M → FormSpace) : Prop :=
    (∀ᶠ x in 𝓝ˢ (S m), A' x = F.gaugeTransform g (A i) x) ∧
      (∀ q ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (A' - B) q T.volume ≤ ENNReal.ofReal (1 / (m + 1))) ∧
        eLpNorm (P.equation A') 2 T.volume ≤ ENNReal.ofReal (1 / (m + 1))
  have hgA {g : M → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup) {i : ι} {x : M} (h : P.equation (A i) x = 0) :
      P.equation (F.gaugeTransform g (A i)) x = 0 := by
    rw [← norm_eq_zero, P.norm_equation_gaugeTransform (hA i) hg, h, norm_zero]
  have key (m : ℕ) : ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup, ∃ A', F.IsConnection A' ∧ p m i g A' := by
    obtain ⟨L, hL, δ, hδ, h1⟩ := exists_isConnection_of_norm_sub_le hB (S.isCompact m)
      (ε := ENNReal.ofReal (1 / (m + 1))) (ENNReal.ofReal_pos.2 (by positivity))
    filter_upwards [hAB L hL δ hδ, hA0 L hL] with i ⟨g, hg, hi⟩ h0
    exact ⟨g, hg, h1 _ ((hA i).gaugeTransform hg) fun x hx => ⟨hgA hg (h0 x hx), hi x hx⟩⟩
  obtain ⟨m, hm, hmP⟩ := exists_tendsto_forall hρ key
  have hmP' (i : ι) : ∃ g ∈ F.gaugeGroup, ∃ A', F.IsConnection A' ∧
      ((∃ g ∈ F.gaugeGroup, ∃ A', F.IsConnection A' ∧ p (m i) i g A') → p (m i) i g A') := by
    by_cases h : ∃ g ∈ F.gaugeGroup, ∃ A', F.IsConnection A' ∧ p (m i) i g A'
    · obtain ⟨g, hg, A', hA', hp⟩ := h
      exact ⟨g, hg, A', hA', fun _ => hp⟩
    · exact ⟨1, one_mem _, A i, hA i, fun h' => (h h').elim⟩
  choose g hg A' hA' hp using hmP'
  replace hp : ∀ᶠ i in l, p (m i) i (g i) (A' i) := hmP.mono fun i hi => hp i hi.2
  have h0 : Tendsto (fun i => ENNReal.ofReal (1 / ((m i : ℝ) + 1))) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
  have hS {K : Set M} (hK : IsCompact K) : ∀ᶠ i in l, ∀ᶠ x in 𝓝ˢ K,
      A' i x = F.gaugeTransform (g i) (A i) x := by
    obtain ⟨n, hn⟩ := S.exists_superset_of_isCompact hK
    filter_upwards [hp, hm.eventually_ge_atTop n] with i h1 h2
    exact h1.1.filter_mono (nhdsSet_mono (hn.trans (S.subset h2)))
  have heq (K : Set M) (hK : IsCompact K) : ∀ᶠ i in l, ∀ x ∈ K, P.equation (A' i) x = 0 := by
    obtain ⟨L, hL, h1⟩ := P.exists_equation_congr hK
    filter_upwards [hS hL, hA0 K hK] with i hi h0 x hx
    rw [h1 _ _ ((hA i).gaugeTransform (hg i)) (hA' i) hi x hx, hgA (hg i) (h0 x hx)]
  obtain ⟨u, hu, hlim⟩ := h.exists_isSmoothLimit hE hχ hτ hB hρ hA'
    (fun q hq => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun _ => zero_le) (hp.mono fun i hi => hi.2.1 q hq))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun _ => zero_le) (hp.mono fun i hi => hi.2.2)) heq
  refine ⟨fun i => g i * u i, fun i => mul_mem (hg i) (hu i), fun K hK n ε hε => ?_⟩
  filter_upwards [hlim K hK n ε hε, hS hK] with i h1 h2 x hx
  refine le_of_eq_of_le (MetricBundle.orderSize_congr_of_eventuallyEq n ?_) (h1 x hx)
  filter_upwards [h2.filter_mono (nhds_le_nhdsSet hx)] with y hy
  rw [Pi.sub_apply, Pi.sub_apply, QuaternionBundle.gaugeTransform_mul (hg i) (hu i),
    QuaternionBundle.gaugeTransform_apply_congr _ hy]

end FurtherProofs.InstantonKnot.Perturbation
