/-
Families of sections with bounded derivatives have smooth limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity

/-!
# Smooth compactness

Sections of a metric bundle whose derivatives of all orders are bounded on compact sets converge
with all derivatives along ultrafilters.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmoothLimit`: the limit.
* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.tendsto_of_isSmoothLimit`: forms are
  continuous along every filter.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {ι : Type*} {l : Ultrafilter ι} {u : ι → M → V}

/-- Sections with bounded derivatives are a Cauchy family in square mean on compact sets. -/
private theorem eventually_eLpNorm_sub_le (hu : ∀ i, F.IsSmooth (u i))
    (hb : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.orderSize 1 (u i) x ≤ C)
    {K : Set M} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ j in l, eLpNorm (fun x => u i x - u j x) 2 (T.volume.restrict K) ≤ ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  obtain ⟨K₂, hK₂, hKK₂⟩ := exists_compact_superset hK₁
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK.isClosed hKK₁
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK₁.isClosed hKK₂
  have hθc : HasCompactSupport θ := .intro hK₁ hθ0
  have hθb := isBoundedCutoff_of_hasCompactSupport T θ.contMDiff hθc
  have hχc : HasCompactSupport χ := .intro hK₂ hχ0
  obtain ⟨C, hC⟩ := hb K₂ hK₂
  obtain ⟨D, hD⟩ := F.exists_orderSize_field_le (F' := F)
    (Y := fun x => χ x • ContinuousLinearMap.id ℝ V) (fun u hu => hu.smul χ.contMDiff) hK₂ 1
  have hs (i : ι) : F.IsSmooth fun x => χ x • u i x := (hu i).smul χ.contMDiff
  have hs0 (i : ι) (x : M) (hx : x ∉ K₂) : χ x • u i x = 0 := by rw [hχ0 x hx, zero_smul]
  choose J hJ using fun i => (hs i).exists_isJet (hχc.smul_right (f' := u i))
  -- the cut sections are bounded in `L²_1`
  set c : ℝ≥0 := D * C
  set R : ℝ≥0∞ := eLpNorm (K₂.indicator fun _ => (c : ℝ)) 2 T.volume
  have hR : R ≠ ⊤ := (memLp_indicator_const 2 hK₂.measurableSet _ (.inr hK₂.measure_ne_top)).2.ne
  have h1 {W : Type _} [NormedAddCommGroup W] {f : M → W} (h : ∀ x ∈ K₂, ‖f x‖ₑ ≤ c)
      (h' : ∀ x ∉ K₂, f x = 0) : eLpNorm f 2 T.volume ≤ R := by
    refine eLpNorm_mono_enorm fun x => ?_
    by_cases hx : x ∈ K₂
    · rw [indicator_of_mem hx]
      exact (h x hx).trans_eq (by simp)
    · simp [h' x hx]
  have h2 : ∀ᶠ i in l, ‖J i‖ ≤ (R + R).toReal := by
    filter_upwards [hC] with i hi
    have h3 (x : M) (hx : x ∈ K₂) : F.orderSize 1 (fun x => χ x • u i x) x ≤ c := by
      refine (hD _ (hu i) x hx).trans ((mul_le_mul_right (hi x hx) _).trans_eq ?_)
      rw [← ENNReal.coe_mul]
    refine (norm_le_norm_fst_add_norm_snd (J i).1).trans ?_
    rw [ENNReal.toReal_add hR hR]
    refine add_le_add ?_ ?_
    · rw [Lp.norm_def, eLpNorm_congr_ae (hJ i).fst_ae_eq]
      exact ENNReal.toReal_mono hR (h1 (fun x hx => (F.enorm_le_orderSize 1 _ x).trans (h3 x hx))
        (hs0 i))
    · rw [Lp.norm_def, eLpNorm_congr_ae (hJ i).snd_ae_eq]
      refine ENNReal.toReal_mono hR (h1 (fun x hx => ?_) fun x hx => ?_)
      · exact le_add_self.trans (h3 x hx)
      · have h4 : tsupport (fun x => χ x • u i x) ⊆ K₂ := closure_minimal
          (fun y hy => by_contra fun hyK => hy (hs0 i y hyK)) hK₂.isClosed
        exact gradient_eq_zero_of_notMem_tsupport fun h => hx (h4 h)
  obtain ⟨G, -, hG⟩ := ((F.isCompactOperator_jetValue_jetSmul hθb
    hθc).isCompact_closure_image_closedBall (R + R).toReal).ultrafilter_le_nhds
      (l.map fun i => (F.jetValue ∘L F.jetSmul hθb) (J i)) (le_principal_iff.2 (h2.mono fun i hi =>
        subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hi))))
  have h3 : ∀ᶠ i in l, edist ((F.jetValue ∘L F.jetSmul hθb) (J i)) G ≤ ε / 2 :=
    (show Tendsto (fun i => (F.jetValue ∘L F.jetSmul hθb) (J i)) l (𝓝 G) from hG).eventually
      (Metric.closedEBall_mem_nhds G (ENNReal.half_pos hε.ne'))
  filter_upwards [h3] with i hi
  filter_upwards [h3] with j hj
  have h4 (i : ι) : (F.jetValue ∘L F.jetSmul hθb) (J i) =ᵐ[T.volume] fun x => θ x • u i x := by
    filter_upwards [coeFn_jetValue_jetSmul hθb (J i), (hJ i).fst_ae_eq] with x h1 h2
    refine h1.trans ((congrArg (θ x • ·) h2).trans ?_)
    by_cases hx : x ∈ K₁
    · show θ x • χ x • u i x = _
      rw [(hχ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul]
    · simp [hθ0 x hx]
  calc eLpNorm (fun x => u i x - u j x) 2 (T.volume.restrict K)
      ≤ eLpNorm ((F.jetValue ∘L F.jetSmul hθb) (J i) - (F.jetValue ∘L F.jetSmul hθb) (J j) :
          M → V) 2 T.volume := by
        refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
        filter_upwards [ae_restrict_of_ae (h4 i), ae_restrict_of_ae (h4 j),
          ae_restrict_mem hK.measurableSet] with x h5 h6 hx
        rw [Pi.sub_apply, h5, h6, (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul,
          one_smul]
    _ = edist ((F.jetValue ∘L F.jetSmul hθb) (J i)) ((F.jetValue ∘L F.jetSmul hθb) (J j)) :=
        (Lp.edist_def _ _).symm
    _ ≤ ε := (edist_triangle_right _ _ G).trans ((add_le_add hi hj).trans_eq (ENNReal.add_halves ε))

/-- The same for the derivatives. -/
private theorem eventually_eLpNorm_orderSize_sub_le (hu : ∀ i, F.IsSmooth (u i))
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.orderSize m (u i) x ≤ C) (m : ℕ)
    {K : Set M} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ i in l, ∀ᶠ j in l,
      eLpNorm (F.orderSize m fun x => u i x - u j x) 2 (T.volume.restrict K) ≤ ε := by
  induction m generalizing V ε with
  | zero =>
    refine (eventually_eLpNorm_sub_le hu (hb 1) hK hε).mono fun i hi => hi.mono fun j hj => ?_
    exact (eLpNorm_enorm _).trans_le hj
  | succ m ih =>
    have h0 := ENNReal.half_pos hε.ne'
    filter_upwards [eventually_eLpNorm_sub_le hu (hb 1) hK h0,
      ih (F := F.forms) (u := fun i => F.gradient (u i)) (fun i => isSmooth_gradient (hu i))
        (fun m K hK => (hb (m + 1) K hK).imp fun C hC => hC.mono fun i hi x hx =>
          le_add_self.trans (hi x hx)) h0] with i h1 h2
    filter_upwards [h1, h2] with j h1 h2
    have hs := (hu i).sub (hu j)
    have h3 : F.gradient (fun x => u i x - u j x) =
        fun x => F.gradient (u i) x - F.gradient (u j) x :=
      funext fun x => PiLp.ext fun k => F.deriv_sub ((hu i).isDiffAt x) ((hu j).isDiffAt x)
    refine (eLpNorm_add_le hs.stronglyMeasurable.enorm.aestronglyMeasurable
      (measurable_orderSize m (isSmooth_gradient hs)).aestronglyMeasurable one_le_two).trans
        ((add_le_add ((eLpNorm_enorm _).trans_le h1) ?_).trans_eq (ENNReal.add_halves ε))
    rw [h3]
    exact h2

/-- Sections with bounded derivatives are a Cauchy family with all derivatives on compact sets. -/
private theorem eventually_orderSize_sub_le (hu : ∀ i, F.IsSmooth (u i))
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.orderSize m (u i) x ≤ C) (m : ℕ)
    {K : Set M} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ i in l, ∀ᶠ j in l,
      ∀ x ∈ K, F.orderSize m (fun x => u i x - u j x) x ≤ ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_eLpNorm hK hKK m
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt (ENNReal.coe_ne_top (r := C)) hε.ne'
  filter_upwards [eventually_eLpNorm_orderSize_sub_le hu hb (m + finrank ℝ E) hK' hδ] with i hi
  filter_upwards [hi] with j hj x hx
  exact (hC _ ((hu i).sub (hu j)) x hx).trans ((mul_le_mul' le_rfl hj).trans
    (mul_comm δ _ ▸ hδε).le)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The sizes of the derivatives of a difference. -/
theorem orderSize_sub_comm {f g : M → V} (hf : F.IsSmooth f) (hg : F.IsSmooth g) (m : ℕ) (x : M) :
    F.orderSize m (fun y => f y - g y) x = F.orderSize m (fun y => g y - f y) x := by
  have h : IsParallel F F (-LinearMap.id) :=
    ⟨fun _ v => map_neg (F.turn _ _) v, fun _ i v => map_neg (F.form _ i _) v⟩
  have h1 {f g : M → V} (hf : F.IsSmooth f) (hg : F.IsSmooth g) :
      F.orderSize m (fun y => f y - g y) x ≤ F.orderSize m (fun y => g y - f y) x := by
    simpa using h.orderSize_le (fun v => (norm_neg v).le) m (hg.sub hf) x
  exact (h1 hf hg).antisymm (h1 hg hf)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The triangle inequality for the sizes of the derivatives. -/
theorem orderSize_sub_le {f g h : M → V} (hf : F.IsSmooth f) (hg : F.IsSmooth g) (hh : F.IsSmooth h)
    (m : ℕ) (x : M) : F.orderSize m (fun y => f y - h y) x ≤
      F.orderSize m (fun y => f y - g y) x + F.orderSize m (fun y => g y - h y) x := by
  simpa only [sub_add_sub_cancel] using orderSize_add_le m (hf.sub hg) (hg.sub hh) x

/-- **Smooth limits** of sections with bounded derivatives. -/
theorem exists_isSmoothLimit (hu : ∀ i, F.IsSmooth (u i))
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.orderSize m (u i) x ≤ C) :
    ∃ v, F.IsSmooth v ∧ F.IsSmoothLimit l u v := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let K : CompactExhaustion M := default
  let δ (k : ℕ) : ℝ≥0∞ := 2⁻¹ ^ k
  have hδ : Tendsto δ atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hδ' {i j : ℕ} (h : i ≤ j) : δ j ≤ δ i := pow_le_pow_right_of_le_one' (by norm_num) h
  choose φ hφ using fun k => (eventually_orderSize_sub_le hu hb k (K.isCompact k)
    (ε := δ k) (ENNReal.pow_pos (by norm_num) k)).exists
  -- the chosen members are a Cauchy sequence
  have h1 {i j : ℕ} (h : i ≤ j) (x : M) (hx : x ∈ K i) :
      F.orderSize i (fun y => u (φ j) y - u (φ i) y) x ≤ 2 * δ i := by
    obtain ⟨k, hi, hj⟩ := ((hφ i).and (hφ j)).exists
    refine (orderSize_sub_le (hu _) (hu k) (hu _) i x).trans ((add_le_add ?_
      ((orderSize_sub_comm (hu _) (hu _) i x).trans_le (hi x hx))).trans_eq (two_mul _).symm)
    exact (F.orderSize_le_orderSize h).trans ((hj x (K.subset h hx)).trans (hδ' h))
  have h2 (m : ℕ) {L : Set M} (hL : IsCompact L) {ε : ℝ≥0∞} (hε : 0 < ε) :
      ∃ N, m ≤ N ∧ L ⊆ K N ∧ 3 * δ N ≤ ε := by
    obtain ⟨J, hJ⟩ := K.exists_superset_of_isCompact hL
    have h3 := ENNReal.Tendsto.const_mul (a := 3) hδ (.inr (by simp))
    rw [mul_zero] at h3
    obtain ⟨N, hN, hmN, hJN⟩ := ((h3.eventually_le_const hε).and
      ((eventually_ge_atTop m).and (eventually_ge_atTop J))).exists
    exact ⟨N, hmN, hJ.trans (K.subset hJN), hN⟩
  obtain ⟨v, hv, hvu⟩ := exists_tendsto_orderSize (fun k => hu (φ k)) fun m L hL ε hε => by
    obtain ⟨N, hmN, hLN, hN⟩ := h2 m hL hε
    refine ⟨N, fun i hi j hj x hx => (F.orderSize_le_orderSize (hmN.trans hi)).trans
      ((h1 hj x (K.subset hi (hLN hx))).trans ((mul_le_mul' ?_ (hδ' hi)).trans hN))⟩
    norm_num
  refine ⟨v, hv, fun L hL m ε hε => ?_⟩
  obtain ⟨N, hmN, hLN, hN⟩ := h2 m hL hε
  filter_upwards [hφ N] with j hj x hx
  have h3 := (hvu m x).const_add (3 * δ N)
  rw [add_zero] at h3
  refine (ge_of_tendsto h3 (eventually_ge_atTop N |>.mono fun i hi => ?_)).trans hN
  have h4 := F.orderSize_le_orderSize (f := fun y => u j y - u (φ i) y) (x := x) hmN
  refine (orderSize_sub_le (hu j) (hu (φ i)) hv m x).trans (add_le_add (h4.trans ?_)
    (orderSize_sub_comm (hu _) hv m x).le)
  refine (orderSize_sub_le (hu j) (hu (φ N)) (hu _) N x).trans ((add_le_add
    ((orderSize_sub_comm (hu _) (hu _) N x).trans_le (hj x (hLN hx)))
      ((orderSize_sub_comm (hu _) (hu _) N x).trans_le (h1 hi x (hLN hx)))).trans_eq ?_)
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- **Forms which are smooth along smooth families are continuous** along every filter. -/
theorem IsExtDeriv.tendsto_of_isSmoothLimit {𝒟 : Set (M → V)} {k : ℕ} {Ω : SectionForm M V k}
    {Ω' : SectionForm M V (k + 1)} (h : F.IsExtDeriv 𝒟 Ω Ω') {l : Filter ι} {A : ι → M → V}
    {B : M → V} {a : ι → Fin k → M → V} {b : Fin k → M → V} (hA : ∀ n, F.IsSmooth (A n))
    (hB : F.IsSmooth B) (ha : ∀ n i, F.IsSmooth (a n i)) (hb : ∀ i, F.IsSmooth (b i))
    (hAB : F.IsSmoothLimit l A B) (hab : ∀ i, F.IsSmoothLimit l (fun n => a n i) (b i))
    (h𝒟 : ∃ K, IsCompact K ∧ ∃ (m : ℕ) (ε : ℝ≥0∞), 0 < ε ∧ ∀ C, F.IsSmooth C →
      (∀ x ∈ K, F.orderSize m (C - B) x ≤ ε) → C ∈ 𝒟) :
    Tendsto (fun n => Ω (A n) (a n)) l (𝓝 (Ω B b)) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let K : CompactExhaustion M := default
  let δ (k : ℕ) : ℝ≥0∞ := 2⁻¹ ^ k
  have hδ : Tendsto δ atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  by_contra hcon
  obtain ⟨N, hN, hcon⟩ := not_tendsto_iff_exists_frequently_notMem.1 hcon
  have h1 (m : ℕ) : ∃ n, Ω (A n) (a n) ∉ N ∧ (∀ x ∈ K m, F.orderSize m (A n - B) x ≤ δ m) ∧
      ∀ i, ∀ x ∈ K m, F.orderSize m (a n i - b i) x ≤ δ m := by
    have h0 : 0 < δ m := ENNReal.pow_pos (by norm_num) m
    exact (hcon.and_eventually ((hAB _ (K.isCompact m) m _ h0).and
      (eventually_all.2 fun i => hab i _ (K.isCompact m) m _ h0))).exists
  choose φ hφN hφA hφa using h1
  have h2 {C : ι → M → V} {D : M → V} (h : ∀ m, ∀ x ∈ K m, F.orderSize m (C (φ m) - D) x ≤ δ m) :
      F.IsSmoothLimit atTop (fun m => C (φ m)) D := fun L hL m ε hε => by
    obtain ⟨J, hJ⟩ := K.exists_superset_of_isCompact hL
    filter_upwards [hδ.eventually_le_const hε, eventually_ge_atTop m, eventually_ge_atTop J]
      with i hi hmi hJi x hx
    exact (F.orderSize_le_orderSize hmi).trans ((h i x (K.subset hJi (hJ hx))).trans hi)
  obtain ⟨i, hi⟩ := (h.tendsto (fun n => hA (φ n)) hB (fun n i => ha (φ n) i) hb (h2 hφA)
    (fun i => h2 (C := fun n => a n i) fun m => hφa m i) h𝒟 |>.eventually hN).exists
  exact hφN i hi

end FurtherProofs.InstantonKnot.MetricBundle
