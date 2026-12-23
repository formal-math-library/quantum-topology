/-
Solutions of the perturbed Seiberg-Witten equations converge with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.StripSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Quadratic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Smallness
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.Equation

/-!
# Convergence with all derivatives

Solutions of the Seiberg-Witten equations with gauge fixing and with tame perturbations on necks
which are a Cauchy sequence in `L²_1` on compact sets are so with all derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.tendsto_eLpNorm_orderSize_iff`: convergence in gauges.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_eventually_orderSize_le`: bounds.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.tendsto_eLpNorm_orderSize`: quadratic equations of
  Dirac type.
* `FurtherProofs.MonopoleKnot.SpincBundle.tendsto_eLpNorm_orderSize`: the perturbed equations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs

open MonopoleKnot (sobolevSize supSize)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace InstantonKnot.MetricBundle

/-- The norm over a union is at most the sum of the norms. -/
private theorem eLpNorm_restrict_union_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ≥0∞) (s t : Set X) : eLpNorm f 2 (μ.restrict (s ∪ t)) ≤
      eLpNorm f 2 (μ.restrict s) + eLpNorm f 2 (μ.restrict t) := by
  refine (eLpNorm_mono_measure f (Measure.restrict_union_le s t)).trans ?_
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

/-- **Convergence on compact sets is convergence in the gauges**, for the covariant derivatives up
to the order `m` in square mean. -/
theorem tendsto_eLpNorm_orderSize_iff {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {α : Type*} {l : Filter α} {u : α → M → V} (hu : ∀ a, F.IsSmooth (u a)) (m : ℕ) :
    (∀ K, IsCompact K →
      Tendsto (fun a => eLpNorm (F.orderSize m (u a)) 2 (T.volume.restrict K)) l (𝓝 0)) ↔
    ∀ k, ∀ L : Set (T.piece k), IsCompact L →
      Tendsto (fun a => sobolevSize (T.gaugeFrame k) L m fun x => F.read k (u a) x) l (𝓝 0) := by
  have hr (k : T.Index) (a : α) : ContMDiff I 𝓘(ℝ, V) ∞ fun x : T.piece k => F.read k (u a) x :=
    fun x => contMDiffAt_subtype_iff.2 ((hu a).contMDiffAt x.2)
  have hL {k : T.Index} {L : Set (T.piece k)} (hL : IsCompact L) (f : M → ℝ≥0∞) :
      eLpNorm (fun x : T.piece k => f x) 2 ((frameVolume (T.gaugeFrame k)).restrict L) =
        eLpNorm f 2 (T.volume.restrict (Subtype.val '' L)) := by
    have h1 := (T.measurableEmbedding_val k).restrict_map (frameVolume (T.gaugeFrame k))
      (Subtype.val '' L)
    rw [T.map_frameVolume_gaugeFrame, Measure.restrict_restrict
      (hL.image continuous_subtype_val).measurableSet, inter_eq_left.2
        (by rintro _ ⟨x, -, rfl⟩; exact x.2), preimage_image_eq _ Subtype.val_injective] at h1
    rw [h1]
    exact (T.measurableEmbedding_val k).eLpNorm_map_measure.symm
  refine ⟨fun h k L hLc => ?_, fun h K hK => ?_⟩
  · obtain ⟨C, hC⟩ := F.exists_enorm_foldr_read_le hLc m
    refine MonopoleKnot.tendsto_zero_of_le_mul (C := ((n + 1) ^ m * ((1 + n) ^ m * C) : ℝ≥0))
      ENNReal.coe_ne_top (h _ (hLc.image continuous_subtype_val)) (.of_forall fun a => ?_)
    refine (MonopoleKnot.sobolevSize_le_eLpNorm L m _).trans ?_
    rw [← hL hLc, ENNReal.coe_mul, mul_assoc, Fintype.card_fin]
    refine mul_le_mul' (by push_cast; rfl) (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (ae_restrict_of_forall_mem hLc.measurableSet fun x hx => ?_) 2)
    refine (MonopoleKnot.supSize_singleton_le (hC _ (hu a) x hx)).trans_eq ?_
    push_cast
    rw [Fintype.card_fin, mul_assoc]
    rfl
  · refine hK.induction_on (p := fun K =>
      Tendsto (fun a => eLpNorm (F.orderSize m (u a)) 2 (T.volume.restrict K)) l (𝓝 0))
      (by simpa using tendsto_const_nhds) (fun s t hst ht => ?_) (fun s t hs ht => ?_) fun x _ => ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
        fun a => eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using Tendsto.add hs ht) (fun _ => zero_le) fun a =>
          eLpNorm_restrict_union_le _ _ _
    · have : LocallyCompactSpace (T.piece (T.index x)) :=
        Manifold.locallyCompact_of_finiteDimensional I
      obtain ⟨L, hLc, hx⟩ := exists_compact_mem_nhds (⟨x, T.mem_source_index x⟩ :
        T.piece (T.index x))
      obtain ⟨C, hC⟩ := F.exists_orderSize_le_of_read hLc m
      refine ⟨Subtype.val '' L, mem_nhdsWithin_of_mem_nhds
        ((T.isOpen_source _).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx), ?_⟩
      refine MonopoleKnot.tendsto_zero_of_le_mul (C := (C : ℝ≥0)) ENNReal.coe_ne_top (h _ L hLc)
        (.of_forall fun a => ?_)
      rw [← hL hLc]
      refine le_trans (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
        (ae_restrict_of_forall_mem hLc.measurableSet fun x hx => hC _ (hu a) x hx _ fun l hl =>
          MonopoleKnot.enorm_foldr_le_supSize x hl) 2) (mul_le_mul' le_rfl
            (MonopoleKnot.eLpNorm_supSize_le (T.isLocalFrameOn_gaugeFrame _) L m (hr _ a)))

variable {α : Type*} {l : Filter α} {m n : ℕ} {T : MetricFrame I M n} {K : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {f g : α → M → V}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Sums of sections which tend to zero. -/
private theorem tendsto_add (hf : ∀ a, F.IsSmooth (f a)) (hg : ∀ a, F.IsSmooth (g a))
    (h : Tendsto (fun a => eLpNorm (F.orderSize m (f a)) 2 (T.volume.restrict K)) l (𝓝 0))
    (h' : Tendsto (fun a => eLpNorm (F.orderSize m (g a)) 2 (T.volume.restrict K)) l (𝓝 0)) :
    Tendsto (fun a => eLpNorm (F.orderSize m fun x => f a x + g a x) 2 (T.volume.restrict K)) l
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add h h') (fun _ => zero_le) fun a => ?_
  exact (eLpNorm_mono_enorm fun x => orderSize_add_le m (hf a) (hg a) x).trans
    (eLpNorm_add_le (measurable_orderSize m (hf a)).aestronglyMeasurable
      (measurable_orderSize m (hg a)).aestronglyMeasurable one_le_two)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Finite sums of sections which tend to zero. -/
private theorem tendsto_sum {ι : Type*} (s : Finset ι) {f : ι → α → M → V}
    (hf : ∀ i a, F.IsSmooth (f i a)) (h : ∀ i, Tendsto (fun a =>
      eLpNorm (F.orderSize m (f i a)) 2 (T.volume.restrict K)) l (𝓝 0)) :
    Tendsto (fun a => eLpNorm (F.orderSize m fun x => ∑ i ∈ s, f i a x) 2 (T.volume.restrict K)) l
      (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine tendsto_const_nhds.congr fun a => ((eLpNorm_congr_ae (ae_of_all _ fun x =>
      orderSize_eq_zero_of_notMem_tsupport m (by simp))).trans eLpNorm_zero').symm
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact tendsto_add (hf i) (fun a => isSmooth_sum s fun i => hf i a) (h i) ih

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Images of sections which tend to zero. -/
private theorem tendsto_field {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) (hK : IsCompact K)
    (hf : ∀ a, F.IsSmooth (f a))
    (h : Tendsto (fun a => eLpNorm (F.orderSize m (f a)) 2 (T.volume.restrict K)) l (𝓝 0)) :
    Tendsto (fun a => eLpNorm (F'.orderSize m fun x => Y x (f a x)) 2 (T.volume.restrict K)) l
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_orderSize_field_le hY hK m
  exact MonopoleKnot.tendsto_zero_of_le_mul (C := (C : ℝ≥0∞)) ENNReal.coe_ne_top h <|
    .of_forall fun a => eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (ae_restrict_of_forall_mem hK.measurableSet (hC _ (hf a))) 2

/-- **Cauchy sequences are bounded**, with their derivatives and uniformly on compact sets. -/
theorem exists_eventually_orderSize_le {K' : Set M} (hK : IsCompact K) (hKK : K ⊆ interior K')
    {w : ℕ → M → V} (hw : ∀ a, F.IsSmooth (w a)) (h : Tendsto (fun p : ℕ × ℕ => eLpNorm
      (F.orderSize (m + finrank ℝ E) fun x => w p.1 x - w p.2 x) 2 (T.volume.restrict K')) atTop
        (𝓝 0)) : ∃ A : ℝ≥0, ∀ᶠ a in atTop, ∀ x ∈ K, F.orderSize m (w a) x ≤ A := by
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_eLpNorm hK hKK m
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (h.eventually_le_const one_pos)
  obtain ⟨A, hA⟩ := (hw N).exists_orderSize_le_of_isCompact hK m
  refine ⟨C + A, eventually_atTop.2 ⟨N, fun a ha x hx => ?_⟩⟩
  have h1 := orderSize_add_le m ((hw a).sub (hw N)) (hw N) x
  simp only [sub_add_cancel] at h1
  refine h1.trans ((add_le_add ((hC _ ((hw a).sub (hw N)) x hx).trans
    (mul_le_of_le_one_right' (hN a N ha le_rfl))) (hA x hx)).trans_eq (ENNReal.coe_add C A).symm)

end InstantonKnot.MetricBundle

open InstantonKnot
open PropertyP (IsDiracSymbol)

/-- **Solutions of a quadratic equation of Dirac type** which are a Cauchy sequence in `L²_1` on
compact sets are so with all derivatives, if this holds for the right sides in each order in which
it holds for the solutions. -/
theorem InstantonKnot.IsParallelSymbol.tendsto_eLpNorm_orderSize {T : MetricFrame I M 4}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin 4 → V →L[ℝ] W}
    (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) {β : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hβ : IsParallelPairing F F F' β) {v : ℕ → M → V} {r : ℕ → M → W}
    (hv : ∀ a, F.IsSmooth (v a))
    (hr : ∀ a x, r a x = ∑ i, γ i (F.deriv i (v a) x) + β (v a x) (v a x))
    (h1 : ∀ K, IsCompact K → Tendsto (fun p : ℕ × ℕ => eLpNorm
      (F.orderSize 1 fun x => v p.1 x - v p.2 x) 2 (T.volume.restrict K)) atTop (𝓝 0))
    (hr1 : ∀ m, 1 ≤ m → (∀ K, IsCompact K → Tendsto (fun p : ℕ × ℕ => eLpNorm
        (F.orderSize m fun x => v p.1 x - v p.2 x) 2 (T.volume.restrict K)) atTop (𝓝 0)) →
      ∀ K, IsCompact K → Tendsto (fun p : ℕ × ℕ => eLpNorm
        (F'.orderSize m fun x => r p.1 x - r p.2 x) 2 (T.volume.restrict K)) atTop (𝓝 0))
    (m : ℕ) {K : Set M} (hK : IsCompact K) : Tendsto (fun p : ℕ × ℕ => eLpNorm
      (F.orderSize m fun x => v p.1 x - v p.2 x) 2 (T.volume.restrict K)) atTop (𝓝 0) := by
  cases isEmpty_or_nonempty M
  · simp [eq_empty_of_isEmpty K]
  have hd (p : ℕ × ℕ) : F.IsSmooth fun x => v p.1 x - v p.2 x := (hv p.1).sub (hv p.2)
  have hr' (a : ℕ) : F'.IsSmooth (r a) := by
    refine (congrArg F'.IsSmooth (funext fun x => ?_)).mp (((isParallelSymbol_iff.1 h).isSmooth
      (MetricBundle.isSmooth_gradient (hv a))).add (hβ.isSmooth (hv a) (hv a)))
    exact (congrArg (· + _) (symbolMap_apply _ _)).trans (hr a x).symm
  obtain rfl | hm := m.eq_zero_or_pos
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 K hK) (fun _ => zero_le)
      fun p => eLpNorm_mono_enorm fun x => MetricBundle.orderSize_le_orderSize zero_le_one
  induction m, hm using Nat.le_induction generalizing K with
  | base => exact h1 K hK
  | succ m hm ih =>
    refine (MetricBundle.tendsto_eLpNorm_orderSize_iff hd (m + 1)).2 (fun k L hL => ?_) K hK
    have h2 := (MetricBundle.tendsto_eLpNorm_orderSize_iff hd 1).1 h1 k
    have h3 := (MetricBundle.tendsto_eLpNorm_orderSize_iff (F := F')
      (u := fun (p : ℕ × ℕ) x => r p.1 x - r p.2 x) (fun p => (hr' p.1).sub (hr' p.2)) m).1
        (hr1 m hm fun K hK => ih hK) k
    have := T.sigmaCompactSpace_piece k
    have : LocallyCompactSpace (T.piece k) := Manifold.locallyCompact_of_finiteDimensional I
    have he := T.isLocalFrameOn_gaugeFrame k
    have hvs (a : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ fun x : T.piece k => F.read k (v a) x :=
      fun x => contMDiffAt_subtype_iff.2 ((hv a).contMDiffAt x.2)
    have h4 (p : ℕ × ℕ) : (fun x : T.piece k => F.read k (fun y => v p.1 y - v p.2 y) x) =
        (fun x : T.piece k => F.read k (v p.1) x) - fun x : T.piece k => F.read k (v p.2) x :=
      funext fun x => map_sub (F.turn k x) _ _
    have h5 (p : ℕ × ℕ) : (fun x : T.piece k => F'.read k (fun y => r p.1 y - r p.2 y) x) =
        (fun x : T.piece k => F'.read k (r p.1) x) - fun x : T.piece k => F'.read k (r p.2) x :=
      funext fun x => map_sub (F'.turn k x) _ _
    simp only [h4, h5] at h2 h3 ⊢
    refine MonopoleKnot.tendsto_sobolevSize_succ_of_quadratic (U := univ)
      (v := fun a (x : T.piece k) => F.read k (v a) x)
      (s := fun a (x : T.piece k) => F'.read k (r a) x)
      (Z := fun x => ∑ i, γ i ∘L F.piecePotential k i x) (q := fun _ => β.toContinuousBilinearMap)
      T.finrank_eq he hγ ?_ contMDiff_const isOpen_univ hvs (fun a x => ?_) (fun K _ hK => ?_)
      (fun K _ hK => ?_) (fun K _ hK => ?_) (fun K _ hK => h3 K hK) hL (subset_univ L)
    · exact contMDiff_finsetSum fun i _ =>
        contMDiff_const.clm_comp (F.contMDiff_piecePotential k i)
    · have h6 := MetricBundle.turn_sum_deriv (fun j p => h.turn x.2 j p) ((hv a).isDiffAt (x : M))
      refine (congrArg (F'.turn k x) (hr a x)).trans ((map_add _ _ _).trans ?_)
      rw [h6, hβ.turn x.2, _root_.sum_apply]
      rfl
    · obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
      exact MonopoleKnot.isEquiSmall_of_tendsto T.finrank_eq he hK' hvs (h2 K' hK') hKK
    · exact MonopoleKnot.exists_sobolevSize_le_of_tendsto he hK hvs (h2 K hK)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 K hK)
        (fun _ => zero_le) fun p => MonopoleKnot.sobolevSize_le_succ

/-- **Solutions converge with all derivatives** on compact sets, if they do in `L²_1`. -/
theorem MonopoleKnot.SpincBundle.tendsto_eLpNorm_orderSize {T : MetricFrame I M 4}
    {S : SpincBundle T} {ι : Type*} [Fintype ι] (N : ι → S.NeckTerm) (c : ι → ℝ)
    {u η : M → PairSpace} {w : ℕ → M → PairSpace} (hu : S.pairs.IsSmooth u)
    (hw : ∀ a, S.pairs.IsSmooth (w a))
    (h0 : ∀ a x, S.equation (fun y => u y + w a y) x + (η x +
      ∑ i, c i • (N i).term (N i).weight (fun y => u y + w a y) x) + fixing T u (w a) x = 0)
    (h1 : ∀ K, IsCompact K → Tendsto (fun p : ℕ × ℕ => eLpNorm
      (S.pairs.orderSize 1 fun x => w p.1 x - w p.2 x) 2 (T.volume.restrict K)) atTop (𝓝 0))
    (m : ℕ) {K : Set M} (hK : IsCompact K) : Tendsto (fun p : ℕ × ℕ => eLpNorm
      (S.pairs.orderSize m fun x => w p.1 x - w p.2 x) 2 (T.volume.restrict K)) atTop (𝓝 0) := by
  refine S.isParallelSymbol_pairSymbol.tendsto_eLpNorm_orderSize isDiracSymbol_pairSymbol
    (S.isParallelPairing_pairProduct.const_smul (1 / 2)) hw (fun _ _ => rfl) h1
    (fun m hm h K hK => ?_) m hK
  have ht (i : ι) : Tendsto (fun p : ℕ × ℕ => eLpNorm (S.targets.orderSize m fun x =>
      (N i).term (N i).weight (fun y => u y + w p.1 y) x -
        (N i).term (N i).weight (fun y => u y + w p.2 y) x) 2 (T.volume.restrict K)) atTop
          (𝓝 0) := by
    obtain ⟨L, hL, h2⟩ := (N i).exists_tendsto_eLpNorm_sub hK
    refine h2 m hm (fun a y => u y + w a y) (fun a => hu.add (hw a)) ?_
    simpa only [add_sub_add_left_eq_sub] using h L hL
  have h2 (a : ℕ) (x : M) : ∑ i, pairSymbol i (S.pairs.deriv i (w a) x) +
      ((1 / 2 : ℝ) • pairProduct) (w a x) (w a x) =
        (-(pairProduct (u x)).toContinuousLinearMap) (w a x) + ∑ i,
          ((-c i) • ContinuousLinearMap.id ℝ PairSpace)
            ((N i).term (N i).weight (fun y => u y + w a y) x) - (S.equation u x + η x) := by
    have h3 := h0 a x
    rw [add_right_comm, S.equation_add (hu.isDiffAt x) ((hw a).isDiffAt x), linearisation] at h3
    refine eq_of_sub_eq_zero (Eq.trans ?_ h3)
    simp only [LinearMap.smul_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', neg_smul, Finset.sum_neg_distrib]
    abel
  have hY (v : M → PairSpace) (hv : S.pairs.IsSmooth v) :
      S.targets.IsSmooth fun x => (-(pairProduct (u x)).toContinuousLinearMap) (v x) :=
    (S.isParallelPairing_pairProduct.isSmooth hu hv).neg
  have hZ (i : ι) (v : M → PairSpace) (hv : S.targets.IsSmooth v) :
      S.targets.IsSmooth fun x => ((-c i) • ContinuousLinearMap.id ℝ PairSpace) (v x) :=
    hv.const_smul (-c i)
  have hts (i : ι) (p : ℕ × ℕ) := ((N i).isSmooth_term (hu.add (hw p.1))).sub
    ((N i).isSmooth_term (hu.add (hw p.2)))
  have hws (p : ℕ × ℕ) := (hw p.1).sub (hw p.2)
  refine (MetricBundle.tendsto_add (fun p => hY _ (hws p))
    (fun p => MetricBundle.isSmooth_sum Finset.univ fun i => hZ i _ (hts i p))
    (MetricBundle.tendsto_field hY hK hws (h K hK)) (MetricBundle.tendsto_sum Finset.univ
      (fun i p => hZ i _ (hts i p)) fun i => MetricBundle.tendsto_field (hZ i) hK (hts i)
        (ht i))).congr fun p => ?_
  refine congrArg (fun f => eLpNorm (S.targets.orderSize m f) 2 _) (funext fun x => ?_)
  rw [h2, h2, sub_sub_sub_cancel_right, add_sub_add_comm, ← map_sub, ← Finset.sum_sub_distrib]
  simp only [map_sub]

end FurtherProofs
