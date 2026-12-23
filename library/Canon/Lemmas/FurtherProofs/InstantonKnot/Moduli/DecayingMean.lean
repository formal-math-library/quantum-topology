/-
Families of sections over a cylinder which are smooth in the mean and decay exponentially.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ChartMean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.ChartFrame

/-!
# Families which are smooth in the mean

Consider sections over the cylinder of a closed manifold which depend on a parameter, decay
exponentially and have bounded derivatives of all orders.  If they depend smoothly on the parameter
as square-integrable sections, then they do so with all their derivatives, which decay exponentially
too.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isDecayingFamily_of_contDiffOn_Lp`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

namespace MetricBundle

/-- A section over the cylinder, in a gauge and a chart near the point `x` of the slice. -/
private def chartRead (F : MetricBundle T V) (x : N) (f : ℝ × N → V) (p : ℝ × E) : V :=
  F.turn (T.index x) ((extChartAt I x).symm p.2) (f (p.1, (extChartAt I x).symm p.2))

variable {F : MetricBundle T V} {x : N}

private theorem read_comp_symm (f : ℝ × N → V) :
    F.cylinder.read (T.index x) f ∘ (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).symm =
      F.chartRead x f := by
  rw [extChartAt_prod]
  rfl

private theorem mem_chartDomain_cylinder {p : ℝ × E} (hp : p.2 ∈ T.chartDomain (T.index x) x) :
    p ∈ T.cylinder.chartDomain (T.index x) ((0 : ℝ), x) := by
  show p ∈ (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).target ∩
    (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).symm ⁻¹' (Prod.snd ⁻¹' T.source (T.index x))
  rw [extChartAt_prod, extChartAt_model_space_eq_id]
  exact ⟨⟨mem_univ _, hp.1⟩, hp.2⟩

variable [I.Boundaryless]

private theorem contDiffOn_chartRead {f : ℝ × N → V} (hf : F.cylinder.IsSmooth f) :
    ContDiffOn ℝ ∞ (F.chartRead x f) (univ ×ˢ T.chartDomain (T.index x) x) := fun p hp => by
  have h := mem_chartDomain_cylinder hp.2
  rw [← read_comp_symm]
  exact (contDiffAt_comp_chart h.1 (hf.contMDiffAt h.2)).contDiffWithinAt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The derivatives of a section in a gauge and a chart of the slice are bounded by the covariant
derivatives, uniformly in the time. -/
private theorem exists_enorm_iteratedFDeriv_chartRead_le (F : MetricBundle T V) {K : Set E}
    (hKd : K ⊆ T.chartDomain (T.index x) x) (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ f,
      F.cylinder.IsSmooth f → ∀ t, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (F.chartRead x f) (t, y)‖ₑ ≤
        C * F.cylinder.orderSize m f (t, (extChartAt I x).symm y) := by
  obtain ⟨C, hC⟩ := exists_enorm_iteratedFDeriv_read_le (T := T.cylinder) (k := T.index x)
    (c := ((0 : ℝ), x)) F.cylinder (K := {0} ×ˢ K) (fun p hp => mem_chartDomain_cylinder (hKd hp.2))
    (isCompact_singleton.prod hK) m
  refine ⟨C, fun f hf t y hy => ?_⟩
  have h := F.isIdentification_translate t
  have h1 := hC (f ∘ translate N t) (isSmooth_iff.2 fun q =>
    (h.isSmoothAt_comp_iff (mem_univ q)).2 (hf.isSmoothAt _)) (0, y) ⟨rfl, hy⟩ m le_rfl
  have h2 : F.chartRead x (f ∘ translate N t) = fun p => F.chartRead x f (p + (t, 0)) :=
    funext fun p => by
      rw [chartRead, chartRead, Prod.snd_add, add_zero]
      rfl
  have h3 : translate N t ((extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x)).symm (0, y)) =
      (t, (extChartAt I x).symm y) := by
    rw [extChartAt_prod]
    exact Prod.ext (zero_add t) rfl
  rwa [read_comp_symm, h2, iteratedFDeriv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero,
    h.orderSize_comp m (mem_univ _) (hf.isSmoothAt _), h3] at h1

/-- The derivatives of sections in a gauge and a chart of the slice decay exponentially if the
sections do and have bounded covariant derivatives. -/
private theorem exists_norm_iteratedFDeriv_chartRead_le_exp {P : Type*} [TopologicalSpace P]
    {U : Set P} (hU : IsOpen U) {f : P → ℝ × N → V} (hf : ∀ s ∈ U, F.cylinder.IsSmooth (f s))
    {s : P} (hs : s ∈ U)
    (hd : ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ p, ‖f s' p‖ ≤ C * Real.exp (-δ * |p.1|))
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ᶠ s' in 𝓝 s, ∀ p, F.cylinder.orderSize m (f s') p ≤ C) {K : Set E}
    (hKd : K ⊆ T.chartDomain (T.index x) x) (hK : IsCompact K) (m : ℕ) :
    ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ t, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (F.chartRead x (f s')) (t, y)‖ ≤ C * Real.exp (-δ * |t|) := by
  have hV : IsOpen (Ioo (-1) 1 ×ˢ T.chartDomain (T.index x) x : Set (ℝ × E)) :=
    isOpen_Ioo.prod (T.isOpen_chartDomain _ x)
  have hadd (t : ℝ) (g : ℝ × E → V) : (fun q : ℝ × E => g (q.1 + t, q.2)) =
      fun q => g (q + (t, 0)) := funext fun q => by rw [Prod.add_def, add_zero]
  have h1 : ∀ᶠ i : P × ℝ in 𝓝 s ×ˢ 𝓟 univ, ContDiffOn ℝ ∞
      (fun q => F.chartRead x (f i.1) (q.1 + i.2, q.2)) (Ioo (-1) 1 ×ˢ T.chartDomain _ x) :=
    eventually_prod_principal_iff.2 <| (hU.eventually_mem hs).mono fun s' hs' t _ =>
      (contDiffOn_chartRead (hf s' hs')).comp (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩
  obtain ⟨C, δ, hδ, hC⟩ := exists_norm_iteratedFDeriv_le_exp hV (τ := fun i => |i.2|)
    (.of_forall fun _ => abs_nonneg _) h1 (fun K' hK' hKc m => by
      obtain ⟨A, hA⟩ := F.exists_enorm_iteratedFDeriv_chartRead_le (x := x) (K := Prod.snd '' K')
        (image_subset_iff.2 fun q hq => (hK' hq).2) (hKc.image continuous_snd) m
      obtain ⟨B, hB⟩ := hb m
      refine ⟨A * B, eventually_prod_principal_iff.2 <| ((hU.eventually_mem hs).and hB).mono
        fun s' ⟨hs', h⟩ t _ q hq => ?_⟩
      have h2 := (hA _ (hf s' hs') (q.1 + t) q.2 (mem_image_of_mem _ hq)).trans
        (mul_le_mul_right (h _) _)
      rw [hadd, iteratedFDeriv_comp_add_right, Prod.add_def, add_zero]
      exact enorm_le_coe.1 (h2.trans_eq (ENNReal.coe_mul A B).symm)) (fun K' hK' _ => by
      obtain ⟨C, δ, hδ, hC⟩ := hd
      refine ⟨|C| * Real.exp δ, δ, hδ, eventually_prod_principal_iff.2 <| hC.mono
        fun s' h t _ q hq => ?_⟩
      have h2 : |t| - 1 ≤ |q.1 + t| := by
        have h3 := abs_sub_abs_le_abs_sub t (-q.1)
        rw [abs_neg, sub_neg_eq_add, add_comm t] at h3
        linarith [abs_le.2 ⟨(hK' hq).1.1.le, (hK' hq).1.2.le⟩]
      refine ((F.turn _ _).norm_map _).trans_le ((h _).trans ?_)
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
      nlinarith) (K := {0} ×ˢ K) (prod_mono (by simp) hKd) (isCompact_singleton.prod hK) m
  refine ⟨C, δ, hδ, (eventually_prod_principal_iff.1 hC).mono fun s' h t y hy => ?_⟩
  have h2 := h t (mem_univ t) (0, y) ⟨rfl, hy⟩
  rwa [hadd, iteratedFDeriv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero] at h2

/-- **Families which are smooth in the mean** over the cylinder of a closed manifold, decay
exponentially and have bounded derivatives of all orders are decaying families. -/
theorem isDecayingFamily_of_contDiffOn_Lp [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
    [BorelSpace N] [CompactSpace N] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (F : MetricBundle T V) {U : Set P} (hU : IsOpen U)
    {f : P → ℝ × N → V} (hf : ∀ s ∈ U, F.cylinder.IsSmooth (f s))
    (hd : ∀ s ∈ U, ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ p, ‖f s' p‖ ≤ C * Real.exp (-δ * |p.1|))
    (hb : ∀ s ∈ U, ∀ m, ∃ C : ℝ≥0, ∀ᶠ s' in 𝓝 s, ∀ p, F.cylinder.orderSize m (f s') p ≤ C)
    {G : P → Lp V 2 T.cylinder.volume} (hG : ContDiffOn ℝ ∞ G U)
    (hGf : ∀ s ∈ U, G s =ᵐ[T.cylinder.volume] f s) : F.IsDecayingFamily U f := by
  intro x
  have hO := T.isOpen_chartDomain (T.index x) x
  refine ⟨_, hO, MetricFrame.mem_chartDomain (T.mem_source_index x), contDiffOn_prod_of_exp_decay
    (Module.finBasis ℝ E).addHaar hU hO (f := fun s => F.chartRead x (f s))
    (fun s hs => contDiffOn_chartRead (hf s hs)) (fun s hs K hKO hK m => ?_) fun K hKO hK => ?_⟩
  · exact exists_norm_iteratedFDeriv_chartRead_le_exp hU hf hs (hd s hs) (hb s hs) hKO hK m
  · set φ := extChartAt I x
    set μ := (Module.finBasis ℝ E).addHaar
    have : SecondCountableTopology H := I.secondCountableTopology
    have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
    have hKt : K ⊆ φ.target := hKO.trans inter_subset_left
    obtain ⟨C, hC⟩ := T.exists_map_extChartAt_symm_le x hK hKt μ
    have hφ : AEMeasurable φ.symm (μ.restrict K) :=
      ((continuousOn_extChartAt_symm x).mono hKt).aemeasurable hK.measurableSet
    have h1 : Prod.map id φ.symm =ᵐ[Measure.prod volume (μ.restrict K)]
        (Prod.map id (hφ.mk φ.symm) : ℝ × E → ℝ × N) :=
      (Measure.quasiMeasurePreserving_snd.ae_eq_comp hφ.ae_eq_mk).mono fun p hp => Prod.ext rfl hp
    have h2 : (Measure.prod volume (μ.restrict K)).map (Prod.map id φ.symm) ≤
        C • T.cylinder.volume := by
      rw [Measure.map_congr h1, ← Measure.map_prod_map _ _ measurable_id hφ.measurable_mk,
        ← Measure.map_congr hφ.ae_eq_mk, Measure.map_id, T.volume_cylinder]
      exact (Measure.prod_mono le_rfl hC).trans_eq (Measure.prod_smul_right (C : ℝ≥0∞))
    have h3 := (measurable_id.prodMap hφ.measurable_mk).aemeasurable.congr h1.symm
    obtain ⟨L, hL⟩ := F.cylinder.exists_readLp (T.index x) h3 h2
    refine ⟨fun s => L (G s), L.contDiff.comp_contDiffOn hG, fun s hs => (hL _).trans ?_⟩
    exact (PropertyP.Interior.ae_comp_of_map_le h3 h2 (hGf s hs)).mono fun p hp => congrArg _ hp

end MetricBundle

end FurtherProofs.InstantonKnot
