/-
Lower bounds of indices in the frames of other metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Partial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EndEnergy

/-!
# Lower bounds of indices for other data

Lower bounds of the indices of solutions up to late times on the ends depend on the equations only.
They do not depend on the frames in which these are written.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasIndicesFrom.congr`: the same equations.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasIndicesFrom.of_stretch`: **other frames**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {ι κ : Type*} {l : Filter ι} {N : κ → SliceDatum J} {ε : κ → ℝ} {m : ℝ}

/-- **Equations which are the same** have the same lower bounds. -/
theorem HasIndicesFrom.congr {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
    {W : ∀ i, (F i).Ends N ε} {P P' : ∀ i, Family (F i) Unit} (h : HasIndicesFrom l W P m)
    (hP : ∀ i, (P' i).fixedTerm = (P i).fixedTerm)
    (hPP : ∀ᶠ i in l, (P' i).AgreesAt () (P i) ()) : HasIndicesFrom l W P' m := by
  have h2 : ∀ᶠ i in l, ∀ A : M i → FormSpace, ((P' i).problem fun _ _ => ()).equation ((), A) =
      ((P i).problem fun _ _ => ()).equation ((), A) := hPP.mono fun i hi A =>
    funext fun x => congrArg₂ (fun G τ => (F i).theory.equation G A x + τ A x) hi.1 hi.2
  obtain ⟨C, hC, h3⟩ := h.exists_energy_le
  refine ⟨⟨C, hC, ?_⟩, h.eventually_innerPart_le, fun hA hq c hc δ hδ => h.le
    ⟨hA.tendsto, hA.isConnection, fun r => ?_, hA.isCalmAt⟩ hq (fun i => hP i ▸ hc i) δ hδ⟩
  · filter_upwards [h2, h3] with i h2 h3 A hA t ht h0 using h3 A hA t ht fun x hx =>
      (congrFun (h2 A) x).symm.trans (h0 x hx)
  · filter_upwards [h2, hA.equation_eq_zero r] with i h2 h3 x hx using
      (congrFun (h2 _) x).symm.trans (h3 x hx)

section Stretch

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends N ε}

section One

variable {G : T.Stretch} (hW : ∀ x, 0 < W.time x → G.toFun x = 1) {t : κ → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The ends in other frames are the same. -/
private theorem stretch_map_eq (k : κ) (p : ℝ × (N k).Slice) :
    ((W.stretch le_rfl hW).endAt k).map p = (W.endAt k).map p := by
  rw [stretch_map, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem before_stretch : (W.stretch le_rfl hW).before t = W.before t :=
  congrArg _ (iUnion_congr fun k => image_congr fun p _ => stretch_map_eq hW k p)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] {A : M → FormSpace}
  (hA : F.IsConnection A)
include hA

/-- The charge before given times in other frames. -/
private theorem chargeBefore_stretch (ht : ∀ k, 0 ≤ t k) :
    (W.stretch le_rfl hW).chargeBefore (G.components A) t = W.chargeBefore A t := by
  rw [chargeBefore, before_stretch, chargeBefore,
    setIntegral_chargeDensity_stretch G hA (W.isClosed_before ht).measurableSet]

/-- The energy on the ends before given times in other frames. -/
private theorem lintegral_stretch (ht : ∀ k, 0 ≤ t k) :
    ∫⁻ x in (W.stretch le_rfl hW).before t ∩ {x | 0 < (W.stretch le_rfl hW).time x},
        (F.stretch G).endDensity (W.stretch le_rfl hW).time (G.components A) x
          ∂(T.stretch G).volume =
      ∫⁻ x in W.before t ∩ {x | 0 < W.time x}, F.endDensity W.time A x ∂T.volume := by
  have h1 : {x | 0 < (W.stretch le_rfl hW).time x} = {x | 0 < W.time x} := by simp
  have hU : MeasurableSet (W.before t ∩ {x | 0 < W.time x}) :=
    (W.isClosed_before ht).measurableSet.inter
      (isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).measurableSet
  rw [before_stretch, h1, setLIntegral_congr_fun hU fun x hx =>
    W.endDensity_stretch le_rfl hW (hA.1.isSmoothAt x) hx.2, G.volume_stretch,
    restrict_withDensity hU, withDensity_congr_ae (g := 1), withDensity_one]
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [hW x hx.2, Matrix.det_one, inv_one, ENNReal.ofReal_one, Pi.one_apply]

end One

/-- **Lower bounds of indices** do not depend on the frames. -/
theorem HasIndicesFrom.of_stretch [J.Boundaryless] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [Finite κ] (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hN : ∀ k, (N k).term.IsRegular) {G : ι → T.Stretch}
    (hW : ∀ i x, 0 < W.time x → (G i).toFun x = 1)
    (hδ : ∀ᶠ δ in 𝓝[>] 0, ∀ i, (W.stretch le_rfl (hW i)).innerPart δ = W.innerPart δ)
    {P : ι → Family F Unit} (hP : ∀ i, (P i).IsAdapted W)
    (h : HasIndicesFrom l (fun i => W.stretch le_rfl (hW i)) (fun i =>
      (P i).stretch (W.isEndSystem.isCompact_le 0) fun x hx => hW i x (not_le.1 hx)) m) :
    HasIndicesFrom l (fun _ => W) P m := by
  cases nonempty_fintype κ
  have h1 (i : ι) {A : M → FormSpace} (hA : F.IsConnection A) (x : M) :
      (((P i).stretch (W.isEndSystem.isCompact_le 0) fun x hx => hW i x (not_le.1 hx)).problem
        fun _ _ => ()).equation ((), (G i).components A) x =
          ((P i).problem fun _ _ => ()).equation ((), A) x :=
    ((P i).problem fun _ _ => ()).equation_rebase hA.1 () x
  obtain ⟨C, hC, h2⟩ := h.exists_energy_le
  refine ⟨⟨C, hC, h2.mono fun i h2 A hA t ht h0 => ?_⟩,
    .of_forall fun δ => ⟨_, fun _ => le_rfl⟩, fun {A t u} hA ⟨q, hq⟩ c hc δ hδ' => ?_⟩
  · have ht0 (k : κ) : 0 ≤ t k := hC.trans (ht k)
    have h3 := h2 _ ((F.isConnection_components (G i)).2 hA) t ht fun x hx => by
      rw [before_stretch] at hx
      exact (h1 i hA x).trans (h0 x hx)
    rwa [chargeBefore_stretch (hW i) hA ht0, lintegral_stretch (hW i) hA ht0] at h3
  · have hS (N : SliceDatum J) : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter
        N.perturbation.toFun R :=
      ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
    have hP' (i : ι) : ((P i).stretch (W.isEndSystem.isCompact_le 0) fun x hx =>
        hW i x (not_le.1 hx)).IsAdapted (W.stretch le_rfl (hW i)) := by
      obtain ⟨R, hR⟩ := hP i
      exact ⟨_, fun k => W.isSliceTermAfter_stretch le_rfl (hW i) (hR k)⟩
    choose c' _ hc' _ using fun i => (W.stretch le_rfl (hW i)).exists_hasIndices hE hE' hN (hP' i)
      fun k => hS (N k)
    obtain ⟨η, hη, hη'⟩ := ((eventually_all.2 fun k => (N k).eventually_hasGap).and hδ).exists
    have h3 (i : ι) : c' i u = c i u := by
      rw [(hc' i).eq_innerPart_add hN (hP' i) hη, (hc i).eq_innerPart_add hN (hP i) hη, hη']
    have h4 : ∀ᶠ i in l, ∀ k, 0 ≤ t k i := eventually_all.2 fun k =>
      (hA.tendsto k).eventually_ge_atTop 0
    have h5 := h.le (A := fun i => (G i).components (A i)) (t := t) (u := u) ⟨hA.tendsto,
      fun i => (F.isConnection_components (G i)).2 (hA.isConnection i), fun r =>
        (hA.equation_eq_zero r).mono fun i h0 x hx => ?_, fun k => ?_⟩ ⟨q, ?_⟩ hc' δ hδ'
    · filter_upwards [h4, h5] with i h4 h5
      rwa [chargeBefore_stretch (hW i) (hA.isConnection i) h4, h3] at h5
    · rw [before_stretch] at hx
      exact (h1 i (hA.isConnection i) x).trans (h0 x hx)
    · obtain ⟨B, hB, hBA, hBu⟩ := hA.isCalmAt k
      refine ⟨B, hB, fun i p hp => (hBA i p hp).trans ?_, hBu⟩
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        (zero_lt_one.trans_le hp)] with q hq
      rw [Function.comp_apply, Function.comp_apply, stretch_map_eq]
      refine ((G i).components_of_eq_one _ (hW i _ ?_)).symm
      exact hq.trans_eq (W.time_map k hq).symm
    · filter_upwards [h4, hq] with i h4 hq
      rwa [chargeBefore_stretch (hW i) (hA.isConnection i) h4]

end Stretch

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
