/-
Parallel sections of local class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Parallel sections are smooth

A section of local class `L²_1` whose covariant derivative vanishes is smooth: in each gauge its
derivatives are the values of a smooth field of linear maps on it.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_seq_convergesInMean`,
  `FurtherProofs.InstantonKnot.MetricBundle.isLocalJet_jet`: sections of class `L²_1` are limits
  of smooth sections.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.exists_parallel`: parallel sections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : M → V}

/-- Sections of class `L²_1` are limits in square mean of smooth sections with compact support,
together with the covariant derivatives. -/
theorem exists_seq_convergesInMean (J : F.jets) : ∃ w : ℕ → M → V, (∀ m, F.IsSmooth (w m)) ∧
    (∀ m, HasCompactSupport (w m)) ∧ ConvergesInMean 2 T.volume w (F.jetValue J) ∧
      ConvergesInMean 2 T.volume (fun m => F.gradient (w m)) (F.jetGradient J) := by
  obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1 J.2
  choose w hw hKw using hK
  have hconv {W : Type _} [NormedAddCommGroup W] {u : ℕ → Lp W 2 T.volume} {g : Lp W 2 T.volume}
      {v : ℕ → M → W} (h : Tendsto u atTop (𝓝 g)) (hv : ∀ m, u m =ᵐ[T.volume] v m) :
      ConvergesInMean 2 T.volume v g := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
    exact ConvergesInMean.congr ⟨fun m => Lp.memLp (u m), Lp.memLp g, h⟩ hv (ae_eq_refl _)
  exact ⟨w, fun m => (hKw m).isSmooth, hw,
    hconv (((WithLp.fstL 2 ℝ _ _).continuous.tendsto J.1).comp hlim) fun m => (hKw m).fst_ae_eq,
    hconv (((WithLp.sndL 2 ℝ _ _).continuous.tendsto J.1).comp hlim) fun m => (hKw m).snd_ae_eq⟩

/-- Sections of class `L²_1` are so on compact sets. -/
theorem isLocalJet_jet (J : F.jets) : F.IsLocalJet (F.jetValue J) (F.jetGradient J) := by
  obtain ⟨w, hw, -, h1, h2⟩ := F.exists_seq_convergesInMean J
  exact ⟨w, hw, h1.convergesLocally, fun i =>
    (h2.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)).convergesLocally⟩

/-- **Parallel sections are smooth.** -/
theorem IsLocalJet.exists_parallel [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    (h : F.IsLocalJet f 0) : ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w ∧ F.gradient w = 0 := by
  have hk (k : T.Index) := have := T.sigmaCompactSpace_piece k
    PropertyP.IsLocalJet.exists_contMDiff (L := fun i (x : T.piece k) => -F.gaugeForm k i x)
      (f := fun x : T.piece k => F.read k f x)
      (fun i => (F.contMDiff_piecePotential k i).neg) (by simpa using h.read k)
  choose v hv hfv hd using hk
  obtain ⟨w, hw, hfw⟩ := exists_isSmooth_of_forall_memLoc (F := F) (f := f) fun m k =>
    have := T.sigmaCompactSpace_piece k
    (memLocFrameL2Sobolev_of_contMDiff _ m (hv k)).congr_ae (hfv k).symm
  have h1 (k : T.Index) (x : T.piece k) (j : Fin n) : F.deriv j w x = 0 := by
    have := isOpenPosMeasure_frameVolume (T.isLocalFrameOn_gaugeFrame k)
    have h2 : (fun x : T.piece k => F.read k w x) = v k := by
      refine (Continuous.ae_eq_iff_eq (frameVolume (T.gaugeFrame k)) ?_ (hv k).continuous).1 ?_
      · exact ((hw k).comp_contMDiff contMDiff_subtype_val fun x => x.2).continuous
      · refine Filter.EventuallyEq.trans ?_ (hfv k)
        exact (T.ae_gaugeFrame_iff k (p := fun x => F.read k w x = F.read k f x)).2
          (hfw.mono fun x hx _ => congrArg (F.turn k x) hx.symm)
    have h3 (i : Fin n) : ∑ j, T.turn k x i j • F.turn k x (F.deriv j w x) = 0 := by
      have h4 := frameDeriv_read (k := k) (hw.isDiffAt x) i
      rw [h2, hd, congrFun h2 x] at h4
      exact sub_eq_neg_self.1 h4.symm
    have h4 := T.sum_turn_smul_sum k x (fun j => F.turn k x (F.deriv j w x)) j
    simp only [h3, smul_zero, Finset.sum_const_zero] at h4
    exact (map_eq_zero_iff _ (F.turn k x).injective).1 h4.symm
  exact ⟨w, hw, hfw, funext fun x => PiLp.ext fun j => h1 _ ⟨x, T.mem_source_index x⟩ j⟩

end FurtherProofs.InstantonKnot.MetricBundle
