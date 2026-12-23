/-
Sections of class `L²_2` with compact support in the domain of a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedApprox

/-!
# Sections of class `L²_2` in a gauge

In a gauge a section with compact support is a function on an open subset with a smooth frame.  If
this function is of class `L²_2`, then it is a limit of smooth functions with compact support, so
the section is of class `L²_2`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_secondJets_ofPiece`: functions of class `L²_2`
  in a gauge are sections of class `L²_2`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : T.piece k → V}

/-- The covariant derivative of a section, given by its reading in a gauge. -/
private def readGradient (F : MetricBundle T V) (k : T.Index) (u : T.piece k → V) (x : T.piece k) :
    PiLp 2 fun _ : Fin n => V :=
  F.pieceGradient k x (u x, fun i => frameDeriv (T.gaugeFrame k) i u x)

private theorem contMDiff_readGradient (F : MetricBundle T V) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
    ContMDiff I 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞ (F.readGradient k u) :=
  (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp (contMDiff_pi_space.2 fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (T.isLocalFrameOn_gaugeFrame k) i) hu).add ((F.contMDiff_piecePotential k i).clm_apply hu))

omit [FiniteDimensional ℝ E] in
private theorem tsupport_readGradient_subset (F : MetricBundle T V) (u : T.piece k → V) :
    tsupport (F.readGradient k u) ⊆ tsupport u :=
  closure_minimal (fun x hx => by_contra fun h => hx (by
    ext i
    simp [readGradient, frameDeriv_eq_zero_of_notMem_tsupport _ _ h,
      image_eq_zero_of_notMem_tsupport h])) (isClosed_tsupport u)

section Limits

variable {X W : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- Forms converge in the mean if their components do. -/
private theorem exists_convergesInMean_piLp {u : ℕ → X → PiLp 2 fun _ : Fin n => W}
    (h : ∀ i, ∃ f, ConvergesInMean 2 ν (fun m x => u m x i) f) :
    ∃ f, ConvergesInMean 2 ν u f := by
  choose f hf using h
  refine ⟨fun x => ∑ i, ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm :
    (Fin n → W) →L[ℝ] PiLp 2 fun _ : Fin n => W) (ContinuousLinearMap.single ℝ _ i (f i x)), ?_⟩
  refine (PropertyP.convergesInMean_finsetSum Finset.univ fun i => (hf i).clm
    (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm :
      (Fin n → W) →L[ℝ] PiLp 2 fun _ : Fin n => W) ∘L ContinuousLinearMap.single ℝ _ i)).congr
        (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => rfl)
  ext i
  simp [Pi.single_apply]

/-- A continuous field of linear maps preserves convergence in the mean of functions with supports
in one compact set. -/
private theorem exists_convergesInMean_field [TopologicalSpace X] [T2Space X] [BorelSpace X]
    [FiniteDimensional ℝ W] {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W'] {A : X → W →L[ℝ] W'} (hA : Continuous A) {L : Set X} (hL : IsCompact L)
    {u : ℕ → X → W} (hu : ∀ m, tsupport (u m) ⊆ L) (h : ∃ f, ConvergesInMean 2 ν u f) :
    ∃ f, ConvergesInMean 2 ν (fun m x => A x (u m x)) f := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨fun x => L.indicator A x (f x), (PropertyP.convergesInMean_clm_apply (p := 2)
    ENNReal.ofNat_ne_top (L := fun _ => L.indicator A) (C := max C 0)
    (fun _ => (hA.stronglyMeasurable.indicator hL.measurableSet).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun x => ?_) hf (ae_of_all _ fun x => tendsto_const_nhds)).congr
      (fun m => ae_of_all _ fun x => ?_) (ae_eq_refl _)⟩
  · by_cases hx : x ∈ L
    · rw [indicator_of_mem hx]
      exact (hC x hx).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _
  · by_cases hx : x ∈ L
    · simp only [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hu m h)]

end Limits

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Covariant derivatives of a convergent sequence of functions with supports in one compact set. -/
private theorem exists_convergesInMean_readGradient (F : MetricBundle T V) {L : Set (T.piece k)}
    (hL : IsCompact L) {w : ℕ → T.piece k → V} (hwL : ∀ m, tsupport (w m) ⊆ L)
    (h0 : ∃ f, ConvergesInMean 2 (frameVolume (T.gaugeFrame k)) w f)
    (h1 : ∀ i, ∃ f, ConvergesInMean 2 (frameVolume (T.gaugeFrame k))
      (fun m => frameDeriv (T.gaugeFrame k) i (w m)) f) :
    ∃ f, ConvergesInMean 2 (frameVolume (T.gaugeFrame k)) (fun m => F.readGradient k (w m)) f :=
  exists_convergesInMean_piLp fun i => by
    obtain ⟨f, hf⟩ := h1 i
    obtain ⟨g, hg⟩ :=
      exists_convergesInMean_field (F.contMDiff_piecePotential k i).continuous hL hwL h0
    exact ⟨_, hf.add hg⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Functions of class `L²_2` in a gauge are sections of class `L²_2`.** -/
theorem exists_secondJets_ofPiece (F : MetricBundle T V) {f : T.piece k → V}
    (hf : MemLp f 2 (frameVolume (T.gaugeFrame k))) {w : ℕ → T.piece k → V}
    (h : PropertyP.IsApproximation (T.gaugeFrame k) 2 f w) :
    ∃ J : F.secondJets, F.jetValue (F.toJet J) =ᵐ[T.volume] F.ofPiece k f := by
  have he := T.isLocalFrameOn_gaugeFrame k
  have hd := isLocallyFiniteMeasure_frameVolume he
  have hs (i : Fin n) := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨L, hL, hwL⟩ := h.exists_isCompact
  have hw := h.contMDiff
  have hc (m : ℕ) : HasCompactSupport (w m) := hL.of_isClosed_subset (isClosed_tsupport _) (hwL m)
  have hmem {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {v : T.piece k → W}
      (hv : ContMDiff I 𝓘(ℝ, W) ∞ v) (hvc : HasCompactSupport v) :
      MemLp v 2 (frameVolume (T.gaugeFrame k)) := hv.continuous.memLp_of_hasCompactSupport hvc
  have h0 : ConvergesInMean 2 (frameVolume (T.gaugeFrame k)) w f :=
    ⟨fun m => hmem (hw m) (hc m), hf, h.tendsto⟩
  have h1 (i : Fin n) : ∃ g, ConvergesInMean 2 (frameVolume (T.gaugeFrame k))
      (fun m => frameDeriv (T.gaugeFrame k) i (w m)) g := by
    obtain ⟨g, hg, hlim⟩ := h.exists_tendsto [i] (by simp)
    exact ⟨g, fun m => hmem (contMDiff_frameDeriv (hs i) (hw m))
      (hasCompactSupport_frameDeriv _ i (hc m)), hg, hlim⟩
  have h2 (j i : Fin n) : ∃ g, ConvergesInMean 2 (frameVolume (T.gaugeFrame k))
      (fun m => frameDeriv (T.gaugeFrame k) j (frameDeriv (T.gaugeFrame k) i (w m))) g := by
    obtain ⟨g, hg, hlim⟩ := h.exists_tendsto [j, i] (by simp)
    exact ⟨g, fun m => hmem (contMDiff_frameDeriv (hs j) (contMDiff_frameDeriv (hs i) (hw m)))
      (hasCompactSupport_frameDeriv _ j (hasCompactSupport_frameDeriv _ i (hc m))), hg, hlim⟩
  set z : ℕ → T.piece k → PiLp 2 fun _ : Fin n => V := fun m => F.readGradient k (w m)
  have hz (m : ℕ) : ContMDiff I 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞ (z m) :=
    F.contMDiff_readGradient (hw m)
  have hzL (m : ℕ) : tsupport (z m) ⊆ L := (F.tsupport_readGradient_subset _).trans (hwL m)
  have h3 := F.exists_convergesInMean_readGradient hL hwL ⟨f, h0⟩ h1
  have h4 (j : Fin n) : ∃ g, ConvergesInMean 2 (frameVolume (T.gaugeFrame k))
      (fun m => frameDeriv (T.gaugeFrame k) j (z m)) g := by
    refine exists_convergesInMean_piLp fun i => ?_
    have hΓ := F.contMDiff_piecePotential k i
    obtain ⟨a, ha⟩ := h2 j i
    obtain ⟨b, hb⟩ := exists_convergesInMean_field (contMDiff_frameDeriv (hs j) hΓ).continuous hL
      hwL ⟨f, h0⟩
    obtain ⟨c, hc⟩ := exists_convergesInMean_field hΓ.continuous hL (fun m =>
      closure_minimal (fun x hx => hwL m (by_contra fun h => hx
        (frameDeriv_eq_zero_of_notMem_tsupport _ _ h))) hL.isClosed) (h1 j)
    refine ⟨_, (ha.add (hb.add hc)).congr (fun m => ae_of_all _ fun x => ?_) (ae_eq_refl _)⟩
    have h5 := frameDeriv_clm_apply (T.gaugeFrame k) j (PiLp.proj 2 (fun _ : Fin n => V) i)
      ((hz m).mdifferentiableAt (x := x) (by simp))
    refine Eq.trans ?_ h5
    refine ((frameDeriv_fun_add (T.gaugeFrame k) j
      ((contMDiff_frameDeriv (hs i) (hw m)).mdifferentiableAt (by simp))
      ((hΓ.clm_apply (hw m)).mdifferentiableAt (by simp))).trans (congrArg _ ?_)).symm
    exact frameDeriv_fun_bilin (T.gaugeFrame k) j (ContinuousLinearMap.id ℝ (V →L[ℝ] V))
      (hΓ.mdifferentiableAt (by simp)) ((hw m).mdifferentiableAt (by simp))
  obtain ⟨g, hg⟩ := h3
  obtain ⟨y, hy⟩ := F.forms.exists_convergesInMean_readGradient hL hzL ⟨g, hg⟩ h4
  choose J hJ using fun m => (F.isSmooth_ofPiece (hw m) (hc m)).exists_isSecondJet
    (F.hasCompactSupport_ofPiece (hc m))
  have hlim {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (G : MetricBundle T W) {v : ℕ → T.piece k → W} {g : T.piece k → W}
      (hv : ConvergesInMean 2 (frameVolume (T.gaugeFrame k)) v g) {K : ℕ → Lp W 2 T.volume}
      (hK : ∀ m, K m =ᵐ[T.volume] G.ofPiece k (v m)) :
      Tendsto K atTop (𝓝 ((G.memLp_ofPiece hv.2.1).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hv.2.2.congr fun m => ?_
    rw [← G.eLpNorm_ofPiece, G.ofPiece_sub]
    exact (eLpNorm_congr_ae ((hK m).sub (G.memLp_ofPiece hv.2.1).coeFn_toLp)).symm
  have hz1 (m : ℕ) : F.gradient (F.ofPiece k (w m)) = F.forms.ofPiece k (z m) :=
    F.gradient_ofPiece (hw m) (hc m)
  have hz2 (m : ℕ) : F.forms.gradient (F.gradient (F.ofPiece k (w m))) =
      F.forms.forms.ofPiece k (F.forms.readGradient k (z m)) := by
    rw [hz1]
    exact F.forms.gradient_ofPiece (hz m) (hL.of_isClosed_subset (isClosed_tsupport _) (hzL m))
  have h5 := hlim F h0 fun m => (hJ m).fst.fst_ae_eq
  have h6 := hlim F.forms hg fun m => (hz1 m) ▸ (hJ m).fst.snd_ae_eq
  have h7 := hlim F.forms hg fun m => (hz1 m) ▸ (hJ m).snd.fst_ae_eq
  have h8 := hlim F.forms.forms hy fun m => (hz2 m) ▸ (hJ m).snd.snd_ae_eq
  set A : SecondJetSpace T V := WithLp.toLp 2
    (WithLp.toLp 2 ((F.memLp_ofPiece h0.2.1).toLp _, (F.forms.memLp_ofPiece hg.2.1).toLp _),
      WithLp.toLp 2 ((F.forms.memLp_ofPiece hg.2.1).toLp _,
        (F.forms.forms.memLp_ofPiece hy.2.1).toLp _))
  have h9 : Tendsto (fun m => (J m).1) atTop (𝓝 A) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto (A.fst, A.snd)).comp
      ((tendsto_jetSpace (J := A.fst) h5 h6).prodMk_nhds (tendsto_jetSpace (J := A.snd) h7 h8))
  exact ⟨⟨A, F.compactSecondJets.isClosed_topologicalClosure.mem_of_tendsto h9
    (Eventually.of_forall fun m => (J m).2)⟩, (F.memLp_ofPiece h0.2.1).coeFn_toLp⟩

end FurtherProofs.InstantonKnot.MetricBundle
