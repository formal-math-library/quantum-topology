/-
Functions of class `L²_1` on the domain of a gauge as sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Mean

/-!
# Sections of class `L²_1` from a gauge

A function on the domain of a gauge which vanishes outside a compact set and is square integrable
together with its weak derivatives along the frame of the gauge is a section of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_jet_ofPiece`: the section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter Function TopologicalSpace
open FurtherProofs.PropertyP (convergesInMean_field convergesInMean_jetMap exists_approx)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant derivative in a gauge as a map of the value and the derivatives. -/
def pieceGradient (F : MetricBundle T V) (k : T.Index) (x : T.piece k) :
    V × (Fin n → V) →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.snd ℝ V (Fin n → V) +
      (ContinuousLinearMap.pi fun i => F.piecePotential k i x) ∘L
        ContinuousLinearMap.fst ℝ V (Fin n → V))

@[simp]
theorem pieceGradient_apply (F : MetricBundle T V) (x : T.piece k) (J : V × (Fin n → V))
    (i : Fin n) : F.pieceGradient k x J i = J.2 i + F.piecePotential k i x J.1 := rfl

theorem continuous_pieceGradient (F : MetricBundle T V) (k : T.Index) :
    Continuous (F.pieceGradient k) :=
  continuous_clm_apply.2 fun _ => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.add ((F.contMDiff_piecePotential k i).continuous.clm_apply continuous_const))

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The covariant derivative of a function on the domain of a gauge. -/
theorem gradient_ofPiece (F : MetricBundle T V) {u : T.piece k → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u)
    (hc : HasCompactSupport u) : F.gradient (F.ofPiece k u) = F.forms.ofPiece k fun x =>
      F.pieceGradient k x (u x, fun i => frameDeriv (T.gaugeFrame k) i u x) := by
  funext x
  by_cases hx : x ∈ T.source k
  · lift x to T.piece k using hx
    rw [ofPiece_apply, LinearIsometryEquiv.eq_symm_apply]
    ext i
    have h := read_gradient (k := k) ((F.isSmooth_ofPiece hu hc).isDiffAt x) i
    simp only [read_ofPiece] at h
    exact h
  · rw [F.forms.ofPiece_eq_zero _ hx]
    refine gradient_eq_zero_of_notMem_tsupport fun h => hx ?_
    obtain ⟨y, -, rfl⟩ := F.tsupport_ofPiece_subset hc h
    exact y.2

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- Convergence in the mean on the domain of a gauge. -/
theorem tendsto_toLp_ofPiece (F : MetricBundle T V) {u : ℕ → T.piece k → V} {f : T.piece k → V}
    (h : ConvergesInMean 2 (frameVolume (T.gaugeFrame k)) u f) :
    Tendsto (fun m => (F.memLp_ofPiece (h.1 m)).toLp (F.ofPiece k (u m))) atTop
      (𝓝 ((F.memLp_ofPiece h.2.1).toLp (F.ofPiece k f))) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  refine h.2.2.congr fun m => ?_
  rw [← F.ofPiece_sub, F.eLpNorm_ofPiece]

/-- **Functions on the domain of a gauge as sections of class `L²_1`.** -/
theorem exists_jet_ofPiece (F : MetricBundle T V) {K : Set (T.piece k)} (hK : IsCompact K)
    {f : T.piece k → V} {g : Fin n → T.piece k → V} (hf : MemLp f 2 (frameVolume (T.gaugeFrame k)))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume (T.gaugeFrame k)))
    (hfg : ∀ i, IsWeakFrameDeriv (T.isLocalFrameOn_gaugeFrame k) i f (g i))
    (hf0 : ∀ x ∉ K, f x = 0) (hg0 : ∀ i, ∀ x ∉ K, g i x = 0) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] F.ofPiece k f ∧ F.jetGradient J =ᵐ[T.volume]
      F.forms.ofPiece k fun x => F.pieceGradient k x (f x, fun i => g i x) := by
  have := T.sigmaCompactSpace_piece k
  have := Manifold.locallyCompact_of_finiteDimensional I (M := T.piece k)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨w, hw, hwc, hwL, h1, h2⟩ := exists_approx (T.isLocalFrameOn_gaugeFrame k)
    isOpen_interior hK hKL hf hg hfg hf0 hg0
  have h3 := convergesInMean_jetMap (ContinuousLinearMap.id ℝ (V × (Fin n → V))) h1 h2
  have h4 : ConvergesInMean 2 (frameVolume (T.gaugeFrame k)) (fun m x => F.pieceGradient k x
      (w m x, fun i => frameDeriv (T.gaugeFrame k) i (w m) x))
      fun x => F.pieceGradient k x (f x, fun i => g i x) := by
    refine (convergesInMean_field (F.continuous_pieceGradient k) hL ENNReal.ofNat_ne_top
      (h3.convergesLocally L hL)).of_restrict hL.measurableSet (fun m x hx => ?_) fun x hx => ?_
    · have hx' : x ∉ tsupport (w m) := fun h => hx (interior_subset (hwL m h))
      simp only [image_eq_zero_of_notMem_tsupport hx',
        frameDeriv_eq_zero_of_notMem_tsupport _ _ hx']
      exact map_zero _
    · have hx' : x ∉ K := fun h => hx (interior_subset (hKL h))
      simp only [hf0 x hx', hg0 _ x hx']
      exact map_zero _
  choose J hJ using fun m => (F.isSmooth_ofPiece (hw m) (hwc m)).exists_isJet
    (F.hasCompactSupport_ofPiece (hwc m))
  set P : JetSpace T V := WithLp.toLp 2 ((F.memLp_ofPiece h1.2.1).toLp _,
    (F.forms.memLp_ofPiece h4.2.1).toLp _)
  have hlim : Tendsto (fun m => (J m).1) atTop (𝓝 P) := by
    refine tendsto_jetSpace ((F.tendsto_toLp_ofPiece h1).congr fun m => Lp.ext ?_)
      ((F.forms.tendsto_toLp_ofPiece h4).congr fun m => Lp.ext ?_)
    · exact (MemLp.coeFn_toLp _).trans (hJ m).fst_ae_eq.symm
    · refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (hJ m).snd_ae_eq.symm)
      rw [F.gradient_ofPiece (hw m) (hwc m)]
  exact ⟨⟨P, F.compactJets.isClosed_topologicalClosure.mem_of_tendsto hlim
    (Eventually.of_forall fun m => (J m).2)⟩, (F.memLp_ofPiece h1.2.1).coeFn_toLp,
    (F.forms.memLp_ofPiece h4.2.1).coeFn_toLp⟩

end FurtherProofs.InstantonKnot.MetricBundle
