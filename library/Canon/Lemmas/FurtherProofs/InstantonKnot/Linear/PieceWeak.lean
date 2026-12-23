/-
Sections of class `L²_1` in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox

/-!
# Sections of class `L²_1` in a gauge

In a gauge a section of class `L²_1` is a function on an open subset with a smooth frame, and it has
weak derivatives along this frame.  They are the components of its covariant derivative minus the
potential.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.piecePotential`: the potential of the connection along
  the frame of a gauge.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.read_gradient`: the covariant derivative in a gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.isWeakFrameDeriv_read`: the weak derivatives.
* `FurtherProofs.InstantonKnot.MetricBundle.injective_jetValue`: a section of class `L²_1`
  determines its covariant derivative.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (ConvergesLocally convergesInMean_field
  isWeakFrameDeriv_of_convergesLocally)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : M → V}

/-- The potential of the connection along the `i`-th vector of the frame of a gauge. -/
def piecePotential (F : MetricBundle T V) (k : T.Index) (i : Fin n) (x : T.piece k) : V →L[ℝ] V :=
  (∑ j, T.turn k x i j • F.form k j x).toContinuousLinearMap

theorem piecePotential_apply (F : MetricBundle T V) (k : T.Index) (i : Fin n) (x : T.piece k)
    (p : V) : F.piecePotential k i x p = ∑ j, T.turn k x i j • F.form k j x p := by
  simp [piecePotential]

theorem contMDiff_piecePotential (F : MetricBundle T V) (k : T.Index) (i : Fin n) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (F.piecePotential k i) := by
  set b := finBasis ℝ V
  have h (p : V) : ContMDiff I 𝓘(ℝ, V) ∞ fun x => F.piecePotential k i x p := fun x => by
    simp only [piecePotential_apply]
    exact contMDiffAt_subtype_iff.2
      ((F.contMDiffOn_form k i p).contMDiffAt ((T.isOpen_source k).mem_nhds x.2))
  have hF : F.piecePotential k i = fun x =>
      ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (F.piecePotential k i x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hF]
  exact contMDiff_finsetSum fun j _ => (ContinuousLinearMap.smulRightL ℝ V V
    (b.coord j).toContinuousLinearMap).contMDiff.comp (h (b j))

variable [FiniteDimensional ℝ E]

/-- **The covariant derivative in a gauge.** -/
theorem read_gradient {x : T.piece k} (hf : F.IsDiffAt f x) (i : Fin n) :
    F.forms.read k (F.gradient f) x i =
      frameDeriv (T.gaugeFrame k) i (fun y => F.read k f y) x +
        F.piecePotential k i x (F.read k f x) := by
  rw [read, forms_turn_apply, T.frameDeriv_gaugeFrame k ((isDiffAt_iff x.2).1 hf),
    piecePotential_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [gradient_apply, turn_deriv x.2 hf, smul_add]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {p : ℝ≥0∞}

omit [FiniteDimensional ℝ V] in
/-- Readings in a gauge have smaller norms. -/
theorem eLpNorm_read_le (F : MetricBundle T V) (k : T.Index) (f : M → V) (p : ℝ≥0∞) :
    eLpNorm (fun x : T.piece k => F.read k f x) p (frameVolume (T.gaugeFrame k)) ≤
      eLpNorm f p T.volume := by
  have h1 : eLpNorm (fun x : T.piece k => F.read k f x) p (frameVolume (T.gaugeFrame k)) =
      eLpNorm (fun x : T.piece k => f x) p (frameVolume (T.gaugeFrame k)) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => (F.turn k x).norm_map (f x))
  refine h1.trans_le (((T.measurableEmbedding_val k).eLpNorm_map_measure (g := f)).symm.trans_le ?_)
  rw [T.map_frameVolume_gaugeFrame]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem memLp_read (F : MetricBundle T V) (k : T.Index) (hf : MemLp f p T.volume) :
    MemLp (fun x : T.piece k => F.read k f x) p (frameVolume (T.gaugeFrame k)) := by
  refine ⟨?_, (F.eLpNorm_read_le k f p).trans_lt hf.2⟩
  obtain ⟨g, hg, hfg⟩ := hf.1
  refine ⟨fun x => F.read k g x,
    (F.stronglyMeasurable_turn k hg).comp_measurable measurable_subtype_coe, ?_⟩
  exact (T.ae_gaugeFrame_iff k (p := fun x => F.read k f x = F.read k g x)).2
    (hfg.mono fun x hx _ => congrArg (F.turn k x) hx)

theorem convergesInMean_read (F : MetricBundle T V) (k : T.Index) {u : ℕ → M → V}
    (h : ConvergesInMean p T.volume u f) : ConvergesInMean p (frameVolume (T.gaugeFrame k))
      (fun m (x : T.piece k) => F.read k (u m) x) fun x => F.read k f x := by
  refine ⟨fun m => F.memLp_read k (h.1 m), F.memLp_read k h.2.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => zero_le)
      fun m => ?_⟩
  refine (eLpNorm_congr_ae (ae_of_all _ fun x => ?_)).trans_le (F.eLpNorm_read_le k (u m - f) p)
  exact (map_sub (F.turn k x) _ _).symm

variable [T2Space M]

/-- **The weak derivatives of a section of class `L²_1` in a gauge.** -/
theorem isWeakFrameDeriv_read (J : F.jets) (k : T.Index) (i : Fin n) :
    IsWeakFrameDeriv (T.isLocalFrameOn_gaugeFrame k) i (fun x => F.read k (F.jetValue J) x)
      fun x => F.forms.read k (F.jetGradient J) x i -
        F.piecePotential k i x (F.read k (F.jetValue J) x) := by
  have := T.sigmaCompactSpace_piece k
  have := isLocallyFiniteMeasure_frameVolume (T.isLocalFrameOn_gaugeFrame k)
  obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1 J.2
  choose w hw hKw using hK
  have hconv {W : Type _} [NormedAddCommGroup W] {u : ℕ → Lp W 2 T.volume} {g : Lp W 2 T.volume}
      {v : ℕ → M → W} (h : Tendsto u atTop (𝓝 g)) (hv : ∀ m, u m =ᵐ[T.volume] v m) :
      ConvergesInMean 2 T.volume v g := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
    exact ConvergesInMean.congr ⟨fun m => Lp.memLp (u m), Lp.memLp g, h⟩ hv (ae_eq_refl _)
  have h1 : ConvergesInMean 2 T.volume w (F.jetValue J) :=
    hconv (((WithLp.fstL 2 ℝ _ _).continuous.tendsto J.1).comp hlim) fun m => (hKw m).fst_ae_eq
  have h2 : ConvergesInMean 2 T.volume (fun m => F.gradient (w m)) (F.jetGradient J) :=
    hconv (((WithLp.sndL 2 ℝ _ _).continuous.tendsto J.1).comp hlim) fun m => (hKw m).snd_ae_eq
  have h3 := F.convergesInMean_read k h1
  have h4 := F.forms.convergesInMean_read k h2
  refine isWeakFrameDeriv_of_convergesLocally (F := fun m (x : T.piece k) => F.read k (w m) x)
    (G := fun m => frameDeriv (T.gaugeFrame k) i fun x => F.read k (w m) x) (fun m => ?_)
    h3.convergesLocally.of_two (ConvergesLocally.of_two fun L hL => ?_)
  · exact isWeakFrameDeriv_frameDeriv _ i (ContMDiff.of_le (n := ∞) (fun x =>
      contMDiffAt_subtype_iff.2 ((hKw m).isSmooth.contMDiffAt x.2)) (by simp))
  · refine ((h4.convergesLocally L hL).clm (PiLp.proj 2 (fun _ : Fin n => V) i)).add
      ((convergesInMean_field (F.contMDiff_piecePotential k i).continuous hL ENNReal.ofNat_ne_top
        (h3.convergesLocally L hL)).clm (-ContinuousLinearMap.id ℝ V)) |>.congr (fun m => ?_) ?_
    · refine ae_of_all _ fun x => ?_
      have h := read_gradient (k := k) ((hKw m).isSmooth.isDiffAt x) i
      show F.forms.read k (F.gradient (w m)) x i + -F.piecePotential k i x (F.read k (w m) x) = _
      rw [h, add_neg_cancel_right]
    · exact ae_of_all _ fun x => (sub_eq_add_neg _ _).symm

/-- **A section of class `L²_1` determines its covariant derivative.** -/
theorem injective_jetValue (F : MetricBundle T V) : Function.Injective F.jetValue := by
  refine (injective_iff_map_eq_zero F.jetValue).2 fun J hJ => ?_
  have := T.countable_index
  have h0 : F.jetValue J =ᵐ[T.volume] 0 := by
    rw [hJ]
    exact Lp.coeFn_zero V 2 T.volume
  have h1 (k : T.Index) (i : Fin n) : ∀ᵐ x : T.piece k ∂frameVolume (T.gaugeFrame k),
      F.forms.read k (F.jetGradient J) x i = 0 := by
    have := T.sigmaCompactSpace_piece k
    have h2 : ∀ᵐ x : T.piece k ∂frameVolume (T.gaugeFrame k), F.read k (F.jetValue J) x = 0 :=
      (T.ae_gaugeFrame_iff k (p := fun x => F.read k (F.jetValue J) x = 0)).2
        (h0.mono fun x hx _ => by rw [read, hx, Pi.zero_apply, map_zero])
    have h3 := IsWeakFrameDeriv.congr (F.isWeakFrameDeriv_read J k i) h2 (ae_eq_refl _)
    filter_upwards [h3.ae_eq (isWeakFrameDeriv_zero _ i), h2] with x h4 h5
    rwa [h5, map_zero, sub_zero] at h4
  refine Subtype.ext (jetSpace_ext (h0.trans (Lp.coeFn_zero V 2 T.volume).symm) ?_)
  have h2 : ∀ᵐ x ∂T.volume, ∀ k, x ∈ T.source k → ∀ i, F.forms.read k (F.jetGradient J) x i = 0 :=
    ae_all_iff.2 fun k => (T.ae_gaugeFrame_iff k (p := fun x => ∀ i,
      F.forms.read k (F.jetGradient J) x i = 0)).1 (ae_all_iff.2 (h1 k))
  filter_upwards [h2, Lp.coeFn_zero (PiLp 2 fun _ : Fin n => V) 2 T.volume] with x h3 h4
  refine Eq.trans ?_ h4.symm
  exact (map_eq_zero_iff _ (F.forms.turn (T.index x) x).injective).1
    (PiLp.ext fun i => h3 _ (T.mem_source_index x) i)

end FurtherProofs.InstantonKnot.MetricBundle
