/-
Limits of sections which are given by functions in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupLimits

/-!
# Limits in a gauge

Functions on the domain of a gauge are sections of a metric bundle.  If the functions converge with
all derivatives along the frame of the gauge, so do the sections.

## Main results

* `FurtherProofs.MonopoleKnot.tendstoSmoothlyAt_ofPiece`: the comparison.
* `FurtherProofs.MonopoleKnot.exists_tendstoSmoothlyAt`: Cauchy sequences.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Functions which converge with all derivatives along the frame of a gauge give sections which
converge. -/
theorem tendstoSmoothlyAt_ofPiece (F : MetricBundle T V) {k : T.Index} {K : Set (T.piece k)}
    {x : T.piece k} (hx : K ∈ 𝓝 x) {u : ℕ → T.piece k → V} {g : T.piece k → V}
    (hu : ∀ m, ContMDiff I 𝓘(ℝ, V) ∞ (u m)) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (h : ∀ j, IsSupClose (T.gaugeFrame k) K j atTop u fun _ => g) :
    F.TendstoSmoothlyAt atTop (fun m => F.ofPiece k (u m)) (F.ofPiece k g) x := by
  obtain ⟨θ, -, hθK⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hx
  obtain ⟨O, hO1, hO, hxO⟩ := eventually_nhds_iff.1 θ.eventuallyEq_one
  have hOK : O ⊆ K := fun y hy => hθK (subset_tsupport _ (by simp [hO1 y hy]))
  have hs {f : T.piece k → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
      F.IsSmooth (F.ofPiece k fun y => θ y • f y) :=
    F.isSmooth_ofPiece (θ.contMDiff.smul hf) θ.hasCompactSupport.smul_right
  have hO' : IsOpen (Subtype.val '' O : Set M) :=
    (T.isOpen_source k).isOpenEmbedding_subtypeVal.isOpenMap O hO
  have heq (f : T.piece k → V) : EqOn (F.ofPiece k f) (F.ofPiece k fun y => θ y • f y)
      (Subtype.val '' O) := by
    rintro _ ⟨y, hy, rfl⟩
    simp [MetricBundle.ofPiece_apply, hO1 y hy]
  refine (((F.convergesSmoothly_iff hO' (fun i y _ => (hs (hu i)).isSmoothAt y) fun y _ =>
    (hs hg).isSmoothAt y).1 fun m K' hK' hK'c ε hε => ?_) x (mem_image_of_mem _ hxO)).congr
      (hO'.mem_nhds (mem_image_of_mem _ hxO)) (Eventually.of_forall fun i => heq (u i)) (heq g)
  have hL : IsCompact (Subtype.val ⁻¹' K' : Set (T.piece k)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK'c (hK'.trans (image_subset_range _ _))
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_of_read hL m
  have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (h m) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const hε] with i hi y hy
  obtain ⟨z, hz, rfl⟩ := hK' hy
  refine (hC _ ((hs (hu i)).sub (hs hg)) z hy _ fun l hl => ?_).trans hi
  have h2 : (fun y : T.piece k => F.read k (fun y => F.ofPiece k (fun y => θ y • u i y) y -
      F.ofPiece k (fun y => θ y • g y) y) y) = fun y => θ y • (u i - g) y := funext fun y => by
    simp [MetricBundle.read, MetricBundle.ofPiece_apply, smul_sub]
  rw [h2]
  refine (enorm_le_supSize (k := 0) (mem_singleton z)).trans ((supSize_foldr_le 0 l _).trans ?_)
  rw [zero_add, supSize_congr hO (singleton_subset_iff.2 hz) fun y hy => by
    rw [hO1 y hy, Pi.one_apply, one_smul]]
  exact (supSize_mono (singleton_subset_iff.2 (hOK hz))).trans (monotone_nat_of_le_succ
    (f := fun j => supSize (T.gaugeFrame k) K j (u i - g)) (fun _ => supSize_le_succ) hl)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

/-- **Functions in a gauge which are a Cauchy sequence**, in square mean with all derivatives on the
compact subsets of an open set, give sections which converge there. -/
theorem exists_tendstoSmoothlyAt (F : MetricBundle T V) (k : T.Index) {U : Set (T.piece k)}
    (hU : IsOpen U) {u : ℕ → T.piece k → V} (hu : ∀ m, ContMDiff I 𝓘(ℝ, V) ∞ (u m))
    (h : ∀ j, ∀ K ⊆ U, IsCompact K → Tendsto (fun p : ℕ × ℕ =>
      sobolevSize (T.gaugeFrame k) K j (u p.1 - u p.2)) atTop (𝓝 0)) :
    ∃ v : M → V, ∀ x ∈ U, F.TendstoSmoothlyAt atTop (fun m => F.ofPiece k (u m)) v x := by
  have he := T.isLocalFrameOn_gaugeFrame k
  have := Manifold.locallyCompact_of_finiteDimensional I (M := T.piece k)
  have := T.sigmaCompactSpace_piece k
  have := FiniteDimensional.complete ℝ V
  have h1 (j : ℕ) (K : Set (T.piece k)) (hKU : K ⊆ U) (hK : IsCompact K) :
      IsSupCauchy (T.gaugeFrame k) K j u := by
    obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
    exact isSupCauchy_of_sobolevSize he hu hK hKL (h _ L hLU hL)
  have h2 (x : T.piece k) (hx : x ∈ U) : ∃ K ∈ 𝓝 x, ∃ g : T.piece k → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧
      ∀ j, IsSupClose (T.gaugeFrame k) K j atTop u fun _ => g := by
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
    obtain ⟨g, hg, hlim⟩ := exists_limit_of_isSupCauchy he hu hU hK.isClosed hKU h1
    exact ⟨K, mem_interior_iff_mem_nhds.1 hxK, g, hg, fun j => hlim j K subset_rfl hK⟩
  refine ⟨F.ofPiece k fun x => limUnder atTop fun m => u m x, fun x hx => ?_⟩
  obtain ⟨K, hK, g, hg, hlim⟩ := h2 x hx
  refine (tendstoSmoothlyAt_ofPiece F hK hu hg hlim).congr
    ((T.isOpen_source k).isOpenEmbedding_subtypeVal.image_mem_nhds.2 hK)
      (Eventually.of_forall fun _ _ _ => rfl) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (F.ofPiece_apply _ y).trans ((congrArg _ ((hlim 0).tendsto_apply hy).limUnder_eq).trans
    (F.ofPiece_apply g y).symm)

end FurtherProofs.MonopoleKnot
