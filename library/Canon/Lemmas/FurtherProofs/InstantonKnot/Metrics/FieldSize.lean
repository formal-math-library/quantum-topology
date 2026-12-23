/-
Covariant derivatives of images of sections under smooth fields of linear maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OrderSize

/-!
# Sizes of images under fields of linear maps

Consider two metrics on a manifold whose frames are smooth in the same gauges, and a smooth field of
linear maps between bundles over the manifold with the one metric and with the other one.  On
compact sets the covariant derivatives of a section up to a given order bound those of its image.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.withFrame`: the manifold with another frame.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_withFrame_le`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The manifold with another frame, which is smooth in the same gauges. -/
abbrev MetricFrame.withFrame (T : MetricFrame I M n) (e : Fin n → (x : M) → TangentSpace I x)
    (he : ∀ k, IsLocalFrameOn I E ∞ (fun i x => ∑ j, T.turn k x i j • e j x) (T.source k)) :
    MetricFrame I M n :=
  { T with
    frame := e
    isLocalFrameOn := he }

variable [FiniteDimensional ℝ E] [T2Space M] {T : MetricFrame I M n}
  {e : Fin n → (x : M) → TangentSpace I x}
  {he : ∀ k, IsLocalFrameOn I E ∞ (fun i x => ∑ j, T.turn k x i j • e j x) (T.source k)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Images under smooth fields of linear maps**: on compact sets their covariant derivatives are
bounded by those of the section. -/
theorem MetricBundle.exists_orderSize_withFrame_le {F : MetricBundle T V}
    {F' : MetricBundle (T.withFrame e he) W} {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {K : Set M} (hK : IsCompact K)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ x ∈ K,
      F'.orderSize m (fun y => Y y (f y)) x ≤ C * F.orderSize m f x := by
  refine hK.induction_on (p := fun K => ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ x ∈ K,
      F'.orderSize m (fun y => Y y (f y)) x ≤ C * F.orderSize m f x)
    ⟨0, fun _ _ _ hx => hx.elim⟩ (fun s t h ⟨C, hC⟩ => ⟨C, fun f hf x hx => hC f hf x (h hx)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C + C', fun f hf x hx => ?_⟩) fun x _ => ?_
  · rw [ENNReal.coe_add, add_mul]
    exact hx.elim (fun h => (hC f hf x h).trans le_self_add)
      fun h => (hC' f hf x h).trans le_add_self
  set k := T.index x
  have : LocallyCompactSpace (T.piece k) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds (⟨x, T.mem_source_index x⟩ : T.piece k)
  -- the field in the gauge
  let Z (y : T.piece k) : V →L[ℝ] W :=
    (F'.turn k y).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y y ∘L
      (F.turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z := fun y => by
    refine contMDiffAt_clm_of_apply fun p => ?_
    obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq y.2 p
    refine (contMDiffAt_subtype_iff.2 ((hY u hu).contMDiffAt y.2)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with z hz
    rw [← hz]
    simp [Z, MetricBundle.read]
  have h1 := T.isLocalFrameOn_gaugeFrame k
  have h2 := (T.withFrame e he).isLocalFrameOn_gaugeFrame k
  obtain ⟨B, hB⟩ := F.exists_enorm_foldr_read_le hL m
  obtain ⟨C, hC⟩ := exists_enorm_foldr_field_le h1 hL m hZ
  obtain ⟨D, hD⟩ := exists_enorm_foldr_frame_le (V := W) h1 h2 hL m
  obtain ⟨P, hP⟩ := exists_orderSize_le_of_read (T := T.withFrame e he) (k := k) (L := L) F' hL m
  refine ⟨Subtype.val '' L, mem_nhdsWithin_of_mem_nhds
    ((T.isOpen_source _).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx),
      P * (D * (C * B)), ?_⟩
  rintro f hf _ ⟨y, hy, rfl⟩
  have hf' : ContMDiff I 𝓘(ℝ, V) ∞ fun y : T.piece k => F.read k f y :=
    fun y => contMDiffAt_subtype_iff.2 (hf.contMDiffAt y.2)
  have h3 := hD _ (hZ.clm_apply hf') y hy _ (hC _ hf' y hy _ (hB f hf y hy))
  have h4 (y : T.piece k) : Z y (F.read k f y) = F'.read k (fun y => Y y (f y)) y := by
    simp [Z, MetricBundle.read]
  simp only [h4] at h3
  refine (hP _ (hY f hf) y hy _ h3).trans_eq ?_
  push_cast
  ring

end FurtherProofs.InstantonKnot
