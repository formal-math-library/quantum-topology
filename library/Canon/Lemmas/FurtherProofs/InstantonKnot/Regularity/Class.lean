/-
Sobolev classes of sections of metric bundles on compact sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LocalGain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Reading

/-!
# Sobolev classes of sections

A section of a metric bundle is of class `L²_m` on compact sets if it is so in every gauge, where it
is a function on a framed manifold.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.MemLoc F m f`: the section `f` is of class `L²_m` on
  compact sets.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmooth_of_forall_memLoc`: a section of every
  class is almost everywhere equal to a smooth one.
* `FurtherProofs.InstantonKnot.IsParallelPairing.memLoc`: products in dimension four.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (memLocFrameL2Sobolev_of_le memLocFrameL2Sobolev_bilin)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {f g : M → V}
  {m : ℕ}

namespace MetricBundle

/-- The section `f` is of Sobolev class `L²_m` on compact sets. -/
def MemLoc (F : MetricBundle T V) (m : ℕ) (f : M → V) : Prop :=
  ∀ k, MemLocFrameL2Sobolev (T.isLocalFrameOn_gaugeFrame k) m fun x : T.piece k => F.read k f x

namespace MemLoc

/-- The classes decrease with the order. -/
theorem of_le {l : ℕ} (h : F.MemLoc m f) (hlm : l ≤ m) : F.MemLoc l f :=
  fun k => memLocFrameL2Sobolev_of_le (h k) hlm

/-- Sums. -/
theorem add (h : F.MemLoc m f) (h' : F.MemLoc m g) : F.MemLoc m fun x => f x + g x := fun k => by
  simpa only [read, map_add] using (h k).add (h' k)

/-- Multiples. -/
theorem const_smul (h : F.MemLoc m f) (c : ℝ) : F.MemLoc m fun x => c • f x := fun k => by
  simpa only [read, map_smul] using (h k).const_smul c

/-- Differences. -/
theorem sub (h : F.MemLoc m f) (h' : F.MemLoc m g) : F.MemLoc m fun x => f x - g x := fun k => by
  simpa only [read, map_sub] using (h k).sub (h' k)

/-- The classes only depend on the section up to equality almost everywhere. -/
theorem congr_ae [SigmaCompactSpace M] (h : F.MemLoc m f) (hfg : f =ᵐ[T.volume] g) :
    F.MemLoc m g := fun k => (h k).congr_ae <| (T.ae_gaugeFrame_iff k
      (p := fun x => F.read k f x = F.read k g x)).2 (hfg.mono fun _ hx _ => congrArg _ hx)

end MemLoc

/-- Sections which are smooth on an open set and equal almost everywhere agree there. -/
theorem eqOn_of_ae_eq {O : Set M} (hO : IsOpen O) (hf : ∀ x ∈ O, F.IsSmoothAt f x)
    (hg : ∀ x ∈ O, F.IsSmoothAt g x) (h : ∀ᵐ x ∂T.volume, x ∈ O → f x = g x) : EqOn f g O := by
  intro x hx
  set k := T.index x
  have hO' : IsOpen (O ∩ T.source k) := hO.inter (T.isOpen_source k)
  refine (F.turn k x).injective (Measure.eqOn_open_of_ae_eq (μ := T.volume)
    (f := F.read k f) (g := F.read k g) ?_ hO' (fun y hy => ?_) (fun y hy => ?_)
      ⟨hx, T.mem_source_index x⟩)
  · refine (ae_restrict_iff' hO'.measurableSet).2 (h.mono fun y hy hyO => ?_)
    exact congrArg (F.turn k y) (hy hyO.1)
  · exact ((isSmoothAt_iff hy.2).1 (hf y hy.1)).continuousAt.continuousWithinAt
  · exact ((isSmoothAt_iff hy.2).1 (hg y hy.1)).continuousAt.continuousWithinAt

/-- **Gluing** of sections which are defined almost everywhere. -/
theorem exists_isSmooth_of_forall_exists (h : ∀ k, ∃ s : M → V,
      (∀ x ∈ T.source k, F.IsSmoothAt s x) ∧ ∀ᵐ x ∂T.volume, x ∈ T.source k → f x = s x) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w := by
  have := T.countable_index
  choose s hs hfs using h
  have key (k l : T.Index) : EqOn (s k) (s l) (T.source k ∩ T.source l) :=
    eqOn_of_ae_eq ((T.isOpen_source k).inter (T.isOpen_source l)) (fun x hx => hs k x hx.1)
      (fun x hx => hs l x hx.2) (by
        filter_upwards [hfs k, hfs l] with x hk hl hx
        rw [← hk hx.1, hl hx.2])
  refine ⟨fun x => s (T.index x) x, isSmooth_iff.2 fun x =>
    (hs _ x (T.mem_source_index x)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(T.isOpen_source (T.index x)).mem_nhds (T.mem_source_index x)] with y hy
    exact key _ _ ⟨T.mem_source_index y, hy⟩
  · filter_upwards [ae_all_iff.2 hfs] with x hx
    exact hx _ (T.mem_source_index x)

variable [T2Space M] [SigmaCompactSpace M]

/-- Smooth sections are of every class. -/
theorem IsSmooth.memLoc (hf : F.IsSmooth f) (m : ℕ) : F.MemLoc m f := fun k =>
  have := T.sigmaCompactSpace_piece k
  memLocFrameL2Sobolev_of_contMDiff _ m
    ((hf k).comp_contMDiff contMDiff_subtype_val fun x => x.2)

/-- **Smoothness.**  A section of every class is almost everywhere equal to a smooth one. -/
theorem exists_isSmooth_of_forall_memLoc (h : ∀ m, F.MemLoc m f) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w := by
  refine exists_isSmooth_of_forall_exists fun k => ?_
  have := T.sigmaCompactSpace_piece k
  obtain ⟨v, hv, hfv⟩ := exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev
    (T.isLocalFrameOn_gaugeFrame k) fun m => h m k
  have h1 : (fun x : T.piece k => F.read k (F.ofPiece k v) x) = v := funext (F.read_ofPiece v)
  refine ⟨F.ofPiece k v, fun x hx => (isSmoothAt_iff hx).2 ?_, (T.ae_gaugeFrame_iff k).1 ?_⟩
  · refine (contMDiffAt_subtype_iff (U := T.piece k) (x := ⟨x, hx⟩)).1 ?_
    rw [h1]
    exact hv _
  · filter_upwards [hfv] with x hx
    exact (F.turn k x).injective (hx.trans (F.read_ofPiece v x).symm)

/-- Sections of local class `L²_1`. -/
theorem IsLocalJet.memLoc {a : M → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f a) :
    F.MemLoc 1 f := fun k _ hθ hθc =>
  have h1 := (h.read k).cut hθ hθc
  ⟨h1.1, _, fun i => ⟨h1.2.2 i, h1.2.1 i⟩⟩

end MetricBundle

/-- Images under parallel linear maps. -/
theorem IsParallel.memLoc {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (h : F.MemLoc m f) :
    F'.MemLoc m fun x => L (f x) := fun k =>
  ((h k).clm_comp L.toContinuousLinearMap).congr_ae (ae_of_all _ fun x => (hL.turn x.2 _).symm)

variable [T2Space M] [SigmaCompactSpace M]

/-- **Products in dimension four.** -/
theorem IsParallelPairing.memLoc {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (hE : finrank ℝ E = 4) {f' : M → V'} (h : F.MemLoc (m + 1) f) (h' : F'.MemLoc (m + 1) f') :
    F''.MemLoc m fun x => B (f x) (f' x) := fun k =>
  have := T.sigmaCompactSpace_piece k
  (memLocFrameL2Sobolev_bilin hE B.toContinuousBilinearMap (h k) (h' k)).congr_ae
    (ae_of_all _ fun x => (hB.turn x.2 _ _).symm)

/-- Products with smooth sections. -/
theorem IsParallelPairing.memLoc_of_isSmooth {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    (hB : IsParallelPairing F F' F'' B) {f' : M → V'} (hf : F.IsSmooth f) (h' : F'.MemLoc m f') :
    F''.MemLoc m fun x => B (f x) (f' x) := fun k =>
  have := T.sigmaCompactSpace_piece k
  ((h' k).clm_field (B.toContinuousBilinearMap.contDiff.comp_contMDiff
    ((hf k).comp_contMDiff contMDiff_subtype_val fun x => x.2))).congr_ae
      (ae_of_all _ fun x => (hB.turn x.2 _ _).symm)

end FurtherProofs.InstantonKnot
