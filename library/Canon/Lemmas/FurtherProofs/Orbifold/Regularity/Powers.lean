/-
Covariant derivatives of middle order over orbifolds in higher Lebesgue spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Powers
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SupBound

/-!
# Derivatives of middle order

In dimension four the covariant derivatives of order `i` of a section are bounded on a compact set
in `L^(2 m / i)` by the derivatives up to the order `m` in `L²` on a neighbourhood.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_eLpNorm_orderSize_le`.
* `FurtherProofs.Orbifold.MetricBundle.exists_eLpNorm_orderSize_le_four`: the derivatives of order
  `i` in `L⁴` are bounded by those up to the order `i + 1` in `L²`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K K' : Set X} {i m : ℕ} {p : ℝ≥0∞}

omit [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] in
/-- A bound for the sections with support in a compact set is a bound in its interior. -/
private theorem exists_eLpNorm_cover_le (F : MetricBundle T V) {L L' : Set (Cover I X)}
    (hL : IsCompact L) (hL' : IsCompact L') (hLL : L ⊆ interior L') (h : ∃ D : ℝ≥0, ∀ f,
      F.cover.IsSmooth f → tsupport f ⊆ L' → eLpNorm (F.cover.orderSize i f) p T.cover.volume ≤
        D * eLpNorm (F.cover.orderSize m f) 2 T.cover.volume) : ∃ D : ℝ≥0, ∀ f, F.cover.IsSmooth f →
      eLpNorm (F.cover.orderSize i f) p (T.cover.volume.restrict L) ≤
        D * eLpNorm (F.cover.orderSize m f) 2 (T.cover.volume.restrict L') := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := Cover I X) I
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hL.isClosed hLL
  have hs (f : Cover I X → V) : tsupport (fun x => χ x • f x) ⊆ L' :=
    closure_minimal (fun x hx => by_contra fun h => hx (by simp [hχ0 x h])) hL'.isClosed
  obtain ⟨C, hC⟩ := InstantonKnot.MetricBundle.exists_orderSize_field_le (F := F.cover)
    (F' := F.cover) (Y := fun x => χ x • ContinuousLinearMap.id ℝ V)
    (fun u hu => hu.smul χ.contMDiff) hL' m
  obtain ⟨D, hD⟩ := h
  refine ⟨D * C, fun f hf => ?_⟩
  have h1 : EqOn (F.cover.orderSize i f) (F.cover.orderSize i fun x => χ x • f x) L := fun _ hx =>
    InstantonKnot.MetricBundle.orderSize_congr_of_eventuallyEq i <|
      (hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [hy]
  rw [eLpNorm_congr_ae ((ae_restrict_iff' hL.measurableSet).2 (ae_of_all _ h1)), ENNReal.coe_mul,
    mul_assoc]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((hD _ (hf.smul χ.contMDiff) (hs f)).trans (mul_le_mul' le_rfl ?_))
  rw [← eLpNorm_restrict_eq_of_support_subset (s := L') fun x hx => by_contra fun h => hx
    (InstantonKnot.MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h' => h (hs f h'))]
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C) ?_ 2
  exact (ae_restrict_iff' hL'.measurableSet).2 (ae_of_all _ fun x hx => hC f hf x hx)

/-- Bounds for the sections with support in a compact set of the manifold are bounds near the
compact sets of the orbifold. -/
private theorem exists_eLpNorm_le_of_cover (F : MetricBundle T V) (hK : IsCompact K)
    (hKK : K ⊆ interior K') (h : ∀ L : Set (Cover I X), IsCompact L → ∃ D : ℝ≥0, ∀ f,
      F.cover.IsSmooth f → tsupport f ⊆ L → eLpNorm (F.cover.orderSize i f) p T.cover.volume ≤
        D * eLpNorm (F.cover.orderSize m f) 2 T.cover.volume) : ∃ D : ℝ≥0, ∀ f, F.IsSmooth f →
      eLpNorm (F.orderSize i f) p (T.volume.restrict K) ≤
        D * eLpNorm (F.orderSize m f) 2 (T.volume.restrict K') := by
  obtain ⟨L, L', hL, hL', hLL, -, -, h1, C, hC1, hC⟩ := T.exists_compact_pair hK hKK
  obtain ⟨D, hD⟩ := exists_eLpNorm_cover_le F hL hL' hLL (h L' hL')
  refine ⟨D * C, fun f hf => (hf.eLpNorm_orderSize_le h1).trans ((hD _ hf).trans ?_)⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl (hf.eLpNorm_orderSize_comp_proj_le hC1 hC one_le_two)

/-- **Derivatives of middle order** on compact sets. -/
theorem exists_eLpNorm_orderSize_le (hE : finrank ℝ E = 4) (F : MetricBundle T V)
    (hK : IsCompact K) (hKK : K ⊆ interior K') (hi : 1 ≤ i) (him : i ≤ m) : ∃ D : ℝ≥0, ∀ f,
      F.IsSmooth f → eLpNorm (F.orderSize i f) (2 * ENNReal.ofReal (m / i)) (T.volume.restrict K) ≤
        D * eLpNorm (F.orderSize m f) 2 (T.volume.restrict K') :=
  exists_eLpNorm_le_of_cover F hK hKK fun _ hL => F.cover.exists_eLpNorm_orderSize_le hE hL hi him

/-- **The inequality of Sobolev** from `L²` to `L⁴` on compact sets. -/
theorem exists_eLpNorm_orderSize_le_four (hE : finrank ℝ E = 4) (F : MetricBundle T V)
    (hK : IsCompact K) (hKK : K ⊆ interior K') (i : ℕ) : ∃ D : ℝ≥0, ∀ f, F.IsSmooth f →
      eLpNorm (F.orderSize i f) 4 (T.volume.restrict K) ≤
        D * eLpNorm (F.orderSize (i + 1) f) 2 (T.volume.restrict K') :=
  exists_eLpNorm_le_of_cover F hK hKK fun _ hL => F.cover.exists_eLpNorm_orderSize_le_four hE hL i

end FurtherProofs.Orbifold.MetricBundle
