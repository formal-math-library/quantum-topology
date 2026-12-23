/-
Unique continuation on products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Levels

/-!
# Unique continuation on products

Let a part of a Riemannian manifold be the product of an interval and compact slices, such as a neck
or an end.  The equations of Dirac type which occur there have a part of order zero which need not
be local, but only depends on the restrictions to the slices, so that it commutes with functions of
the time.  A solution of class `L²_1` which vanishes on some slices vanishes on the product.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.ae_eq_zero_of_isProduct`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} [NeZero n] {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {t : M → ℝ}
  {N : Set M} {J : Set ℝ} {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V}
  [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

omit [NeZero n] [FiniteDimensional ℝ V] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] in
/-- Integrals of products with a function on a part of the manifold. -/
theorem MetricFrame.integral_norm_indicator (T : MetricFrame I M n) (hN : MeasurableSet N)
    {χ : M → ℝ} : ∫ x, ‖N.indicator χ x • f x‖ ^ 2 ∂T.volume =
      ∫ x in N, ‖χ x • f x‖ ^ 2 ∂T.volume := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := N) fun x hx => by
    simp [indicator_of_notMem hx]]
  exact setIntegral_congr_fun hN fun x hx => by simp only [indicator_of_mem hx]

/-- **Unique continuation on a product** for equations with terms on the slices: it is enough that
the principal part is bounded by the section in the mean, after multiplication by functions of the
time. -/
theorem MetricBundle.IsLocalJet.ae_eq_zero_of_isProduct (hfg : F.IsLocalJet f g)
    (h : T.IsProduct t N J) (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hC : ∀ K ⊆ J, IsCompact K → ∃ C : ℝ, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      ∫ x in N, ‖χ (t x) • ∑ i, γ i (g x i)‖ ^ 2 ∂T.volume ≤
        C * ∫ x in N, ‖χ (t x) • f x‖ ^ 2 ∂T.volume) {O : Set ℝ} (hO : IsOpen O)
    (hne : (J ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ N → t x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ N → f x = 0 := by
  refine hfg.ae_eq_zero_of_levels hF hγ h.isOpen h.contMDiffOn h.exists_ne_zero h.isOpen_times
    h.ordConnected h.mapsTo (fun K hKJ hK => ?_) hO hne h0
  obtain ⟨C, hC⟩ := hC K hKJ hK
  obtain ⟨L, hL, hKL, hLJ⟩ := exists_compact_between hK h.isOpen_times hKJ
  obtain ⟨η, hη1, hη0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ)
    (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hηL : tsupport η ⊆ L := closure_minimal (Function.support_subset_iff'.2 hη0) hL.isClosed
  obtain ⟨h1, h2, h3⟩ := h.contMDiff_indicator η.contMDiff.contDiff
    (hL.of_isClosed_subset (isClosed_tsupport _) hηL) (hηL.trans hLJ)
  refine ⟨_, C, h1, h2, h3.trans inter_subset_left, .of_forall fun x hx hx' _ => ?_,
    fun χ hχ hχK => ?_⟩
  · filter_upwards [h.isOpen.mem_nhds hx, (h.contMDiffOn.continuousOn.continuousAt
      (h.isOpen.mem_nhds hx)).eventually (hη1.filter_mono (nhds_le_nhdsSet hx'))] with y hy hy'
    rw [indicator_of_mem hy, hy']
  · have h4 (x : M) : N.indicator (fun x => η (t x)) x * χ (t x) =
        N.indicator (fun x => χ (t x)) x := by
      by_cases hxN : x ∈ N
      · rw [indicator_of_mem hxN, indicator_of_mem hxN]
        by_cases hx : t x ∈ K
        · rw [(hη1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχK h), mul_zero]
      · rw [indicator_of_notMem hxN, indicator_of_notMem hxN, zero_mul]
    simp only [h4, T.integral_norm_indicator h.isOpen.measurableSet]
    exact hC χ hχ hχK

end FurtherProofs.InstantonKnot
