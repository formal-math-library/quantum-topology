/-
Sharp sup bounds for sections of metric bundles by their covariant derivatives in square mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevBound

/-!
# Sup bounds by half of the derivatives

Let the dimension be less than `2 k`.  On a compact set in the interior of `K'` the covariant
derivatives of a section up to the order `m` are bounded by those up to the order `m + k`, in `L²`
over `K'`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le_eLpNorm_of_lt`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module
open FurtherProofs.MonopoleKnot (exists_enorm_le_sobolevSize_of_lt sobolevSize sobolevSize_succ)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- A bound of all derivatives along a frame is one of the norm with derivatives. -/
private theorem sobolevSize_le_of_foldr {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x}
    {K : Set M} (hK : MeasurableSet K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : M → ℝ≥0∞} (m : ℕ) {f : M → V}
    (h : ∀ l : List (Fin n), l.length ≤ m → ∀ x ∈ K, ‖l.foldr (frameDeriv e) f x‖ₑ ≤ g x) :
    sobolevSize e K m f ≤ (1 + n) ^ m * eLpNorm g 2 ((frameVolume e).restrict K) := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    exact eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK fun x hx => h [] le_rfl x hx)
  | succ m ih =>
    rw [sobolevSize_succ, pow_succ', mul_assoc, add_mul, one_mul]
    refine add_le_add (ih fun l hl => h l (hl.trans m.le_succ)) ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ih (f := frameDeriv e i f)
      fun l hl x hx => ?_).trans (by simp)
    simpa using h (l ++ [i]) (by simpa using hl) x hx

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {K K' : Set M}

/-- **Sup bounds by half of the derivatives** for sections. -/
theorem MetricBundle.exists_orderSize_le_eLpNorm_of_lt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (hK : IsCompact K)
    (hKK : K ⊆ interior K') {k : ℕ} (hk : finrank ℝ E < 2 * k) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F.orderSize m u x ≤ C * eLpNorm (F.orderSize (m + k) u) 2 (T.volume.restrict K') := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  induction m generalizing V with
  | zero =>
    simp only [zero_add, orderSize_zero]
    refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ S, ‖u x‖ₑ ≤
        C * eLpNorm (F.orderSize k u) 2 (T.volume.restrict K')) ⟨0, by simp⟩
      (fun S S' hSS ⟨C, hC⟩ => ⟨C, fun u hu x hx => hC u hu x (hSS hx)⟩)
      (fun S S' ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D, fun u hu x hx => ?_⟩) fun x₀ hx₀ => ?_
    · rw [ENNReal.coe_add, add_mul]
      exact hx.elim (fun hx => (hC u hu x hx).trans le_self_add)
        fun hx => (hD u hu x hx).trans le_add_self
    obtain ⟨j, hj⟩ := T.exists_mem_source x₀
    have he := T.isLocalFrameOn_gaugeFrame j
    obtain ⟨L, hL, hLK, hLc⟩ := local_compact_nhds ((isOpen_interior.inter
      (T.isOpen_source j)).mem_nhds ⟨hKK hx₀, hj⟩)
    obtain ⟨L', hL', hLL, hLc'⟩ := local_compact_nhds (interior_mem_nhds.2 hL)
    have hcomp {S : Set M} (hS : IsCompact S) (h : S ⊆ T.source j) :
        IsCompact (Subtype.val ⁻¹' S : Set (T.piece j)) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hS (by rwa [Subtype.range_coe])
    have hLs : L ⊆ T.source j := hLK.trans inter_subset_right
    have hc := hcomp hLc hLs
    obtain ⟨C, hC⟩ := exists_enorm_le_sobolevSize_of_lt (V := V) he
      (hcomp hLc' ((hLL.trans interior_subset).trans hLs))
      ((preimage_mono hLL).trans (preimage_interior_subset_interior_preimage
        (continuous_subtype_val (p := (· ∈ T.piece j))))) hk
    obtain ⟨D, hD⟩ := exists_enorm_foldr_read_le F hc k
    refine ⟨L', mem_nhdsWithin_of_mem_nhds hL', C * ((1 + n) ^ k * D), fun u hu x hx => ?_⟩
    have hr : ContMDiff I 𝓘(ℝ, V) ∞ fun y : T.piece j => F.read j u y := fun y =>
      contMDiffAt_subtype_iff.2 (hu.contMDiffAt y.2)
    have hxj : x ∈ T.source j := hLs (interior_subset (hLL hx))
    refine ((F.turn j x).enorm_map (u x)).symm.trans_le ((hC _ hr ⟨x, hxj⟩ hx).trans ?_)
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ((sobolevSize_le_of_foldr hc.measurableSet _ fun l hl y hy =>
      hD u hu y hy l hl).trans ?_)
    push_cast
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := D)
      (g := fun y : T.piece j => F.orderSize k u y) (ae_of_all _ fun y => ?_) 2).trans
        (mul_le_mul' le_rfl ?_))
    · exact le_rfl
    · refine ((T.measurableEmbedding_val j).eLpNorm_map_measure
        (g := F.orderSize k u)).symm.trans_le ?_
      rw [← (T.measurableEmbedding_val j).restrict_map, T.map_frameVolume_gaugeFrame,
        Measure.restrict_restrict hLc.measurableSet]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono (inter_subset_left.trans
        (hLK.trans (inter_subset_left.trans interior_subset))) le_rfl)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih F
    obtain ⟨D, hD⟩ := ih F.forms
    refine ⟨C + D, fun u hu x hx => ?_⟩
    rw [orderSize_succ, ENNReal.coe_add, add_mul]
    refine add_le_add ?_ ?_
    · refine (F.enorm_le_orderSize m u x).trans ((hC u hu x hx).trans (mul_le_mul' le_rfl ?_))
      exact eLpNorm_mono_enorm fun y => orderSize_le_orderSize (by omega)
    · refine (hD _ (isSmooth_gradient hu) x hx).trans (mul_le_mul' le_rfl ?_)
      refine eLpNorm_mono_enorm fun y => ?_
      rw [show m + 1 + k = m + k + 1 by omega]
      exact le_add_self

end FurtherProofs.InstantonKnot
