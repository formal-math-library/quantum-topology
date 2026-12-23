/-
Monopoles with limits at the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Gap

/-!
# Monopoles with limits

After a gauge transformation a monopole on a four-manifold with ends tends exponentially to
monopoles on the slices.  So its spinor has a gap: functions are bounded in `L²` by their gradients
and by their products with the spinor.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_hasPhaseGap_of_isAsymptotic`: the gap of
  fields with limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_hasPhaseGap_of_forall`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_hasPhaseGap`: the gap of solutions.
-/

open scoped ContDiff NNReal
open Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  [Finite κ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- **The spinor of a field with limits** has a gap if each component has an end and the spinors of
the limits are not zero. -/
theorem exists_hasPhaseGap_of_isAsymptotic [SigmaCompactSpace M]
    (hM : ∀ (t : ℝ) (U : Set M), IsClopen U → U.Nonempty → ∃ y ∈ U, t < W.time y)
    {w : M → PairSpace} {y : ∀ k, MonopoleFloer.Field (N k).Slice}
    (hy : ∀ k, MonopoleFloer.IsSmoothField (y k)) (hy0 : ∀ k, (y k).2 ≠ 0)
    (hw : IsAsymptotic W.toEnd w y) :
    ∃ C, HasPhaseGap T (fun x => (w x).snd) C := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B, hB⟩ := exists_norm_le_of_isAsymptotic (τ := W.time) W.isEndSystem hw.1 hy hw.2
  obtain ⟨δ, hδ, h⟩ := W.isEndSystem.exists_hasPhaseGap (C := C + 1 + (B ^ 2).toNNReal) hM
    (fun J => ((MetricBundle.trivial T ℝ).isEmbedded hC J).trans
      (mul_le_mul' (mod_cast le_self_add) le_rfl))
    (ℓ := fun k s => ‖(y k).2 s‖) (fun k => (hy k).2.continuous.norm)
    (fun k U hU hne => by
      obtain ⟨q, hq⟩ := Function.ne_iff.1 (hy0 k)
      exact ⟨q, hU.eq_univ hne ▸ mem_univ _, norm_ne_zero_iff.2 hq⟩)
  choose r η hη hr using hw.2
  choose R hR using fun k => (hr k).exists_norm_sub_le (hη k) hw.1 (hy k) hδ
  obtain ⟨R', hR'⟩ := Finite.exists_le R
  obtain ⟨D, hD⟩ := h R'
  refine ⟨D, hD _ (MetricBundle.isSmooth_prod.1 hw.1).2.stronglyMeasurable (fun q => ?_)
    fun k s hs q => ?_⟩
  · have h1 : ‖(w q).snd‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((WithLp.norm_snd_le _ (w q)).trans (hB q)) 2
    have h2 := C.coe_nonneg
    push_cast
    linarith [Real.le_coe_toNNReal (B ^ 2)]
  · have h1 : ‖((N k).pathEquiv (0, fun _ => y k) (s, q)).snd‖ = ‖(y k).2 q‖ := norm_toSpinor _ _ _
    rw [← h1]
    exact (abs_norm_sub_norm_le _ _).trans
      ((WithLp.norm_snd_le _ _).trans (hR k s ((hR' k).trans_lt hs) q))

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ}
  {z : Λ × (M → PairSpace)} {Φ : Type*} [Zero Φ] {c : Λ → (M → PairSpace) → Φ}
  (hN : ∀ k, (N k).IsRegular) (hP : P.HasEnds W.toEnd) (x : ∀ k, (N k).CriticalClass)
include hN hP

/-- **The spinor of a solution with limits** has a gap if each component has an end. -/
theorem exists_hasPhaseGap_of_forall [SigmaCompactSpace M]
    (hM : ∀ (t : ℝ) (U : Set M), IsClopen U → U.Nonempty → ∃ y ∈ U, t < W.time y)
    (hz : (P.problem c).IsSolution z) (hx : z.2 ∈ withLimits W.toEnd x) :
    ∃ C, HasPhaseGap T (fun y => (z.2 y).snd) C := by
  obtain ⟨w, hw, ⟨g, -, hg, rfl⟩, y, hy, hyw⟩ :=
    W.exists_isAsymptotic_of_mem_withLimits hN hP hz hx
  obtain ⟨C, hC⟩ := W.exists_hasPhaseGap_of_isAsymptotic hM (fun k => (hy k).isMonopole.smooth)
    (fun k => (hy k).isMonopole.spinor_ne_zero) hyw
  have h1 (q : M) : ‖(gauge T g z.2 q).snd‖ = ‖(z.2 q).snd‖ :=
    (norm_phase _ _).trans ((congrArg (_ * ·) (hg _)).trans (mul_one _))
  exact ⟨C, by simpa only [HasPhaseGap, h1] using hC⟩

/-- **The spinor of a solution with limits** has a gap. -/
theorem exists_hasPhaseGap [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty κ]
    (hz : (P.problem c).IsSolution z) (hx : z.2 ∈ withLimits W.toEnd x) :
    ∃ C, HasPhaseGap T (fun y => (z.2 y).snd) C := by
  refine W.exists_hasPhaseGap_of_forall hN hP x (fun t U hU hne => ?_) hz hx
  obtain ⟨k⟩ := ‹Nonempty κ›
  obtain ⟨q⟩ : Nonempty (N k).Slice := inferInstance
  have h1 : ε k * (ε k * (max t 0 + 1)) = max t 0 + 1 := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
  refine ⟨W.map k (ε k * (max t 0 + 1), q), hU.eq_univ hne ▸ mem_univ _, ?_⟩
  have h2 := W.isEndSystem.apply_map k (ε k * (max t 0 + 1), q)
    ((W.mem_source_map k _).2 (h1.symm ▸ by positivity))
  exact ((le_max_left t 0).trans_lt (lt_add_one _)).trans_eq (h1.symm.trans h2.symm)

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
