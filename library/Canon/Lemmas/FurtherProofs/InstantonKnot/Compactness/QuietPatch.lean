/-
Families of connections which are close to models on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Patches
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds

/-!
# Patches on the ends

A family of connections which are close to one of finitely many models on the ends has a patch there
along an ultrafilter.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isPatch_of_isQuiet`: the patch.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {A : κ → M → FormSpace} {𝓑 : Set (M → FormSpace)}

/-- **Patches on quiet ends.** -/
theorem exists_isPatch_of_isQuiet {l : Ultrafilter κ} (hA : ∀ n, F.IsConnection (A n))
    (h𝓑 : 𝓑.Finite) (h𝓑c : ∀ B ∈ 𝓑, F.IsConnection B) (h𝓑b : ∀ B ∈ 𝓑, ∃ K : ℝ, ∀ x, ‖B x‖ ≤ K)
    {U : Set M} (hU : IsOpen U) {δ : ℝ≥0} (h : ∀ᶠ n in l, F.IsQuiet 𝓑 (A n) U δ) :
    ∃ u, F.IsPatch l A u U ∅ (2 * δ) := by
  classical
  set r : (M → FormSpace) → κ → (M → ℍ[ℝ]) → Prop := fun B n w =>
    (∀ x ∈ U, F.IsSmoothAt w x ∧ ‖w x‖ = 1 ∧ ‖F.gaugeTransform w (A n) x - B x‖ ≤ δ) ∧
      ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm (fun x => F.gaugeTransform w (A n) x - B x) p (T.volume.restrict U) ≤ δ with hr
  -- one model for most members of the family
  obtain ⟨B, hB, hBn⟩ : ∃ B ∈ 𝓑, ∀ᶠ n in l, ∃ w, r B n w := by
    refine (Ultrafilter.finite_biUnion_mem_iff h𝓑).1 ?_
    filter_upwards [h] with n ⟨B, hB, h1⟩
    exact mem_iUnion₂.2 ⟨B, hB, h1⟩
  obtain ⟨K, hK⟩ := h𝓑b B hB
  have hex (n : κ) : ∃ w, (∃ w, r B n w) → r B n w := by
    by_cases h : ∃ w, r B n w
    exacts [h.imp fun w hw _ => hw, ⟨1, fun h' => absurd h' h⟩]
  choose u hu using hex
  replace hBn : ∀ᶠ n in l, r B n (u n) := hBn.mono hu
  have hle (m n : κ) (x : M) : ‖F.gaugeTransform (u m) (A m) x - F.gaugeTransform (u n) (A n) x‖ ≤
      ‖F.gaugeTransform (u m) (A m) x - B x‖ + ‖F.gaugeTransform (u n) (A n) x - B x‖ := by
    rw [← sub_sub_sub_cancel_right _ _ (B x)]
    exact norm_sub_le _ _
  have hle' (m : κ) (hm : r B m (u m)) (n : κ) (hn : r B n (u n)) (x : M) (hx : x ∈ U) :
      ‖F.gaugeTransform (u m) (A m) x - F.gaugeTransform (u n) (A n) x‖ ≤ 2 * δ :=
    (hle m n x).trans ((add_le_add (hm.1 x hx).2.2 (hn.1 x hx).2.2).trans_eq (two_mul _).symm)
  refine ⟨u, hU, hBn.mono fun n hn x hx => ⟨(hn.1 x hx).1, (hn.1 x hx).2.1⟩, fun x hx => ?_,
    ⟨_, hBn, fun m hm n hn p hp => ?_⟩, ⟨_, hBn, fun m hm n hn D _ hDU => ⟨2 * δ, fun x hx =>
      hle' m hm n hn x (hDU hx)⟩⟩, ∅, isCompact_empty, _, hBn, fun m hm n hn x hx => ?_⟩
  · obtain ⟨V, hxV, hV, hVt⟩ := T.volume.exists_isOpen_measure_lt_top x
    refine ⟨U ∩ V, inter_mem (hU.mem_nhds hx.1) (hV.mem_nhds hxV),
      T.volume.restrict (U ∩ V) univ ^ (5 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (δ + K), ?_, ?_⟩
    · refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) ?_) ENNReal.ofReal_ne_top
      rw [Measure.restrict_apply_univ]
      exact ((measure_mono inter_subset_right).trans_lt hVt).ne
    · filter_upwards [hBn] with n hn
      refine ⟨fun y hy => ⟨(hn.1 y hy.1).1, (hn.1 y hy.1).2.1⟩, eLpNorm_le_of_ae_bound
        (ae_restrict_of_forall_mem (hU.inter hV).measurableSet fun y hy => ?_)⟩
      have h1 := norm_add_le_of_le (hn.1 y hy.1).2.2 (hK y)
      rwa [sub_add_cancel] at h1
  · have hm' (n : κ) (hn : r B n (u n)) : AEStronglyMeasurable
        (fun x => ‖F.gaugeTransform (u n) (A n) x - B x‖) (T.volume.restrict U) :=
      ContinuousOn.aestronglyMeasurable (fun x hx => (MetricBundle.continuousAt_norm_sub
        ((hA n).isSmoothAt_gaugeTransform (eventually_of_mem (hU.mem_nhds hx)
          fun y hy => ⟨(hn.1 y hy).1, (hn.1 y hy).2.1⟩)).1
        ((h𝓑c B hB).1.isSmoothAt x)).continuousWithinAt) hU.measurableSet
    refine (eLpNorm_mono fun x => (hle m n x).trans (le_abs_self _)).trans
      ((eLpNorm_add_le (hm' m hm) (hm' n hn) ?_).trans ?_)
    · rcases hp with rfl | rfl <;> norm_num
    · rw [eLpNorm_norm, eLpNorm_norm, two_mul]
      exact add_le_add (hm.2 p hp) (hn.2 p hp)
  · rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hle' m hm n hn x hx.1)).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

end FurtherProofs.InstantonKnot.QuaternionBundle
