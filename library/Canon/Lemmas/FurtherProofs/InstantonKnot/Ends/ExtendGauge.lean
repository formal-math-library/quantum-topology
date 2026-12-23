/-
Gauge transformations with given values at all ends of a four-manifold but one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.MoveZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge

/-!
# Gauge transformations with given values at the ends

Gauge transformations of the slices of the ends of a connected four-manifold need not extend to the
manifold.  But they do if the value at one end is left open.  For they are a section far out, which
extends to a section with finitely many zeros; the zeros are moved into the end where the value is
open, and are forgotten there when the time is held before they come.

## Main results

* `FurtherProofs.InstantonKnot.exists_mem_gaugeGroup_held`: a gauge transformation is held.
* `FurtherProofs.InstantonKnot.exists_mem_gaugeGroup_map_eq_update`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_mem_gaugeGroup`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Time

/-- A change of the time which is the identity up to the time `1` and ends at the time `c`. -/
private def heldTime (c t : ℝ) : ℝ := t + (c - t) * Real.smoothTransition (t - 1)

private theorem contDiff_heldTime (c : ℝ) : ContDiff ℝ ∞ (heldTime c) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

private theorem heldTime_of_le {c t : ℝ} (h : t ≤ 1) : heldTime c t = t := by
  rw [heldTime, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private theorem heldTime_of_ge {c t : ℝ} (h : 2 ≤ t) : heldTime c t = c := by
  rw [heldTime, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

private theorem heldTime_mem {c t : ℝ} (hc : 2 ≤ c) (h : 0 < t) : heldTime c t ∈ Ioc 0 c := by
  rcases le_or_gt 2 t with h1 | h1
  · rw [heldTime_of_ge h1]
    exact ⟨by linarith, le_rfl⟩
  · have h2 : 0 ≤ c - t := by linarith
    have h3 := mul_le_of_le_one_right h2 (Real.smoothTransition.le_one (t - 1))
    exact ⟨add_pos_of_pos_of_nonneg h (mul_nonneg h2 (Real.smoothTransition.nonneg _)), by
      rw [heldTime]
      linarith⟩

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*}

/-- **Gauge transformations which are held at the ends.**  A gauge transformation `w` which is
defined up to the times `c k` of the ends is changed on the ends so that it keeps its values at
these times. -/
theorem exists_mem_gaugeGroup_held {τ : M → ℝ} {Φ : κ → F.End J}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) {c : κ → ℝ} (hc : ∀ k, 2 ≤ c k) {w : M → ℍ[ℝ]}
    (hw : ∀ x, (∀ k, x ∈ (Φ k).toEnd.map.target → τ x ≤ c k) → F.IsSmoothAt w x ∧ ‖w x‖ = 1) :
    ∃ u ∈ F.gaugeGroup, ∀ k,
      (fun y => w ((Φ k).toEnd.map ((Φ k).toEnd.sign * c k, y))) ∈ (Φ k).bundle.gaugeGroup ∧
        ∀ t y, 2 ≤ (Φ k).toEnd.sign * t →
          u ((Φ k).toEnd.map (t, y)) = w ((Φ k).toEnd.map ((Φ k).toEnd.sign * c k, y)) := by
  have hτ := h.contMDiff.continuous
  have hsq (k : κ) (s : ℝ) : (Φ k).toEnd.sign * ((Φ k).toEnd.sign * s) = s := by
    rw [← mul_assoc, (Φ k).toEnd.sign_mul_self, one_mul]
  have hmem {k : κ} {s : ℝ} (hs : 0 < s) (y : (Φ k).toEnd.Slice) :
      ((Φ k).toEnd.sign * s, y) ∈ (Φ k).toEnd.map.source :=
    ((Φ k).toEnd.mem_source_map _).2 (by rwa [hsq])
  have hwk {k : κ} {s : ℝ} (hs : s ∈ Ioc 0 (c k)) (y : (Φ k).toEnd.Slice) :
      (Φ k).bundle.toMetricBundle.cylinder.IsSmoothAt (w ∘ (Φ k).toEnd.map)
        ((Φ k).toEnd.sign * s, y) ∧ ‖w ((Φ k).toEnd.map ((Φ k).toEnd.sign * s, y))‖ = 1 := by
    have h1 := hw ((Φ k).toEnd.map ((Φ k).toEnd.sign * s, y)) fun l hl => by
      obtain rfl : l = k := by_contra fun hlk =>
        disjoint_left.1 (h.disjoint hlk) hl ((Φ k).toEnd.map.map_source (hmem hs.1 y))
      rw [h.apply_map l _ (hmem hs.1 y), hsq]
      exact hs.2
    exact ⟨((Φ k).isIdentification.isSmoothAt_comp_iff (hmem hs.1 y)).2 h1.1, h1.2⟩
  set f : ∀ k, ℝ × (Φ k).toEnd.Slice → ℍ[ℝ] := fun k p =>
    w ((Φ k).toEnd.map ((Φ k).toEnd.sign * heldTime (c k) ((Φ k).toEnd.sign * p.1), p.2))
  have hf (k : κ) (p) (hp : p ∈ (Φ k).toEnd.map.source) :
      (Φ k).bundle.cylinder.IsSmoothAt (f k) p ∧ ‖f k p‖ = 1 := by
    have h1 := hwk (heldTime_mem (hc k) (((Φ k).toEnd.mem_source_map p).1 hp)) p.2
    exact ⟨MetricBundle.IsSmoothAt.comp_time (F := (Φ k).bundle.toMetricBundle)
      (f := w ∘ (Φ k).toEnd.map)
      (ρ := fun t => (Φ k).toEnd.sign * heldTime (c k) ((Φ k).toEnd.sign * t)) h1.1
        (contDiff_const.mul ((contDiff_heldTime _).comp (contDiff_const.mul contDiff_id))), h1.2⟩
  obtain ⟨u₀, hu₀⟩ := h.exists_map_eq_apply f
  set u : M → ℍ[ℝ] := fun x => if τ x < 1 then w x else u₀ x
  have hu (k : κ) (p) (hp : p ∈ (Φ k).toEnd.map.source) : u ((Φ k).toEnd.map p) = f k p := by
    show (if τ _ < 1 then w _ else u₀ _) = _
    split_ifs with h1
    · rw [h.apply_map k p hp] at h1
      show _ = w ((Φ k).toEnd.map ((Φ k).toEnd.sign * heldTime (c k) ((Φ k).toEnd.sign * p.1), p.2))
      rw [heldTime_of_le h1.le, hsq]
    · exact hu₀ k p hp
  have hu' (x : M) : F.IsSmoothAt u x ∧ ‖u x‖ = 1 := by
    rcases lt_or_ge (τ x) 1 with hx | hx
    · have h1 := hw x fun k _ => by linarith [hc k]
      refine ⟨h1.1.congr_of_eventuallyEq ?_, (congrArg _ (if_pos hx)).trans h1.2⟩
      filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds hx] with y hy using if_pos hy
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (one_pos.trans_le hx)
      refine ⟨((Φ k).isIdentification.isSmoothAt_comp_iff hp).1
        ((hf k p hp).1.congr_of_eventuallyEq ?_), (congrArg _ (hu k p hp)).trans (hf k p hp).2⟩
      filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hu k q hq
  refine ⟨u, ⟨MetricBundle.isSmooth_iff.2 fun x => (hu' x).1, fun x => (hu' x).2⟩, fun k => ?_⟩
  have h1 := hwk (k := k) ⟨two_pos.trans_le (hc k), le_rfl⟩
  refine ⟨⟨MetricBundle.isSmooth_slice_of_isSmoothAt (f := w ∘ (Φ k).toEnd.map) fun y => (h1 y).1,
    fun y => (h1 y).2⟩, fun t y ht => ?_⟩
  rw [hu k _ (((Φ k).toEnd.mem_source_map (t, y)).2 (two_pos.trans_le ht))]
  show w ((Φ k).toEnd.map ((Φ k).toEnd.sign * heldTime (c k) ((Φ k).toEnd.sign * t), y)) = _
  rw [heldTime_of_ge ht]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [ConnectedSpace M]

open Classical in
/-- **Gauge transformations with given values at all ends but one.**  The gauge transformation does
not depend on the time far out. -/
theorem exists_mem_gaugeGroup_map_eq_update {τ : M → ℝ} {Φ : κ → F.End J}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) (k₀ : κ) [Nonempty (Φ k₀).toEnd.Slice]
    {g : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ]} (hg : ∀ k, g k ∈ (Φ k).bundle.gaugeGroup) :
    ∃ u ∈ F.gaugeGroup, ∃ g₀ ∈ (Φ k₀).bundle.gaugeGroup, ∃ R, ∀ k t y,
      R < (Φ k).toEnd.sign * t → u ((Φ k).toEnd.map (t, y)) = update g k₀ g₀ k y := by
  have hτ := h.contMDiff.continuous
  have hsq (k : κ) (s : ℝ) : (Φ k).toEnd.sign * ((Φ k).toEnd.sign * s) = s := by
    rw [← mul_assoc, (Φ k).toEnd.sign_mul_self, one_mul]
  have hmem {k : κ} {s : ℝ} (hs : 0 < s) (y : (Φ k).toEnd.Slice) :
      ((Φ k).toEnd.sign * s, y) ∈ (Φ k).toEnd.map.source :=
    ((Φ k).toEnd.mem_source_map _).2 (by rwa [hsq])
  have hτs {k : κ} {s : ℝ} (hs : 0 < s) (y : (Φ k).toEnd.Slice) :
      τ ((Φ k).toEnd.map ((Φ k).toEnd.sign * s, y)) = s := by
    rw [h.apply_map k _ (hmem hs y), hsq]
  obtain ⟨y₀⟩ := ‹Nonempty (Φ k₀).toEnd.Slice›
  have hE : finrank ℝ E = 4 := by
    obtain ⟨b, -⟩ := T.exists_basis_eq_frame ((Φ k₀).toEnd.map ((Φ k₀).toEnd.sign * 4, y₀))
    exact (finrank_eq_card_basis b).trans (Fintype.card_fin 4)
  -- a section which is `g k` far out, with finitely many zeros
  obtain ⟨v₀, hv₀⟩ := h.exists_map_eq_apply fun k p => g k p.2
  have hv₁ (x : M) (hx : x ∉ {x | τ x ≤ 0}) : F.IsSmoothAt v₀ x ∧ ‖v₀ x‖ = 1 := by
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (not_le.1 hx)
    refine ⟨(Φ k).isSmoothAt_of_eventuallyEq hp (hg k).1 ?_,
      (congrArg _ (hv₀ k p hp)).trans ((hg k).2 p.2)⟩
    filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hv₀ k q hq
  obtain ⟨v, K, hv, hK, hK0, hvK⟩ :=
    exists_isSmooth_eq h.isExhaustion (h.isCompact_le 0) fun x hx => (hv₁ x hx).1
  obtain ⟨w₀, L, hw₀, hL, hwL, -, hfin⟩ := MetricBundle.exists_isRegularAt hE hv hK fun x hx => by
    rw [hvK x hx, ← norm_ne_zero_iff, (hv₁ x fun h1 => hx (hK0 h1)).2]
    exact one_ne_zero
  -- the zeros are moved into the end which is left open
  set O : Set M := (Φ k₀).toEnd.map.target ∩ {x | 3 < τ x}
  have hO : IsOpen O := (Φ k₀).toEnd.map.open_target.inter (isOpen_lt continuous_const hτ)
  obtain ⟨w, L', hw, hL', -, hwL', hw0⟩ := MetricBundle.exists_isSmooth_forall_zero_mem
    (hE ▸ by norm_num) isOpen_univ isPreconnected_univ hO ⟨_, mem_univ _,
      (Φ k₀).toEnd.map.map_source (hmem four_pos y₀), show 3 < τ _ by
        rw [hτs four_pos]
        norm_num⟩ hw₀ (by simpa using hfin)
  set n : M → ℍ[ℝ] := fun x => ‖w x‖⁻¹ • w x
  have hn (x : M) (hx : x ∉ O) : F.IsSmoothAt n x ∧ ‖n x‖ = 1 := by
    have h1 : w x ≠ 0 := fun h1 => hx (hw0 x (mem_univ x) h1)
    exact ⟨isSmoothAt_normalize (hw.isSmoothAt x) h1, norm_smul_inv_norm (𝕜 := ℝ) h1⟩
  -- the times are held on the end which is left open, and after the changes on the others
  obtain ⟨R, hR⟩ := (((hK.union hL).union hL').image hτ).bddAbove
  have hR2 : 2 ≤ max R 2 + 1 := (le_max_right R 2).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨u, hu, hun⟩ := exists_mem_gaugeGroup_held h (c := update (fun _ => max R 2 + 1) k₀ 3)
    (fun k => by
      rcases eq_or_ne k k₀ with rfl | hk
      · rw [update_self]
        norm_num
      · rwa [update_of_ne hk]) fun x hx => hn x fun h1 => by
          have h2 := hx k₀ h1.1
          rw [update_self] at h2
          exact h1.2.out.not_ge h2
  refine ⟨u, hu, _, (hun k₀).1, 2, fun k t y ht => ?_⟩
  rw [(hun k).2 t y ht.le]
  rcases eq_or_ne k k₀ with rfl | hk
  · rw [update_self k _ g]
  · rw [update_of_ne hk, update_of_ne hk]
    have hp := hmem (k := k) (two_pos.trans_le hR2) y
    have h1 : (Φ k).toEnd.map ((Φ k).toEnd.sign * (max R 2 + 1), y) ∉ K ∪ L ∪ L' := fun h1 => by
      have h2 := hR (mem_image_of_mem τ h1)
      rw [hτs (two_pos.trans_le hR2)] at h2
      linarith [le_max_left R 2]
    have h2 : w ((Φ k).toEnd.map ((Φ k).toEnd.sign * (max R 2 + 1), y)) = g k y := by
      rw [hwL' _ fun h2 => h1 (.inr h2), (hwL _ fun h2 => h1 (.inl (.inr h2))).1,
        hvK _ fun h2 => h1 (.inl (.inl h2)), hv₀ k _ hp]
    show ‖w _‖⁻¹ • w _ = _
    rw [h2, (hg k).2 y, inv_one, one_smul]

open Classical in
/-- **Gauge transformations with given values at all ends but one**, for ends with given slices. -/
theorem QuaternionBundle.Ends.exists_mem_gaugeGroup {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F.Ends N ε) (k₀ : κ) [Nonempty (N k₀).Slice] {g : ∀ k, (N k).Slice → ℍ[ℝ]}
    (hg : ∀ k, g k ∈ (N k).bundle.gaugeGroup) :
    ∃ u ∈ F.gaugeGroup, ∃ g₀ ∈ (N k₀).bundle.gaugeGroup, ∃ R, ∀ k t y, R < ε k * t →
      u ((W.toEnd k).toEnd.map (t, y)) = update g k₀ g₀ k y :=
  have : Nonempty (W.toEnd k₀).toEnd.Slice := ‹Nonempty (N k₀).Slice›
  exists_mem_gaugeGroup_map_eq_update (Φ := W.toEnd) W.isEndSystem k₀ hg

end FurtherProofs.InstantonKnot
