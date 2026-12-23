/-
Gauge transformations with given values at all ends of a four-manifold but one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.EndClass
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Gauge transformations with given values at the ends

## Main results

* `FurtherProofs.Orbifold.exists_section_held`: a section which is defined off a set is held.
* `FurtherProofs.Orbifold.exists_mem_gaugeGroup_held`: a gauge transformation is held.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.Orbifold.QuaternionBundle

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*}

/-- **Sections which are held at the ends.**  A section `w` of norm one, which is defined off `K` up
to the times `c k` of the ends, is changed on the ends so that it keeps its values at these
times. -/
theorem exists_section_held {τ : M → ℝ} {Φ : κ → F.End J}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) {c : κ → ℝ} (hc : ∀ k, 2 ≤ c k) {K : Set M}
    (hK : ∀ x ∈ K, τ x ≤ 0) {w : M → ℍ[ℝ]} (hw : ∀ x ∉ K,
      (∀ k, x ∈ (Φ k).toEnd.map.target → τ x ≤ c k) → F.IsSmoothAt w x ∧ ‖w x‖ = 1) :
    ∃ u : M → ℍ[ℝ], (∀ x ∉ K, F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ (∀ x, τ x < 1 → u x = w x) ∧ ∀ k,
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
    have h0 := (h.apply_map k _ (hmem hs.1 y)).trans (hsq k s)
    have h1 := hw ((Φ k).toEnd.map ((Φ k).toEnd.sign * s, y))
      (fun h1 => hs.1.not_ge (h0.symm.trans_le (hK _ h1))) fun l hl => by
      obtain rfl : l = k := by_contra fun hlk =>
        disjoint_left.1 (h.disjoint hlk) hl ((Φ k).toEnd.map.map_source (hmem hs.1 y))
      exact h0.trans_le hs.2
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
  have hu' (x : M) (hxK : x ∉ K) : F.IsSmoothAt u x ∧ ‖u x‖ = 1 := by
    rcases lt_or_ge (τ x) 1 with hx | hx
    · have h1 := hw x hxK fun k _ => by linarith [hc k]
      refine ⟨h1.1.congr_of_eventuallyEq ?_, (congrArg _ (if_pos hx)).trans h1.2⟩
      filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds hx] with y hy using if_pos hy
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (one_pos.trans_le hx)
      refine ⟨((Φ k).isIdentification.isSmoothAt_comp_iff hp).1
        ((hf k p hp).1.congr_of_eventuallyEq ?_), (congrArg _ (hu k p hp)).trans (hf k p hp).2⟩
      filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hu k q hq
  refine ⟨u, hu', fun x hx => if_pos hx, fun k => ?_⟩
  have h1 := hwk (k := k) ⟨two_pos.trans_le (hc k), le_rfl⟩
  refine ⟨⟨MetricBundle.isSmooth_slice_of_isSmoothAt (f := w ∘ (Φ k).toEnd.map) fun y => (h1 y).1,
    fun y => (h1 y).2⟩, fun t y ht => ?_⟩
  rw [hu k _ (((Φ k).toEnd.mem_source_map (t, y)).2 (two_pos.trans_le ht))]
  show w ((Φ k).toEnd.map ((Φ k).toEnd.sign * heldTime (c k) ((Φ k).toEnd.sign * t), y)) = _
  rw [heldTime_of_ge ht]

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
  obtain ⟨u, hu, -, hu'⟩ := exists_section_held h hc (K := ∅) (by simp) fun x _ => hw x
  exact ⟨u, ⟨MetricBundle.isSmooth_iff.2 fun x => (hu x (notMem_empty x)).1,
    fun x => (hu x (notMem_empty x)).2⟩, hu'⟩

end FurtherProofs.Orbifold
