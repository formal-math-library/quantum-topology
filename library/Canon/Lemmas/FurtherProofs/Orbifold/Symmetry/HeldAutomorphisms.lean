/-
Automorphisms of bundles over orbifolds with ends which are held far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.EndClass
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocalAutomorphisms

/-!
# Automorphisms which are held on the ends

An automorphism which is defined up to some time of each end extends to the whole orbifold: from
this time on it keeps its values.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_held`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

/-- A change of the time which is the identity up to the time `c - δ` and stays at the time `c`. -/
private def heldTime (c δ t : ℝ) : ℝ := t + (c - t) * Real.smoothTransition ((t - c) / δ + 1)

private theorem contDiff_heldTime (c δ : ℝ) : ContDiff ℝ ∞ (heldTime c δ) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).div_const δ).add
      contDiff_const)))

private theorem heldTime_of_le {c δ t : ℝ} (hδ : 0 < δ) (h : t ≤ c - δ) : heldTime c δ t = t := by
  have h1 : (t - c) / δ ≤ -1 := (div_le_iff₀ hδ).2 (by linarith)
  rw [heldTime, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private theorem heldTime_of_ge {c δ t : ℝ} (hδ : 0 < δ) (h : c ≤ t) : heldTime c δ t = c := by
  have h1 : 0 ≤ (t - c) / δ := div_nonneg (by linarith) hδ.le
  rw [heldTime, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

private theorem heldTime_mem {c δ t : ℝ} (hδ : 0 < δ) (hc : 0 < c) (h : 0 < t) :
    heldTime c δ t ∈ Ioc 0 c := by
  rcases le_or_gt c t with h1 | h1
  · rw [heldTime_of_ge hδ h1]
    exact ⟨hc, le_rfl⟩
  · have h2 : 0 ≤ c - t := by linarith
    have h3 := mul_le_of_le_one_right h2 (Real.smoothTransition.le_one ((t - c) / δ + 1))
    exact ⟨add_pos_of_pos_of_nonneg h (mul_nonneg h2 (Real.smoothTransition.nonneg _)), by
      rw [heldTime]
      linarith⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Automorphisms which are held on the ends**, on the end `k` from the time `c k` on.  Up to the
time `c k - δ` they do not change. -/
theorem exists_held (W : F.Ends N ε) {δ : ℝ} (hδ : 0 < δ) {c : κ → ℝ} (hc : ∀ k, 2 * δ ≤ c k)
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x, (∀ k, x ∈ (W.endAt k).map.target → W.time x ≤ c k) → F.IsAutomorphismAt U x) :
    ∃ V ∈ F.automorphisms,
      (∀ x, (∀ k, x ∈ (W.endAt k).map.target → W.time x ≤ c k - δ) → V x = U x) ∧
      ∀ k t y, c k ≤ ε k * t →
        V ((W.endAt k).map (t, y)) = U ((W.endAt k).map (ε k * c k, y)) := by
  have hsq (k : κ) (s : ℝ) : ε k * (ε k * s) = s := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hmem (k : κ) (p : ℝ × (N k).Slice) : p ∈ (W.endAt k).map.source ↔ 0 < ε k * p.1 :=
    (W.endAt k).mem_source_map p
  have ht {k : κ} {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source) :
      W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
  have hk {k l : κ} {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source)
      (hl : (W.endAt k).map p ∈ (W.endAt l).map.target) : l = k := by_contra fun hlk =>
    disjoint_left.1 (W.isEndSystem.disjoint hlk) hl ((W.endAt k).map.map_source hp)
  have hx (x : M) (hx : 0 < W.time x) : ∃ (k : κ) (p : ℝ × (N k).Slice),
      p ∈ (W.endAt k).map.source ∧ (W.endAt k).map p = x := W.isEndSystem.exists_map_eq hx
  let f (k : κ) (t : ℝ) : ℝ := ε k * heldTime (c k) δ (ε k * t)
  obtain ⟨V₀, hV₀⟩ := W.isEndSystem.exists_map_eq_apply
    fun k (p : ℝ × (N k).Slice) => U ((W.endAt k).map (f k p.1, p.2))
  let V (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if 0 < W.time x then V₀ x else U x
  have hV {k : κ} {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source) :
      V ((W.endAt k).map p) = U ((W.endAt k).map (f k p.1, p.2)) :=
    (if_pos ((ht hp).symm ▸ (hmem k p).1 hp)).trans (hV₀ k p hp)
  have hV' (x : M) (hx' : ∀ k, x ∈ (W.endAt k).map.target → W.time x ≤ c k - δ) : V x = U x := by
    rcases lt_or_ge 0 (W.time x) with h | h
    · obtain ⟨k, p, hp, rfl⟩ := hx x h
      have h1 := hx' k ((W.endAt k).map.map_source hp)
      rw [ht hp] at h1
      refine (hV hp).trans ?_
      show U ((W.endAt k).map (ε k * heldTime (c k) δ (ε k * p.1), p.2)) = _
      rw [heldTime_of_le hδ h1, hsq]
    · exact if_neg h.not_gt
  refine ⟨V, mem_automorphisms_iff.2 fun x => ?_, hV', fun k t y h => ?_⟩
  · rcases lt_or_ge 0 (W.time x) with h | h
    · obtain ⟨k, p, hp, rfl⟩ := hx x h
      have hid := (W.endAt k).isIdentification
      have h1 := heldTime_mem (c := c k) hδ (by linarith [hc k]) ((hmem k p).1 hp)
      have h2 : (f k p.1, p.2) ∈ (W.endAt k).map.source := (hmem k _).2 (by
        show 0 < ε k * (ε k * heldTime (c k) δ (ε k * p.1))
        rw [hsq]
        exact h1.1)
      refine (isAutomorphismAt_comp_iff hid hp).1 (IsAutomorphismAt.congr_of_eventuallyEq
        (IsAutomorphismAt.comp_time (U := U ∘ (W.endAt k).map) (f := f k) (contDiff_const.mul
          ((contDiff_heldTime _ _).comp (contDiff_const.mul contDiff_id)))
            ((isAutomorphismAt_comp_iff hid h2).2 (hU _ fun l hl => ?_))) ?_)
      · obtain rfl := hk h2 hl
        refine (ht h2).trans_le ?_
        show ε l * (ε l * heldTime (c l) δ (ε l * p.1)) ≤ c l
        rw [hsq]
        exact h1.2
      · filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq using hV hq
    · refine (hU x fun k _ => by linarith [hc k]).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const).mem_nhds
        (h.trans_lt hδ)] with y hy
      exact hV' y fun k _ => by linarith [hc k, show W.time y < δ from hy]
  · rw [hV ((hmem k (t, y)).2 (by show 0 < ε k * t; linarith [hc k]))]
    show U ((W.endAt k).map (ε k * heldTime (c k) δ (ε k * t), y)) = _
    rw [heldTime_of_ge hδ h]

end FurtherProofs.Orbifold.QuaternionBundle.Ends
