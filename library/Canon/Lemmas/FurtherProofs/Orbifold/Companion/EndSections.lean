/-
Extension of unit sections along the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge

/-!
# Unit sections extend along the ends

A unit section over a four-orbifold with cylindrical ends which is given up to some time of the ends
is changed so that it extends to all of them.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_extension`: the extension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

/-- A smooth change of the positive times which is the identity up to the time `r` and stays below
the time `R`. -/
private theorem exists_time {r R : ℝ} (hr : 0 < r) (hR : r < R) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ t ≤ r, φ t = t) ∧ ∀ t, 0 < t → φ t ∈ Ioo 0 R := by
  obtain ⟨c, hrc, hcR⟩ := exists_between hR
  have hcr : 0 < c - r := sub_pos.2 hrc
  refine ⟨fun t => t + Real.smoothTransition ((t - r) / (c - r)) * (c - t), ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact contDiff_id.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_const.sub contDiff_id))
  · dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht)
      hcr.le), zero_mul, add_zero]
  · have h0 := Real.smoothTransition.nonneg ((t - r) / (c - r))
    have h1 := Real.smoothTransition.le_one ((t - r) / (c - r))
    rcases le_or_gt c t with h2 | h2
    · dsimp only
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hcr).2 (sub_le_sub_right h2 r)), one_mul,
        add_sub_cancel]
      exact ⟨hr.trans hrc, hcR⟩
    · constructor <;> nlinarith

namespace QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {ι : Type*} {N : ι → SliceDatum J} {ε : ι → ℝ}

/-- **Unit sections extend along the ends.** -/
theorem Ends.exists_extension (W : F.Ends N ε) {r R : ℝ} (hr : 0 < r) (hR : r < R) {O : Set M}
    (hO : ∀ x, 0 < W.time x → x ∈ O) {g : M → ℍ[ℝ]}
    (hg : ∀ x ∈ O, W.time x < R → F.IsSmoothAt g x ∧ ‖g x‖ = 1) :
    ∃ g' : M → ℍ[ℝ], (∀ x ∈ O, F.IsSmoothAt g' x ∧ ‖g' x‖ = 1) ∧
      ∀ x, W.time x ≤ r → g' x = g x := by
  obtain ⟨φ, hφ, hφr, hφR⟩ := exists_time hr hR
  have hW := W.isEndSystem
  have hτ := hW.contMDiff.continuous
  have hsq (k : ι) (s : ℝ) : ε k * (ε k * s) = s := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  set f : ∀ k, ℝ × (N k).Slice → ℍ[ℝ] := fun k p => g ((W.endAt k).map (ε k * φ (ε k * p.1), p.2))
  have hf (k : ι) (p) (hp : p ∈ (W.endAt k).map.source) :
      (N k).bundle.cylinder.IsSmoothAt (f k) p ∧ ‖f k p‖ = 1 := by
    have h1 := hφR _ (((W.endAt k).mem_source_map p).1 hp)
    have h2 : (ε k * φ (ε k * p.1), p.2) ∈ (W.endAt k).map.source :=
      ((W.endAt k).mem_source_map _).2 (by rw [hsq]; exact h1.1)
    have h3 : W.time ((W.endAt k).map (ε k * φ (ε k * p.1), p.2)) = φ (ε k * p.1) :=
      (hW.apply_map k _ h2).trans (hsq k _)
    have h4 := hg _ (hO _ (h1.1.trans_eq h3.symm)) (h3.trans_lt h1.2)
    exact ⟨MetricBundle.IsSmoothAt.comp_time (F := (N k).bundle.toMetricBundle)
      (f := g ∘ (W.endAt k).map) (ρ := fun t => ε k * φ (ε k * t))
      (((W.endAt k).isIdentification.isSmoothAt_comp_iff h2).2 h4.1)
      (contDiff_const.mul (hφ.comp (contDiff_const.mul contDiff_id))), h4.2⟩
  obtain ⟨u, hu⟩ := hW.exists_map_eq_apply f
  set g' : M → ℍ[ℝ] := fun x => if W.time x ≤ r then g x else u x
  have h' (k : ι) (p) (hp : p ∈ (W.endAt k).map.source) : g' ((W.endAt k).map p) = f k p := by
    show (if W.time _ ≤ r then g _ else u _) = _
    split_ifs with h1
    · rw [show W.time ((W.endAt k).map p) = ε k * p.1 from hW.apply_map k p hp] at h1
      show _ = g ((W.endAt k).map (ε k * φ (ε k * p.1), p.2))
      rw [hφr _ h1, hsq]
    · exact hu k p hp
  refine ⟨g', fun x hx => ?_, fun x hx => if_pos hx⟩
  rcases lt_or_ge (W.time x) r with h1 | h1
  · obtain ⟨h2, h3⟩ := hg x hx (h1.trans hR)
    refine ⟨h2.congr_of_eventuallyEq ?_, (congrArg _ (if_pos h1.le)).trans h3⟩
    filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds h1] with y hy
      using if_pos (le_of_lt hy)
  · obtain ⟨k, p, hp, rfl⟩ := hW.exists_map_eq (hr.trans_le h1)
    refine ⟨((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).1
      ((hf k p hp).1.congr_of_eventuallyEq ?_), (congrArg _ (h' k p hp)).trans (hf k p hp).2⟩
    filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq using h' k q hq

end QuaternionBundle

end FurtherProofs.Orbifold
