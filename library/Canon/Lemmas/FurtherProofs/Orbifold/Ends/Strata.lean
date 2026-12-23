/-
Four-orbifolds all of whose strata reach the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Strata of orbifolds which reach the ends

The zeros of a section of a quaternionic bundle over a four-orbifold can be moved along the singular
set and along its complement.  They can be moved into the ends if neither of the two has a part
without ends.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.MeetStrata`: the condition.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.MeetStrata.exists_time_pos`: each closed and open
  part of the orbifold has ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.MeetStrata.exists_time_gt`: all points are joined
  to late points of the ends.
* `FurtherProofs.Orbifold.IsClopenOnStrata.subset_of_isPreconnected`: connected parts of strata.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.MeetStrata.exists_time_pos_of_isClopenOnStrata`:
  each set which is open and closed in the strata has ends.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Connected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {U : Set X}

/-- Near a point the set `U` contains all points of its stratum or none. -/
private theorem IsClopenOnStratumAt.eventually_mem_iff (h : IsLocallyDouble I X) {x : X}
    (hU : IsClopenOnStratumAt I U x) : ∀ᶠ y in 𝓝 x,
      (y ∈ singularSet I X ↔ x ∈ singularSet I X) → (y ∈ U ↔ x ∈ U) := by
  obtain ⟨W, s, hx, hW, hs, hWU⟩ := hU
  have hm {O : Set (Cover I X)} (hO : O ∈ 𝓝 (lift x)) :
      ∀ᶠ u in 𝓝 (lift x : Cover I X), ∀ m ∈ s, move m u ∈ O :=
    (eventually_all_finset s).2 fun m hms => ((move m).continuousAt
      (hW.subset_source hms hx)).eventually (by rwa [hs m hms])
  suffices h1 : ∀ᶠ u in 𝓝 (lift x : Cover I X),
      (proj u ∈ singularSet I X ↔ x ∈ singularSet I X) → ∀ m ∈ s, move m u = u by
    rw [← proj_lift (I := I) x, ← map_proj_nhds, eventually_map, proj_lift]
    filter_upwards [h1, hW.isOpen.mem_nhds hx] with u hu huW hux using hWU u huW (hu hux)
  by_cases hxS : x ∈ singularSet I X
  · obtain ⟨O, hO, hO2⟩ := h (lift x)
    filter_upwards [interior_mem_nhds.2 hO, hm (interior_mem_nhds.2 hO), hW.isOpen.mem_nhds hx]
      with u hu hu' huW huS m hms
    by_contra hne
    obtain ⟨A, B, hA, hB, huA, huB, hAB⟩ := t2_separation hne
    have h1 := (move m).continuousAt (hW.subset_source hms huW)
    have h2 := proj_mem_singularSet.1 (huS.2 hxS) (B ∩ interior O ∩ ((move m).source ∩
      move m ⁻¹' (A ∩ interior O))) (inter_mem (inter_mem (hB.mem_nhds huB)
        (isOpen_interior.mem_nhds hu)) (inter_mem ((move m).open_source.mem_nhds
          (hW.subset_source hms huW)) (h1 (inter_mem (hA.mem_nhds huA)
            (isOpen_interior.mem_nhds (hu' m hms))))))
    simp only [InjOn, not_forall] at h2
    obtain ⟨a, ha, b, hb, hab, hne'⟩ := h2
    refine (hO2 a (interior_subset ha.1.2)).not_gt ?_
    have h3 : ({a, b, move m a} : Set (Cover I X)).encard = 3 := by
      rw [encard_eq_three]
      exact ⟨a, b, move m a, hne', fun h => disjoint_left.1 hAB ha.2.2.1 (h ▸ ha.1.1),
        fun h => disjoint_left.1 hAB ha.2.2.1 (h ▸ hb.1.1), rfl⟩
    refine lt_of_lt_of_le (by rw [h3]; norm_num) (encard_le_encard
      (s := {a, b, move m a}) ?_)
    rintro _ (rfl | rfl | rfl)
    · exact ⟨interior_subset ha.1.2, rfl⟩
    · exact ⟨interior_subset hb.1.2, hab.symm⟩
    · exact ⟨interior_subset ha.2.2.2, proj_move m ha.2.1⟩
  · have h1 : ∃ O ∈ 𝓝 (lift x : Cover I X), InjOn (proj : Cover I X → X) O := by
      simpa [singularSet] using hxS
    obtain ⟨O, hO, hOi⟩ := h1
    filter_upwards [hO, hm hO, hW.isOpen.mem_nhds hx] with u hu hu' huW _ m hms
    exact hOi (hu' m hms) hu (proj_move m (hW.subset_source hms huW))

/-- **Connected parts of a stratum** are in a set which is open and closed in each stratum, or they
do not meet it. -/
theorem IsLocallyDouble.subset_of_isPreconnected (h : IsLocallyDouble I X) {C : Set X}
    (hC : IsPreconnected C) (hU : ∀ y ∈ C, IsClopenOnStratumAt I U y) {x : X} (hx : x ∈ C)
    (hxU : x ∈ U) (hCS : ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X) : C ⊆ U := by
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC
  intro y hy
  have h1 : IsLocallyConstant fun z : C => z.1 ∈ U := (IsLocallyConstant.iff_eventually_eq _).2
    fun z => (continuous_subtype_val.continuousAt.eventually
      ((hU z z.2).eventually_mem_iff h)).mono fun w hw => propext
        (hw ((hCS w w.2).trans (hCS z z.2).symm))
  exact (h1.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩).mpr hxU

end Connected

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **The ends meet all strata**: each singular point is joined to an end by singular points, and
each other point by other points. -/
def MeetStrata (W : F.Ends N ε) : Prop :=
  ∀ x, ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∃ k, (C ∩ (W.endAt k).map.target).Nonempty) ∧
    ∀ y ∈ C, y ∈ singularSet I M ↔ x ∈ singularSet I M

variable {W : F.Ends N ε} (h : W.MeetStrata)
include h

/-- **All points are joined to late points** of the ends, in their strata. -/
theorem MeetStrata.exists_time_gt (c : ℝ) (x : M) : ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧
    (C ∩ {y | c < W.time y}).Nonempty ∧ ∀ y ∈ C, y ∈ singularSet I M ↔ x ∈ singularSet I M := by
  obtain ⟨C, hC, hxC, ⟨k, z, hzC, hz⟩, hCS⟩ := h x
  obtain ⟨⟨t, y⟩, ht, rfl⟩ : ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = z :=
    ⟨_, (W.endAt k).map.map_target hz, (W.endAt k).map.right_inv hz⟩
  have hsq (s : ℝ) : ε k * (ε k * s) = s := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hs {s : ℝ} (hs : 0 < s) : (ε k * s, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 (by rwa [hsq])
  have h1 {p} (hp : p ∈ (W.endAt k).map.source) :
      (W.endAt k).map p ∈ singularSet I M ↔ p.2 ∈ singularSet J (N k).Slice := by
    obtain ⟨e, he⟩ := (W.endAt k).isIdentification p hp
    rw [he.toIsLift.mem_singularSet_iff, singularSet_prod, mem_prod, and_iff_right (mem_univ _)]
  have h2 : IsPreconnected ((fun s => (W.endAt k).map (ε k * s, y)) '' Ioi 0) :=
    isPreconnected_Ioi.image _ fun s h0 => (ContinuousAt.comp (f := fun s => (ε k * s, y))
      ((W.endAt k).map.continuousAt (hs h0)) (by fun_prop)).continuousWithinAt
  have h3 : 0 < max c 0 + 1 := by positivity
  refine ⟨C ∪ (fun s => (W.endAt k).map (ε k * s, y)) '' Ioi 0, hC.union _ hzC
    ⟨ε k * t, ((W.endAt k).mem_source_map _).1 ht, by beta_reduce; rw [hsq]⟩ h2, .inl hxC,
    ⟨_, .inr ⟨_, h3, rfl⟩, ?_⟩, ?_⟩
  · refine lt_of_lt_of_eq ?_ (W.isEndSystem.apply_map k _ (hs h3)).symm
    show c < ε k * (ε k * _)
    rw [hsq]
    linarith [le_max_left c 0]
  · rintro _ (hz | ⟨s, h0, rfl⟩)
    · exact hCS _ hz
    · rw [h1 (hs h0), ← h1 ht, hCS _ hzC]

/-- Each closed and open part has ends. -/
theorem MeetStrata.exists_time_pos {U : Set M} (hU : IsClopen U) (hU' : U.Nonempty) :
    ∃ y ∈ U, 0 < W.time y := by
  obtain ⟨x, hx⟩ := hU'
  obtain ⟨C, hC, hxC, ⟨y, hyC, hy⟩, -⟩ := h.exists_time_gt 0 x
  exact ⟨y, hC.subset_isClopen hU ⟨x, hxC, hx⟩ hyC, hy⟩

/-- Each set which is open and closed in the strata has ends. -/
theorem MeetStrata.exists_time_pos_of_isClopenOnStrata (hM : IsLocallyDouble I M) {U : Set M}
    (hU : IsClopenOnStrata I U) (hU' : U.Nonempty) : ∃ y ∈ U, 0 < W.time y := by
  obtain ⟨x, hx⟩ := hU'
  obtain ⟨C, hC, hxC, ⟨y, hyC, hy⟩, hCS⟩ := h.exists_time_gt 0 x
  exact ⟨y, hM.subset_of_isPreconnected hC (fun y _ => hU y) hxC hx hCS hyC, hy⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
