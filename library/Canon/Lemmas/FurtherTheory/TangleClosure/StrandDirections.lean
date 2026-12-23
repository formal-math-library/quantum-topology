/-
The closed strands of closing data run along the arcs of an upward oriented tangle.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.ClosureExists

/-!
# The directions of closed strands

If the arcs of closing data at time `0` consist of the points of an upward oriented tangle, then
over one period every closed strand is a single arc of the tangle, run in its direction.

## Main results

* `FurtherTheory.TangleClosure.exists_arc_direction`: the velocity of a closed strand is a
  positive multiple of that of an arc.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot

variable {n c : ℕ} {T : BalancedTangle n c} (D : ClosingData n)

/-- A closed strand has height `0` at the parameter `0` and height `1` at the parameter `1`. -/
theorem height_curve_ends (i : Fin n) : (D.curve 0 i 0).2 = 0 ∧ (D.curve 0 i 1).2 = 1 := by
  have h : ∀ l, (D.curve 0 l 0).2 = 0 := fun l => by
    have := congrArg Prod.snd (D.curve_eventuallyEq_seam 0 l 0).self_of_nhds
    simpa using this
  refine ⟨h i, ?_⟩
  have := congrArg Prod.snd (D.strandFamily.curve_add_one 0 i 0)
  simpa [show D.strandFamily.curve = D.curve from rfl, h] using this

/-- Inside one period the height of a closed strand is strictly between the ends. -/
theorem height_curve_mem (i : Fin n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (D.curve 0 i x).2 ∈ Ioo (0 : ℝ) 1 := by
  have h : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 (Ioo_subset_Ico_self hx)
  simpa [ClosingData.curve, ClosingData.block, h,
    Int.fract_eq_self.2 (Ioo_subset_Ico_self hx)] using (D.slopeZone 0 i).blend_mem_Ioo hx

/-- An upward oriented arc has height `0` only at its start and height `1` only at its end. -/
theorem eq_of_height_arc (hT : T.IsUpwardOriented) {j : Fin n} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ((T.arc j s).2 = 0 → s = 0) ∧ ((T.arc j s).2 = 1 → s = 1) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · exact ⟨fun _ => rfl, fun h => absurd ((hT j).1.symm.trans h) zero_ne_one⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · exact ⟨fun h => absurd (h.symm.trans (hT j).2) zero_ne_one, fun _ => rfl⟩
  have hI := (T.arc_mem_openCylinder j s ⟨hs0, hs1⟩).2
  exact ⟨fun h => absurd h hI.1.ne', fun h => absurd h hI.2.ne⟩

/-- Over one period a closed strand lies on a single arc. -/
theorem exists_mapsTo_arc (hT : T.IsUpwardOriented)
    (hD : D.family.carrier 0 = ⋃ j, T.arc j '' Icc (0 : ℝ) 1) (i : Fin n) :
    ∃ j, MapsTo (D.curve 0 i) (Icc 0 1) (T.arc j '' Icc (0 : ℝ) 1) := by
  set A : Fin n → Set (ℂ × ℝ) := fun j => T.arc j '' Icc (0 : ℝ) 1
  have hA : ∀ j, IsClosed (A j) := fun j =>
    (isCompact_Icc.image (T.arc_contDiff j).continuous).isClosed
  have hc : Continuous (D.curve 0 i) := (D.contDiff_curve_fixed 0 i).continuous
  have hcov : Icc (0 : ℝ) 1 ⊆ D.curve 0 i ⁻¹' ⋃ j, A j := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    refine closure_minimal (fun x hx => ?_) ((isClosed_iUnion_of_finite hA).preimage hc)
    obtain ⟨p, hp, hpe⟩ : closureMap (D.curve 0 i x) ∈ closureMap '' ⋃ j, A j := by
      rw [← hD, ← D.image_carrier_zero]
      exact D.strandFamily.mem_image_carrier_iff.2 ⟨i, x, rfl⟩
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨hz, k, hk⟩ := (closureMap_eq_iff (D.strandFamily.mem_disc 0 i x)
      (T.norm_arc_lt j hs)).1 hpe.symm
    change (D.curve 0 i x).2 = _ at hk
    have hh : (T.arc j s).2 ∈ Icc (0 : ℝ) 1 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp [(hT j).1]
      rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · simp [(hT j).2]
      · exact Ioo_subset_Icc_self (T.arc_mem_openCylinder j s ⟨hs0, hs1⟩).2
    have hI := height_curve_mem D i hx
    have h1 : (k : ℝ) < 1 := by linarith [hh.1, hI.2]
    have h2 : (-1 : ℝ) < k := by linarith [hh.2, hI.1]
    obtain rfl : k = 0 := by
      have a : k < 1 := by exact_mod_cast h1
      have b : -1 < k := by exact_mod_cast h2
      omega
    exact mem_iUnion.2 ⟨j, s, hs, Prod.ext hz.symm (by simpa using hk.symm)⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (left_mem_Icc.2 zero_le_one))
  refine ⟨j, fun x hx => ?_⟩
  have hdisj : ∀ l, l ≠ j → ∀ p ∈ A j, p ∉ A l := by
    rintro l hl _ ⟨s, hs, rfl⟩ ⟨r, hr, hrs⟩
    exact hl (T.arc_injective l j r hr s hs hrs).1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Icc.image _ hc.continuousOn) (A j) (⋃ l ∈ {l | l ≠ j}, A l) (hA j)
      ((toFinite {l | l ≠ j}).isClosed_biUnion fun l _ => hA l)
      (by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov hy)
        by_cases h : l = j
        exacts [Or.inl (h ▸ hl), Or.inr (mem_biUnion (show l ∈ {l | l ≠ j} from h) hl)])
      (Set.eq_empty_iff_forall_notMem.2 fun p hp => by
        obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hp.2.2
        exact hdisj l hl p hp.2.1 hpl) with h | h
  · exact h (mem_image_of_mem _ hx)
  · obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 (h (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)))
    exact absurd hpl (hdisj l hl _ hj)

/-- **Closed strands run along the arcs in their directions.** -/
theorem exists_arc_direction (hT : T.IsUpwardOriented)
    (hD : D.family.carrier 0 = ⋃ j, T.arc j '' Icc (0 : ℝ) 1) (i : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ r > (0 : ℝ), ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, D.curve 0 i x = T.arc j t ∧
      HasDerivAt (D.curve 0 i) (r • deriv (T.arc j) t) x := by
  obtain ⟨j, hj⟩ := exists_mapsTo_arc D hT hD i
  obtain ⟨hb0, hb1⟩ := height_curve_ends D i
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hends : D.curve 0 i 0 = T.arc j 0 ∧ D.curve 0 i 1 = T.arc j 1 := by
    obtain ⟨s, hs, hse⟩ := hj h0
    obtain ⟨r, hr, hre⟩ := hj h1
    obtain rfl := (eq_of_height_arc hT hs).1 (hse ▸ hb0)
    obtain rfl := (eq_of_height_arc hT hr).2 (hre ▸ hb1)
    exact ⟨hse.symm, hre.symm⟩
  have hb := D.contDiff_curve_fixed 0 i
  obtain ⟨φ, hφ, hφm, hφe, hφne, -, hφ01⟩ := exists_reparam_arc (T.arc_contDiff j)
    (T.arc_deriv_ne_zero j) (fun s hs r hr h => (T.arc_injective j j s hs r hr h).2)
    hb.contDiffOn
    (fun t ht => by
      rw [(hb.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact D.strandFamily.deriv_ne_zero 0 i t)
    hj (Or.inl hends)
  obtain ⟨hφ0, hφ1⟩ : φ 0 = 0 ∧ φ 1 = 1 := by
    refine hφ01.resolve_right fun h => ?_
    have e := congrArg Prod.snd (hφe 0 h0)
    rw [h.1, hb0, (hT j).2] at e
    exact zero_ne_one e
  have hxI := Ioo_subset_Icc_self hx
  have hpos : 0 < derivWithin φ (Icc 0 1) x :=
    derivWithin_pos_of_ne_zero (hφ.differentiableOn (by simp)) hφ0 hφ1 hφne hxI
  refine ⟨_, hpos, j, φ x, hφm hxI, hφe x hxI, ?_⟩
  refine (((T.arc_contDiff j).differentiable (by simp) _).hasDerivAt.scomp x
    ((hφ.differentiableOn (by simp) x hxI).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact hφe y (Ioo_subset_Icc_self hy)

end TangleClosure

end FurtherTheory
