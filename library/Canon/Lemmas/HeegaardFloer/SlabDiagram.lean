/-
The sets, circles and trajectories of a diagram on four slabs of `ℝ³`.
-/
import Canon.Lemmas.Export.SlabFlow

/-!
# A diagram on four slabs

On the four slabs take a linear field with `n i` negative directions about the `i`-th centre.  The
sets `low` and `high` have the two common points `outPoint` and `inPoint`.  If `n 1 ≤ 1`, the first
is the only one on a trajectory out of the second centre, and if `2 ≤ n 2`, the other is the only
one on a trajectory into the third.

## Main results

* `HeegaardFloer.FourSlabs.range_lowerCircle`, `HeegaardFloer.FourSlabs.range_upperCircle`
* `HeegaardFloer.FourSlabs.height_sets`: a function increasing along the field separates the sets.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace HeegaardFloer.FourSlabs

/-- The slab of a centre. -/
theorem slabIndex_centrePoint (i : Fin 4) : slabIndex (centrePoint i).1 = i :=
  slabIndex_point i 0 rfl

/-- Different slabs have different centres. -/
theorem centrePoint_injective : Function.Injective centrePoint := fun i j h => by
  simpa [slabIndex_centrePoint] using congrArg (fun q : slabs => slabIndex q.1) h

/-- The common point on a trajectory out of the second centre is in the second slab. -/
theorem slabIndex_outPoint : slabIndex outPoint.1 = 1 :=
  slabIndex_point 1 _ _

/-- The common point on a trajectory into the third centre is in the third slab. -/
theorem slabIndex_inPoint : slabIndex inPoint.1 = 2 :=
  slabIndex_point 2 _ _

/-- The common points of the two sets are no centres. -/
theorem ne_centrePoint (i : Fin 4) : outPoint ≠ centrePoint i ∧ inPoint ≠ centrePoint i := by
  constructor <;> intro h <;> have := congrArg (fun q : slabs => q.1 1) h <;>
    simp [outPoint, inPoint, centrePoint, point, centre] at this

/-- The common points of the two sets. -/
theorem mem_low_inter_high {q : slabs} : q ∈ low ∩ high ↔ q = outPoint ∨ q = inPoint := by
  simp only [low, high, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h | h | h | h, h' | h' | h' | h'⟩ <;> subst h <;>
      first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact Or.inl h'
        | exact Or.inr h'
        | exact absurd (centrePoint_injective h') (by decide)
  · rintro (rfl | rfl) <;> simp

/-- The points of the lower set outside the upper one. -/
theorem low_sdiff_high : low \ high = {centrePoint 0, centrePoint 1} := by
  ext q
  simp only [low, high, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨h | h | h | h, -, -, h1, h2⟩
    exacts [Or.inl h, Or.inr h, absurd h h1, absurd h h2]
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, centrePoint_injective.ne (by decide), centrePoint_injective.ne (by decide),
        (ne_centrePoint 0).1.symm, (ne_centrePoint 0).2.symm⟩
    · exact ⟨Or.inr (Or.inl rfl), centrePoint_injective.ne (by decide),
        centrePoint_injective.ne (by decide), (ne_centrePoint 1).1.symm, (ne_centrePoint 1).2.symm⟩

/-- The points of the upper set outside the lower one. -/
theorem high_sdiff_low : high \ low = {centrePoint 2, centrePoint 3} := by
  ext q
  simp only [low, high, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨h | h | h | h, -, -, h1, h2⟩
    exacts [Or.inl h, Or.inr h, absurd h h1, absurd h h2]
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, centrePoint_injective.ne (by decide), centrePoint_injective.ne (by decide),
        (ne_centrePoint 2).1.symm, (ne_centrePoint 2).2.symm⟩
    · exact ⟨Or.inr (Or.inl rfl), centrePoint_injective.ne (by decide),
        centrePoint_injective.ne (by decide), (ne_centrePoint 3).1.symm, (ne_centrePoint 3).2.symm⟩

/-- A continuous path stays in one slab, and so do its limits. -/
theorem slabIndex_eq_of_tendsto {γ : ℝ → slabs} (hγ : Continuous γ) {l : Filter ℝ} [l.NeBot]
    {p : slabs} (h : Tendsto γ l (𝓝 p)) : slabIndex p.1 = slabIndex (γ 0).1 := by
  obtain ⟨t, ht⟩ := (h.eventually ((IsLocallyConstant.iff_eventually_eq _).1
    isLocallyConstant_slabIndex p)).exists
  exact ht.symm.trans ((isLocallyConstant_slabIndex.comp_continuous hγ).apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ t) (mem_univ 0))

variable {n : Fin 4 → ℕ}

/-- With at most one negative direction at the second centre the lower circle is cut out by the
trajectories out of it. -/
theorem range_lowerCircle (hn : n 1 ≤ 1) (i : Fin 1) :
    range (lowerCircle i) = {q ∈ low ∩ high | ∃ γ : ℝ → slabs,
      IsMIntegralCurve γ (Export.SlabFlow.field n) ∧ γ 0 = q ∧
        Tendsto γ atBot (𝓝 (centrePoint 1))} := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨mem_low_inter_high.2 (Or.inl rfl), _,
      Export.SlabFlow.isMIntegralCurve_point n 1 1 (if_neg (not_lt.2 hn)),
      Subtype.ext (by simp [lowerCircle, outPoint, point]),
      tendsto_point 1 (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot one_pos))⟩
  · obtain ⟨hq, γ, hγ, h0, hlim⟩ := hq
    rcases mem_low_inter_high.1 hq with rfl | rfl
    · exact ⟨1, rfl⟩
    · have h := slabIndex_eq_of_tendsto hγ.continuous hlim
      rw [h0, slabIndex_centrePoint, slabIndex_inPoint] at h
      exact absurd h (by decide)

/-- With at least two negative directions at the third centre the upper circle is cut out by the
trajectories into it. -/
theorem range_upperCircle (hn : 1 < n 2) (i : Fin 1) :
    range (upperCircle i) = {q ∈ low ∩ high | ∃ γ : ℝ → slabs,
      IsMIntegralCurve γ (Export.SlabFlow.field n) ∧ γ 0 = q ∧
        Tendsto γ atTop (𝓝 (centrePoint 2))} := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨mem_low_inter_high.2 (Or.inr rfl), _,
      Export.SlabFlow.isMIntegralCurve_point n 2 (-1) (if_pos hn),
      Subtype.ext (by simp [upperCircle, inPoint, point]),
      tendsto_point 2 (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)))⟩
  · obtain ⟨hq, γ, hγ, h0, hlim⟩ := hq
    rcases mem_low_inter_high.1 hq with rfl | rfl
    · have h := slabIndex_eq_of_tendsto hγ.continuous hlim
      rw [h0, slabIndex_centrePoint, slabIndex_outPoint] at h
      exact absurd h (by decide)
    · exact ⟨1, rfl⟩

/-- The function increasing along the field is zero at the common points of the two sets, negative
on the rest of the lower one and positive on the rest of the upper one. -/
theorem height_sets (h1 : n 1 ≤ 1) (h2 : 1 < n 2) :
    (∀ q ∈ low ∩ high, Export.SlabFlow.height n q = 0) ∧
      (∀ q ∈ low \ high, Export.SlabFlow.height n q < 0) ∧
        ∀ q ∈ high \ low, 0 < Export.SlabFlow.height n q := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases mem_low_inter_high.1 hq with rfl | rfl
    · rw [Export.SlabFlow.height, Export.SlabFlow.fieldFun, slabIndex_outPoint]
      simp [outPoint, point, diag_apply, PiLp.inner_apply, not_lt.2 h1]
    · rw [Export.SlabFlow.height, Export.SlabFlow.fieldFun, slabIndex_inPoint]
      simp [inPoint, point, diag_apply, PiLp.inner_apply, h2]
  · rw [low_sdiff_high] at hq
    rcases hq with rfl | rfl <;>
      rw [Export.SlabFlow.height, Export.SlabFlow.fieldFun, slabIndex_centrePoint] <;>
      simp [centrePoint, point]
  · rw [high_sdiff_low] at hq
    rcases hq with rfl | rfl <;>
      rw [Export.SlabFlow.height, Export.SlabFlow.fieldFun, slabIndex_centrePoint] <;>
      simp [centrePoint, point]

/-- The field vanishes at the four centres alone. -/
theorem field_eq_zero_iff_mem (q : slabs) : Export.SlabFlow.field n q = 0 ↔
    q ∈ ({centrePoint 0, centrePoint 1} ∪ {centrePoint 3, centrePoint 2} : Set slabs) := by
  rw [Export.SlabFlow.field_eq_zero_iff]
  constructor
  · intro h
    generalize slabIndex q.1 = i at h
    fin_cases i <;> simp_all
  · rintro ((rfl | rfl) | (rfl | rfl)) <;> rw [slabIndex_centrePoint]

end HeegaardFloer.FourSlabs
