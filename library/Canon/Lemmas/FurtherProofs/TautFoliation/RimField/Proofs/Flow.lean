/-
The flow with linear zeros that is made from a flow with boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Linear

/-!
# A flow with linear zeros from a flow and discs across it

When every orbit comes to a box and none passes for ever, in both directions of time, the flow
changed in the boxes is a flow with linear zeros: in each box a source, a sink, and on the rim of
the disc saddles of index one and two.

## Main definitions

* `RimField.FlowBoxes.zerosOf`: the zeros with a given number of negative rates;
* `RimField.FlowBoxes.Settles`: every orbit comes to a box and none passes for ever;
* `RimField.FlowBoxes.toLinearZeroFlow`: the flow.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace FlowBoxes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (B : FlowBoxes M N)

/-- The zeros of the changed field with a given number of negative rates. -/
def zerosOf : ℕ → Set M
  | 0 => range fun i => B.point i (0, 1)
  | 1 => ⋃ i, (fun w => B.point i (w, 0)) '' rimZeros (B.turning i) 1
  | 2 => ⋃ i, (fun w => B.point i (w, 0)) '' rimZeros (B.turning i) (-1)
  | 3 => range fun i => B.point i (0, -1)
  | _ => ∅

/-- Every orbit from outside the boxes comes to one, and no orbit passes for ever. -/
structure Settles : Prop where
  exists_enters : ∀ x ∈ B.outer, ∃ i p, B.Enters x i p
  not_passes : ∀ f : ℕ → M, ¬∀ k, B.Passes (f k) (f (k + 1))

theorem finite_zerosOf (k : ℕ) : (B.zerosOf k).Finite := by
  have h : ∀ σ, (⋃ i, (fun w => B.point i (w, 0)) '' rimZeros (B.turning i) σ).Finite := fun σ =>
    finite_iUnion fun i => ((B.isTurning i).finite.subset fun w hw =>
      ⟨hw.1, eq_zero_of_mem_rimZeros hw⟩).image _
  match k with
  | 0 => exact finite_range _
  | 1 => exact h 1
  | 2 => exact h (-1)
  | 3 => exact finite_range _
  | (_ + 4) => exact finite_empty

theorem newZeros_subset {x : M} (hx : x ∈ B.newZeros) : ∃ k, x ∈ B.zerosOf k := by
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
  rcases hz with (rfl | rfl) | ⟨w, ⟨hw, h0⟩, rfl⟩
  · exact ⟨0, i, rfl⟩
  · exact ⟨3, i, rfl⟩
  · obtain ⟨σ, hσ, h⟩ := (B.isTurning i).linear w hw h0
    rcases hσ with rfl | rfl
    · exact ⟨1, mem_iUnion.2 ⟨i, w, ⟨hw, h⟩, rfl⟩⟩
    · exact ⟨2, mem_iUnion.2 ⟨i, w, ⟨hw, h⟩, rfl⟩⟩

theorem mem_box_rim {w : ℂ} (hw : ‖w‖ = 1) : (w, (0 : ℝ)) ∈ box B.thickness :=
  ⟨by rw [normSq_eq_norm_sq, hw]; linarith [B.thickness_pos], by norm_num⟩

theorem mem_box_axis {t : ℝ} (ht : t ∈ Icc (-2) 2) : ((0 : ℂ), t) ∈ box B.thickness :=
  ⟨by rw [normSq_zero]; linarith [B.thickness_pos], ht⟩

theorem isLinearZero_source (i : Fin N) : IsLinearZero B.newField (B.point i (0, 1)) 0 := by
  have h := B.isLinearZero_point i (k := 0) (Nat.zero_le _) (L := sourceMap)
    (sourceMap_zero ▸ B.mem_box_axis (by norm_num)) (by
      filter_upwards [contDiff_denominator.continuous.continuousAt.eventually_ne
        (show denominator 0 ≠ 0 by simp [denominator_zero])] with y hy using
          contDiffAt_sourceMap hy)
    bijective_fderiv_sourceMap
    (fderiv_sourceMap_linField B.thickness_pos (B.isTurning i).eventually_eq_zero)
  rwa [sourceMap_zero] at h

theorem isLinearZero_rim (i : Fin N) {w : ℂ} (hw : w ∈ rimZeros (B.turning i) 1) :
    IsLinearZero B.newField (B.point i (w, 0)) 1 := by
  have h := B.isLinearZero_point i (k := 1) (by norm_num) (L := rimMap w)
    (rimMap_zero w ▸ B.mem_box_rim hw.1) (by
      have h1 : ∀ l, ∀ᶠ y : Space in 𝓝 0, y l ≠ 1 := fun l =>
        (contDiff_coordinate l).continuous.continuousAt.eventually_ne (by simp)
      filter_upwards [h1 0, h1 1] with y h2 h3 using contDiffAt_rimMap w h2 h3)
    (bijective_fderiv_rimMap (norm_ne_zero_iff.1 (by rw [hw.1]; exact one_ne_zero)))
    (fderiv_rimMap_linField B.thickness_pos (B.isTurning i) hw.1 (by simpa using hw.2))
  rwa [rimMap_zero] at h

/-- **The zeros are linear.** -/
theorem isLinearZero {k : ℕ} {x : M} (hx : x ∈ B.zerosOf k) : IsLinearZero B.newField x k := by
  have hn : (fun y => -B.reverse.newField y) = B.newField := funext fun y => by
    rw [B.newField_reverse, neg_neg]
  match k, hx with
  | 0, ⟨i, hi⟩ => exact hi ▸ B.isLinearZero_source i
  | 1, hx =>
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
    exact B.isLinearZero_rim i hw
  | 2, hx =>
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
    have h := (B.reverse.isLinearZero_rim i (w := w) (by
      rw [show B.reverse.turning i = fun z => -B.turning i z from rfl, rimZeros_neg]
      exact hw)).neg
    rwa [hn, B.point_reverse, neg_zero] at h
  | 3, ⟨i, hi⟩ =>
    have h := (B.reverse.isLinearZero_source i).neg
    rw [hn, B.point_reverse] at h
    exact hi ▸ h

theorem reverse_newZeros : B.reverse.newZeros = B.newZeros := by
  refine iUnion_congr fun i => ?_
  have h : B.reverse.point i = fun p => B.point i (p.1, -p.2) := funext fun p => B.point_reverse i p
  rw [h]
  ext x
  constructor
  · rintro ⟨z, (rfl | rfl) | ⟨w, hw, rfl⟩, rfl⟩
    · exact ⟨(0, -1), .inl (.inr rfl), rfl⟩
    · exact ⟨(0, 1), .inl (.inl rfl), by simp⟩
    · exact ⟨(w, 0), .inr ⟨w, ⟨hw.1, neg_eq_zero.1 hw.2⟩, rfl⟩, by simp⟩
  · rintro ⟨z, (rfl | rfl) | ⟨w, hw, rfl⟩, rfl⟩
    · exact ⟨(0, -1), .inl (.inr rfl), by simp⟩
    · exact ⟨(0, 1), .inl (.inl rfl), rfl⟩
    · exact ⟨(w, 0), .inr ⟨w, ⟨hw.1, neg_eq_zero.2 hw.2⟩, rfl⟩, by simp⟩

end FlowBoxes

section Closed

variable {M : ClosedOrientedManifold 3} {N : ℕ} (B : FlowBoxes M.carrier N)

namespace FlowBoxes

variable {B} (h : B.Settles) (h' : B.reverse.Settles)

theorem field_eq_zero_of_mem_newZeros {x : M.carrier} (hx : x ∈ B.newZeros) : B.newField x = 0 := by
  obtain ⟨k, hk⟩ := B.newZeros_subset hx
  exact (B.isLinearZero hk).field_eq_zero

include h in
theorem exists_tendsto_atTop {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField)
    (x : M.carrier) : ∃ p, B.newField p = 0 ∧ Tendsto (fun t => ψ t x) atTop (𝓝 p) := by
  obtain ⟨q, hq, h1⟩ := B.exists_tendsto hψ h.exists_enters h.not_passes x
  exact ⟨q, field_eq_zero_of_mem_newZeros hq, h1⟩

include h' in
theorem exists_tendsto_atBot {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField)
    (x : M.carrier) : ∃ p, B.newField p = 0 ∧ Tendsto (fun t => ψ t x) atBot (𝓝 p) := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  obtain ⟨q, hq, h1⟩ := B.reverse.exists_tendsto (hn ▸ hψ.reverse) h'.exists_enters h'.not_passes x
  refine ⟨q, field_eq_zero_of_mem_newZeros (B.reverse_newZeros ▸ hq), ?_⟩
  exact (h1.comp tendsto_neg_atBot_atTop).congr fun t => by simp

include h in
theorem exists_mem_zerosOf {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField)
    {x : M.carrier} (hx : B.newField x = 0) : ∃ k, x ∈ B.zerosOf k := by
  obtain ⟨q, hq, h1⟩ := B.exists_tendsto hψ h.exists_enters h.not_passes x
  have h2 : ∀ t, ψ t x = x := fun t => hψ.eq_self_of_field_eq_zero B.contMDiff_newField hx t
  simp only [h2] at h1
  exact B.newZeros_subset (tendsto_nhds_unique h1 tendsto_const_nhds ▸ hq)

/-- **The flow with linear zeros** made from a flow with boxes. -/
def toLinearZeroFlow : LinearZeroFlow M where
  field := B.newField
  flow := (exists_isFlowOf B.contMDiff_newField).choose
  zeros k := (B.finite_zerosOf k).toFinset
  isFlow := (exists_isFlowOf B.contMDiff_newField).choose_spec
  contMDiff_field := B.contMDiff_newField
  isLinearZero k p hp := B.isLinearZero ((B.finite_zerosOf k).mem_toFinset.1 hp)
  exists_mem_zeros x hx := by
    simp only [Set.Finite.mem_toFinset]
    exact exists_mem_zerosOf h (exists_isFlowOf B.contMDiff_newField).choose_spec hx
  exists_tendsto_atBot := exists_tendsto_atBot h' (exists_isFlowOf B.contMDiff_newField).choose_spec
  exists_tendsto_atTop := exists_tendsto_atTop h (exists_isFlowOf B.contMDiff_newField).choose_spec

end FlowBoxes

end Closed

end FurtherProofs.TautFoliation.RimField

end
