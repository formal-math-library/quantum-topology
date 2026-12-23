/-
Cylindrical structures lifted from the cotangent bundle of the sphere.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StructurePath
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.Foot

/-!
# Structures lifted from the cotangent bundle of the sphere

A cylindrical structure that is lifted from the cotangent bundle of the sphere is invariant under
the Reeb flow on the contact planes.  So it is determined by its values on the planes through the
origin.

## Main definitions

* `KnotContact.IsLineStructure J`: the structure is carried by the flow.

## Main results

* `KnotContact.IsCylindrical.isLineStructure`, `KnotContact.IsLineStructure.apply_reebFlow`: this is
  invariance on the contact planes.
* `KnotContact.IsLineStructure.eq_flowStructure`: the structure is the lift of the round one where
  it is standard on the planes.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

open StructureModels (standard standard_apply)

variable {J : Phase → Phase →L[ℝ] Phase} {x : Phase} {v w : Space} (σ τ : ℝ)

/-- A cylindrical structure in components. -/
theorem IsCylindrical.exists_apply_frameVector (hJ : IsCylindrical J) (hx : x.2 ≠ 0)
    (hv : ⟪direction x, v⟫ = 0) (hw : ⟪direction x, w⟫ = 0) :
    ∃ v' w' : Space, ⟪direction x, v'⟫ = 0 ∧ ⟪direction x, w'⟫ = 0 ∧
      ∀ σ τ, J x (frameVector x σ τ v w) = frameVector x τ (-σ) v' w' := by
  obtain ⟨v', w', hv', hw', h⟩ := (mem_contactSpace_iff_frameVector hx).1
    (hJ.mapsTo_contact x hx _ ((mem_contactSpace_iff_frameVector hx).2 ⟨v, w, hv, hw, rfl⟩))
  have h0 : J x (0, x.2) = (direction x, 0) := hJ.apply_radial x hx
  have h1 : J x (direction x, 0) = -(0, x.2) := by rw [← h0, hJ.apply_apply x hx]
  refine ⟨v', w', hv', hw', fun σ τ => ?_⟩
  have h2 (σ τ : ℝ) (v w : Space) : frameVector x σ τ v w =
      σ • ((direction x, 0) : Phase) + τ • ((0, x.2) : Phase) + frameVector x 0 0 v w := by
    rw [← norm_smul_direction hx]
    refine Prod.ext ?_ ?_ <;> simp [frameVector, norm_smul_direction hx]
    rw [smul_comm, norm_smul_direction hx]
  rw [h2, map_add, map_add, map_smul, map_smul, h0, h1, ← h, h2 τ]
  module

theorem flowMap_frameVector (hx : x.2 ≠ 0) (hw : ⟪direction x, w⟫ = 0) (s : ℝ) :
    flowMap s x (frameVector x σ τ v w) = frameVector x σ τ (v + (s * level x) • w) w := by
  have h0 := norm_ne_zero_iff.2 hx
  have h1 : ⟪x.2, x.1⟫ = ‖x.2‖ * level x := by
    rw [level, real_inner_comm, ← real_inner_smul_right, norm_smul_direction hx]
  have h2 : ⟪x.2, ‖x.2‖ • (τ • direction x + w)⟫ = ‖x.2‖ ^ 2 * τ := by
    nth_rw 1 [← norm_smul_direction hx]
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hw,
      real_inner_self_eq_norm_sq, norm_direction hx]
    ring
  have h3 : τ • x.2 = (τ * ‖x.2‖) • direction x := by rw [mul_smul, norm_smul_direction hx]
  rw [flowMap_apply, flowShear_apply, frameVector, h2, h1, inv_mul_cancel_left₀ (pow_ne_zero 2 h0),
    h3, frameVector]
  refine Prod.ext ?_ rfl
  match_scalars <;> field_simp
  ring

theorem frameVector_inj (hx : x.2 ≠ 0) {v' w' : Space}
    (h : frameVector x σ τ v w = frameVector x σ τ v' w') : v = v' ∧ w = w' := by
  rw [frameVector, frameVector, Prod.mk.injEq] at h
  exact ⟨add_left_cancel h.1,
    add_left_cancel (smul_right_injective _ (norm_ne_zero_iff.2 hx) h.2)⟩

/-- The point on the line through `x` next to the origin, with the same covector. -/
def lowest (x : Phase) : Phase :=
  (foot x, x.2)

/-- The structure is cylindrical and carried by the Reeb flow from the planes through the origin. -/
structure IsLineStructure (J : Phase → Phase →L[ℝ] Phase) : Prop where
  cylindrical : IsCylindrical J
  apply_flowMap : ∀ x : Phase, x.2 ≠ 0 → ∀ v, J x (flowMap 1 x v) = flowMap 1 x (J (lowest x) v)

/-- A cylindrical structure that is invariant under the Reeb flow on the contact planes is carried
by the flow. -/
theorem IsCylindrical.isLineStructure (hJ : IsCylindrical J)
    (h : ∀ (τ : ℝ) (x : Phase), ‖x.2‖ = 1 → ∀ v ∈ contactSpace x,
      J (reebFlow τ x) (reebFlow τ v) = reebFlow τ (J x v)) : IsLineStructure J := by
  refine ⟨hJ, fun x hx X => ?_⟩
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  obtain ⟨v', w', hv', hw', h1⟩ := hJ.exists_apply_frameVector (x := lowest x) hx hv hw
  have hn := norm_direction hx
  have hr := norm_pos_iff.2 hx
  have hd : direction (x.1, direction x) = direction x := by simp [direction, norm_smul, hx]
  have hl : ⟪direction x, v + level x • w⟫ = 0 := by
    simp [inner_add_right, real_inner_smul_right, hv, hw]
  obtain ⟨v'', w'', -, -, h2⟩ := hJ.exists_apply_frameVector hx hl hw
  have h3 : J (foot x, direction x) (v, w) = (v', w') := by
    have h4 := hJ.apply_scale (lowest x) ‖x.2‖⁻¹ hx (inv_pos.2 hr) (frameVector (lowest x) 0 0 v w)
    rw [h1] at h4
    simpa [frameVector, lowest, hr.ne', direction] using h4
  have h4 := h (level x) (foot x, direction x) hn (v, w) ⟨hv, hw⟩
  rw [h3] at h4
  have h5 := hJ.apply_scale (x.1, direction x) ‖x.2‖ (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)) hr
    (v + level x • w, w)
  rw [show (x.1, direction x) = reebFlow (level x) (foot x, direction x) by simp [reebFlow, foot],
    show (v + level x • w, w) = reebFlow (level x) (v, w) from rfl, h4] at h5
  have h6 : reebFlow (level x) (foot x, direction x) = (x.1, direction x) := by
    simp [reebFlow, foot]
  have h7 : frameVector x 0 0 v'' w'' = frameVector x 0 0 (v' + level x • w') w' := by
    have h8 := h2 0 0
    rw [neg_zero] at h8
    rw [← h8]
    simpa [norm_smul_direction hx, frameVector, reebFlow, foot] using h5
  have h8 : J (lowest x) (frameVector x σ τ v w) = frameVector x τ (-σ) v' w' := h1 σ τ
  rw [h8, flowMap_frameVector _ _ hx hw, flowMap_frameVector _ _ hx hw', one_mul, h2]
  obtain ⟨rfl, rfl⟩ := frameVector_inj 0 0 hx h7
  rfl

theorem level_lowest (hx : x.2 ≠ 0) : level (lowest x) = 0 :=
  (real_inner_comm _ _).trans (inner_direction_foot hx)

/-- The lift of the structure of the round sphere. -/
theorem isLineStructure_flowStructure : IsLineStructure flowStructure := by
  refine ⟨isCylindrical_flowStructure, fun x hx X => ?_⟩
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  have h1 : ⟪direction x, v + (1 * level x) • w⟫ = 0 := by
    simp [inner_add_right, real_inner_smul_right, hv, hw]
  have h2 : flowStructure (lowest x) (frameVector x σ τ v w) = frameVector x τ (-σ) w (-v) := by
    refine (flowStructure_frameVector (x := lowest x) hx σ τ hv hw).trans ?_
    rw [level_lowest hx]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_smul,
      zero_smul, sub_zero, zero_sub]
    rfl
  rw [h2, flowMap_frameVector _ _ hx hw, flowStructure_frameVector hx _ _ h1 hw,
    flowMap_frameVector _ _ hx (by rw [inner_neg_right, hv, neg_zero])]
  congr 1 <;> module

namespace IsLineStructure

/-- A structure that is standard at long covectors of the sphere is the lift of the round one over
them. -/
theorem eq_flowStructure (hJ : IsLineStructure J) (hx : x.2 ≠ 0)
    (h : ∀ v, J (lowest x) v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) : J x = flowStructure x := by
  have h1 : flowStructure (lowest x) = J (lowest x) := ContinuousLinearMap.ext fun v => by
    have h2 (s : ℝ) (v : Phase) : flowMap s (lowest x) v = v := by
      obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx v
      refine (flowMap_frameVector (x := lowest x) σ τ hx hw s).trans ?_
      rw [level_lowest hx, mul_zero, zero_smul, add_zero]
      rfl
    rw [h, flowStructure, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, h2,
      standard_apply]
    rfl
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← flowMap_flowMap 1 x v, hJ.apply_flowMap x hx,
    isLineStructure_flowStructure.apply_flowMap x hx, h1]

end IsLineStructure

/-- On the contact planes the structure is invariant under the Reeb flow. -/
theorem IsLineStructure.apply_reebFlow (hJ : IsLineStructure J) (τ : ℝ) (hx : ‖x.2‖ = 1) {v : Phase}
    (hv : v ∈ contactSpace x) : J (reebFlow τ x) (reebFlow τ v) = reebFlow τ (J x v) := by
  have h0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
  have h1 {y v : Phase} (hy : y.2 = x.2) (hv : ⟪x.2, v.2⟫ = 0) :
      flowMap 1 y v = reebFlow ⟪x.2, y.1⟫ v := by
    rw [flowMap_apply, flowShear_apply, hy, hx, hv]
    simp [reebFlow]
  have h2 {y v : Phase} (hy : y.2 = x.2) (hl : lowest y = lowest x) (hv : v ∈ contactSpace x) :
      J y (reebFlow ⟪x.2, y.1⟫ v) = reebFlow ⟪x.2, y.1⟫ (J (lowest x) v) := by
    have h3 := hJ.apply_flowMap y (hy ▸ h0) v
    rwa [h1 hy hv.2, hl, h1 hy (hJ.cylindrical.mapsTo_contact (lowest x) h0 v hv).2] at h3
  have hadd (s t : ℝ) (v : Phase) : reebFlow s (reebFlow t v) = reebFlow (s + t) v := by
    refine Prod.ext ?_ rfl
    change v.1 + t • v.2 + s • v.2 = v.1 + (s + t) • v.2
    module
  have hu : reebFlow (-⟪x.2, x.1⟫) v ∈ contactSpace x := by
    refine ⟨?_, hv.2⟩
    change ⟪x.2, v.1 + _ • v.2⟫ = 0
    rw [inner_add_right, real_inner_smul_right, hv.1, hv.2, mul_zero, add_zero]
  have hl : lowest (reebFlow τ x) = lowest x := by
    refine Prod.ext ?_ rfl
    simp [lowest, foot, level, direction, reebFlow, hx, inner_add_left, real_inner_smul_left,
      add_smul]
  have h4 := h2 rfl rfl hu
  have h5 := h2 (y := reebFlow τ x) rfl hl hu
  have h6 : ⟪x.2, (reebFlow τ x).1⟫ = τ + ⟪x.2, x.1⟫ := by
    simp [reebFlow, inner_add_right, real_inner_smul_right, hx, add_comm]
  rw [hadd, add_neg_cancel, show reebFlow 0 v = v by simp [reebFlow]] at h4
  rwa [h6, hadd, add_neg_cancel_right, ← hadd, ← h4] at h5

end KnotContact

end
