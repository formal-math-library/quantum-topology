/-
A punctured surface retracts onto the complement of an open disc around the puncture.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic

/-!
# Puncturing and cutting out a disc

Away from the centre the closed unit disc of an embedded plane is pushed along the rays onto its
rim.  So the complement of the centre retracts onto the complement of the open disc, by a
deformation that moves the points of the disc inside the disc and no other point.

## Main results

* `FloerTheory.AbsoluteGrading.exists_retraction_compl_centre`: the retraction.
-/

open Set Function Metric Topology
open scoped unitInterval

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **The punctured space retracts onto the complement of the open disc.**  The deformation fixes
what lies outside the open disc, and the retraction carries the closed disc to its rim. -/
theorem exists_retraction_compl_centre {Y A : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace A] {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsOpenEmbedding D) (ι : C(A, Y))
    (hι : IsEmbedding ι) (hrange : range ι = (D '' ball 0 1)ᶜ) :
    ∃ (ι' : C(A, ↥({D 0}ᶜ : Set Y))) (r : C(↥({D 0}ᶜ : Set Y), A)),
      (∀ a, (ι' a : Y) = ι a) ∧ (∀ a, r (ι' a) = a) ∧
      (∀ y : ↥({D 0}ᶜ : Set Y), (y : Y) ∉ D '' ball 0 1 → ι (r y) = y) ∧
      (∀ y : ↥({D 0}ᶜ : Set Y), (y : Y) ∈ D '' closedBall 0 1 → ι (r y) ∈ D '' sphere 0 1) ∧
      ∀ a, (ι'.comp r).HomotopicRel (ContinuousMap.id _) {ι' a} := by
  have hne : ∀ a, ι a ≠ D 0 := fun a e => by
    have h : ι a ∈ (D '' ball 0 1)ᶜ := hrange ▸ mem_range_self a
    exact h ⟨0, mem_ball_self one_pos, e.symm⟩
  let ι' : C(A, ↥({D 0}ᶜ : Set Y)) := ⟨fun a => ⟨ι a, hne a⟩, ι.continuous.subtype_mk _⟩
  -- the push along the rays
  let Q : I × ↥({D 0}ᶜ : Set Y) → Y := fun p =>
    open Classical in if (p.2 : Y) ∈ D '' closedBall 0 1 then
      D (((1 - (p.1 : ℝ)) + p.1 * ‖invFun D (p.2 : Y)‖⁻¹) • invFun D (p.2 : Y))
    else p.2
  have hinv : ∀ v, invFun D (D v) = v := fun v => leftInverse_invFun hD.injective v
  have hQin : ∀ (t : I) (y : ↥({D 0}ᶜ : Set Y)) (v), ‖v‖ ≤ 1 → (y : Y) = D v →
      Q (t, y) = D (((1 - (t : ℝ)) + t * ‖v‖⁻¹) • v) := fun t y v hv e => by
    have h : (y : Y) ∈ D '' closedBall 0 1 := ⟨v, mem_closedBall_zero_iff.2 hv, e.symm⟩
    simp only [Q, if_pos h, e, hinv]
  have hQout : ∀ (t : I) (y : ↥({D 0}ᶜ : Set Y)), (y : Y) ∉ D '' ball 0 1 → Q (t, y) = y := by
    intro t y hy
    by_cases h : (y : Y) ∈ D '' closedBall 0 1
    · obtain ⟨v, hv, e⟩ := h
      have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun hlt => hy ⟨v, mem_ball_zero_iff.2 hlt, e⟩)
      rw [hQin t y v hv1.le e.symm, hv1, inv_one, mul_one, sub_add_cancel, one_smul, e]
    · exact if_neg h
  have hv0 : ∀ (y : ↥({D 0}ᶜ : Set Y)) (v), (y : Y) = D v → v ≠ 0 := fun y v e hv =>
    y.2 (by rw [mem_singleton_iff, e, hv])
  have hC : Continuous Q := by
    rw [← continuousOn_univ]
    have hcl : IsClosed (D '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image hD.continuous).isClosed
    have hop : IsOpen (D '' ball 0 1) := hD.isOpenMap _ isOpen_ball
    have hu : (univ : Set (I × ↥({D 0}ᶜ : Set Y))) =
        (fun p => (p.2 : Y)) ⁻¹' (D '' closedBall 0 1) ∪
          (fun p => (p.2 : Y)) ⁻¹' (D '' ball 0 1)ᶜ := by
      refine (eq_univ_of_forall fun p => ?_).symm
      by_cases h : (p.2 : Y) ∈ D '' ball 0 1
      · exact .inl (image_mono ball_subset_closedBall h)
      · exact .inr h
    rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl.preimage (by fun_prop))
      (hop.isClosed_compl.preimage (by fun_prop))
    · have hcont : ContinuousOn (invFun D) (range D) := by
        rw [hD.isEmbedding.isInducing.continuousOn_iff]
        exact continuousOn_id.congr fun x hx => invFun_eq hx
      have h1 : ContinuousOn (fun p : I × ↥({D 0}ᶜ : Set Y) => invFun D (p.2 : Y))
          ((fun p => (p.2 : Y)) ⁻¹' (D '' closedBall 0 1)) :=
        hcont.comp (by fun_prop) fun p hp => image_subset_range _ _ hp
      have h2 : ∀ p ∈ (fun p : I × ↥({D 0}ᶜ : Set Y) => (p.2 : Y)) ⁻¹' (D '' closedBall 0 1),
          ‖invFun D (p.2 : Y)‖ ≠ 0 := by
        rintro p ⟨v, -, e⟩
        change D v = (p.2 : Y) at e
        rw [← e, hinv, norm_ne_zero_iff]
        exact hv0 p.2 v e.symm
      refine (hD.continuous.comp_continuousOn
        ((((continuousOn_const (c := (1 : ℝ))).sub
          (continuous_subtype_val.comp continuous_fst).continuousOn).add
          ((continuous_subtype_val.comp continuous_fst).continuousOn.mul (h1.norm.inv₀ h2))).smul
            h1)).congr fun p hp => ?_
      exact if_pos hp
    · exact (by fun_prop : Continuous fun p : I × ↥({D 0}ᶜ : Set Y) => (p.2 : Y)).continuousOn.congr
        fun p hp => hQout p.1 p.2 hp
  have hne' : ∀ p, Q p ∈ ({D 0}ᶜ : Set Y) := fun p => by
    by_cases h : (p.2 : Y) ∈ D '' ball 0 1
    · obtain ⟨v, hv, e⟩ := h
      rw [mem_compl_iff, mem_singleton_iff, hQin p.1 p.2 v (mem_ball_zero_iff.1 hv).le e.symm]
      intro h0
      have hn := norm_pos_iff.2 (hv0 p.2 v e.symm)
      rcases smul_eq_zero.1 (hD.injective h0) with h1 | h1
      · have h2 := inv_pos.2 hn
        have h3 := one_le_inv₀ hn |>.2 (mem_ball_zero_iff.1 hv).le
        nlinarith [p.1.2.1, p.1.2.2]
      · exact hv0 p.2 v e.symm h1
    · rw [hQout p.1 p.2 h]
      exact p.2.2
  -- the end of the push
  have hend : ∀ y, Q (1, y) ∈ range ι := fun y => by
    rw [hrange]
    by_cases h : (y : Y) ∈ D '' ball 0 1
    · obtain ⟨v, hv, e⟩ := h
      rw [hQin 1 y v (mem_ball_zero_iff.1 hv).le e.symm]
      rintro ⟨w, hw, e'⟩
      rw [hD.injective e', mem_ball_zero_iff, Icc.coe_one, sub_self, zero_add, one_mul,
        norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 y v e.symm))] at hw
      exact lt_irrefl _ hw
    · rw [hQout 1 y h]
      exact h
  let e := hι.toHomeomorph
  let r : C(↥({D 0}ᶜ : Set Y), A) :=
    ⟨fun y => e.symm ⟨Q (1, y), hend y⟩, e.symm.continuous.comp
      ((hC.comp (by fun_prop)).subtype_mk _)⟩
  have hr : ∀ y, ι (r y) = Q (1, y) := fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨Q (1, y), hend y⟩)
  have hout : ∀ a, (ι' a : Y) ∉ D '' ball 0 1 := fun a => by
    have h : ι a ∈ (D '' ball 0 1)ᶜ := hrange ▸ mem_range_self a
    exact h
  refine ⟨ι', r, fun a => rfl, fun a => hι.injective ((hr _).trans (hQout 1 _ (hout a))),
    fun y hy => (hr y).trans (hQout 1 y hy), fun y hy => ?_, fun a => ?_⟩
  · obtain ⟨v, hv, e⟩ := hy
    refine ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 y v e.symm))]
    · rw [hr, hQin 1 y v (mem_closedBall_zero_iff.1 hv) e.symm]
      simp
  · exact ⟨ContinuousMap.HomotopyRel.symm
      { toFun := fun p => ⟨Q p, hne' p⟩
        continuous_toFun := hC.subtype_mk _
        map_zero_left := fun y => Subtype.ext (by
          by_cases h : (y : Y) ∈ D '' ball 0 1
          · obtain ⟨v, hv, e⟩ := h
            show Q (0, y) = y
            rw [hQin 0 y v (mem_ball_zero_iff.1 hv).le e.symm]
            simp [e]
          · exact hQout 0 y h)
        map_one_left := fun y => Subtype.ext (hr y).symm
        prop' := fun t y hy => by
          rw [mem_singleton_iff.1 hy]
          exact Subtype.ext (hQout t _ (hout a)) }⟩

end FloerTheory.AbsoluteGrading
