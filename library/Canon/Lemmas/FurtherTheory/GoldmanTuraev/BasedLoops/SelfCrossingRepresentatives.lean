/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.CrossingRepresentatives
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.HalfTurn

/-!
# Paths that make half a turn, with transverse self-crossings

Every element of the fundamental group of a planar surface is that of an immersed path from the side
point to the base point that starts in the direction of the centre, ends in the opposite one, makes
half a turn clockwise or counterclockwise, as one likes, and crosses itself transversally.  So the
self-crossings of those that turn clockwise determine the self-intersection map.

## Main results

* `GoldmanTuraev.exists_isSelfTransverse_halfTurn_element`,
  `GoldmanTuraev.exists_isSelfTransverse_element`: such a path for every element.
* `GoldmanTuraev.eq_of_forall_selfCrossingSum`: at most one map is given by the self-crossings.
-/

open Filter Metric Set Topology
open scoped ContDiff unitInterval RealInnerProductSpace Real
open FurtherTheory.GoldmanTuraev (turn turn_apply_zero turn_apply_one)

noncomputable section

namespace GoldmanTuraev

open PlanarSurface

variable {n : ℕ} {P : PlanarSurface n}

/-- The direction from the base point to the centre. -/
theorem centre_sub_basePoint : P.centre - (P.basePoint : EuclideanSpace ℝ (Fin 2)) =
    P.radius • turn (P.baseAngle + π) !₂[1, 0] := by
  ext i
  fin_cases i <;> simp [basePoint, circlePoint, turn_apply_zero, turn_apply_one, Real.cos_add_pi,
    Real.sin_add_pi]

/-- This direction points into the surface at a side point nearby. -/
theorem isInward_sidePoint {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < π / 2) {r : ℝ} (hr : 0 < r) :
    P.IsInward (P.sidePoint δ) (r • turn (P.baseAngle + π) !₂[1, 0]) := by
  refine isInward_of_inner_pos (dist_sidePoint_centre δ) ?_
  have h : ⟪r • turn (P.baseAngle + π) !₂[1, 0],
      P.centre - (P.sidePoint δ : EuclideanSpace ℝ (Fin 2))⟫ = r * P.radius * Real.cos δ := by
    conv_rhs => rw [show δ = P.baseAngle - (P.baseAngle - δ) by ring, Real.cos_sub]
    simp [PiLp.inner_apply, Fin.sum_univ_two, sidePoint, circlePoint, turn_apply_zero,
      turn_apply_one, Real.cos_add_pi, Real.sin_add_pi]
    ring
  rw [h]
  have := P.radius_pos
  have := Real.cos_pos_of_mem_Ioo (x := δ) ⟨by linarith [Real.pi_pos], h1⟩
  positivity

/-- A path from the side point to the base point is homotopic to an immersed one that crosses
itself transversally, starts in the direction of the centre and ends in the opposite one, and the
velocity of which avoids one of the two directions at right angles.  Here `T` is an isometry that
gives these directions, and `ρ` the rotation number that they force. -/
private theorem exists_isSelfTransverse_of {δ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2)
    {T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hT : T !₂[1, 0] = turn (P.baseAngle + π) !₂[1, 0])
    (hρ : ∀ V : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn V (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, T.symm (V t) 0 = 0 → T.symm (V t) 1 < 0) →
      (∃ r : ℝ, 0 < r ∧ V 0 = r • turn (P.baseAngle + π) !₂[1, 0]) →
      (∃ r : ℝ, 0 < r ∧ V 1 = -(r • turn (P.baseAngle + π) !₂[1, 0])) → rotationNumber V 0 1 = ρ)
    (X : Path (P.sidePoint δ) P.basePoint) :
    ∃ γ : Path (P.sidePoint δ) P.basePoint, IsImmersedPath γ ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 0 = r • (P.centre - P.basePoint)) ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 1 = -(r • (P.centre - P.basePoint))) ∧
      rotationNumber (velocity γ) 0 1 = ρ ∧ IsSelfTransverse γ ∧ γ.Homotopic X := by
  set β := P.baseAngle + π
  set u : EuclideanSpace ℝ (Fin 2) := turn β !₂[1, 0]
  have hp : ∀ r > (0 : ℝ), P.IsInward (P.sidePoint δ) (r • u) := fun r hr =>
    isInward_sidePoint h0.le h1 hr
  have hq : ∀ r > (0 : ℝ), P.IsInward P.basePoint (r • u) := fun r hr => by
    have h := isInward_sidePoint (P := P) le_rfl (by positivity) hr
    rwa [show P.sidePoint 0 = P.basePoint from Subtype.ext (by simp [sidePoint, basePoint])] at h
  obtain ⟨c, r, s, d, hc, hr, hs, hc0, hc1, hcin, hd, hdX⟩ := exists_smooth_path (v := u) (w := u)
    (by simpa using (hp 1 one_pos).eventually) (by simpa using (hq 1 one_pos).eventually) X
  -- room around the middle of the path
  obtain ⟨μ, hμ, hμP⟩ := ((isCompact_Icc (a := (1 / 16 : ℝ)) (b := 15 / 16)).image hc.continuous
    ).exists_thickening_subset_open P.openPart.2 (image_subset_iff.2 fun t ht =>
      hcin t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨g, hg, hg0, hg1, hgc, ε, hε, hgε⟩ := exists_corrugation hc hr hs
    (T := T) (by rwa [hT]) (by rwa [hT]) hμ
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, c t + a • (g t - c t) ∈ P.openPart := by
    intro t ht a ha
    by_cases h : t ∈ Icc (1 / 16 : ℝ) (15 / 16)
    · refine hμP (mem_thickening_iff.2 ⟨c t, mem_image_of_mem _ h, ?_⟩)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt (hgc t)
    · have h : g t = c t := by
        rcases le_or_gt t (1 / 16) with h' | h'
        · exact hg0 t h'
        · exact hg1 t (not_lt.1 fun h'' => h ⟨h'.le, h''.le⟩)
      rw [h, sub_self, smul_zero, add_zero]
      exact hcin t ht
  have hg0' : ∀ t ≤ 1 / 16, g t = P.sidePoint δ + t • r • u := fun t ht => by
    rw [hg0 t ht, hc0 t (by linarith)]
  have hg1' : ∀ t, 1 - 1 / 16 ≤ t → g t = P.basePoint + (1 - t) • s • u := fun t ht => by
    rw [hg1 t (by linarith), hc1 t (by linarith)]
  obtain ⟨e, he, hed⟩ := exists_path_of_segment d hg.continuous (by simp [hg0' 0])
    (by simp [hg1' 1]) fun t ht a ha => by rw [hd]; exact hseg t ht a ha
  obtain ⟨f, γ, hf, hf0, hf1, hfg, himm, htrans, hfin, hγ, hγe⟩ :=
    exists_transverse_paths (ι := Unit) (fun _ => hp r hr) (fun _ => hq s hs) (fun _ => hg)
      (by norm_num : (0 : ℝ) < 1 / 16) (fun _ => hg0') (fun _ => hg1')
      (fun _ t ht => by simpa using hseg t ht 1 (right_mem_Icc.2 zero_le_one)) (fun _ => he) hε
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, velocity (γ ()) t = deriv (f ()) t := fun t ht =>
    velocity_eq_deriv (hf _) (hγ _) ht
  have hv0 : velocity (γ ()) 0 = r • u := (hv 0 (left_mem_Icc.2 zero_le_one)).trans (hf0 _)
  have hv1 : velocity (γ ()) 1 = -(s • u) := (hv 1 (right_mem_Icc.2 zero_le_one)).trans (hf1 _)
  have hR := P.radius_pos
  refine ⟨γ (), isImmersedPath_of_deriv_ne_zero (hf _) (hγ _) fun t ht => ?_,
    ⟨r / P.radius, by positivity, ?_⟩, ⟨s / P.radius, by positivity, ?_⟩,
    hρ _ ?_ (fun t ht => ?_) ⟨r, hr, hv0⟩ ⟨s, hs, hv1⟩, fun s t hst h => ?_,
    (hγe _).trans (hed.trans hdX)⟩
  · intro h
    simpa [h] using hgε t ht _ (hfg () t ht)
  · rw [hv0, centre_sub_basePoint, smul_smul, div_mul_cancel₀ _ hR.ne']
  · rw [hv1, centre_sub_basePoint, smul_smul, div_mul_cancel₀ _ hR.ne']
  · exact ((hf ()).continuous_deriv (by simp)).continuousOn.congr hv
  · rw [hv t ht]
    exact hgε t ht _ (hfg () t ht)
  · have hmem : ∀ s t : I, s ≠ t → γ () s = γ () t → (s : ℝ) ∈ Ioo (0 : ℝ) 1 := fun s t hst h => by
      refine mem_Ioo_of_eq (dist_sidePoint_centre δ) dist_basePoint_centre
        (fun t ht => by rw [hγ]; exact hfin () t ht) h fun hs' ht' => ?_
      have hne := sidePoint_ne_basePoint (P := P) h0 (by linarith [Real.pi_pos])
      rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
      exacts [absurd rfl hst, by simpa using hne, by simpa using hne.symm, absurd rfl hst]
    refine ⟨hmem s t hst h, localSign_ne_zero ?_⟩
    rw [hv s s.2, hv t t.2]
    refine htrans () () s (hmem s t hst h) t (hmem t s hst.symm h.symm)
      (fun _ h' => hst (Subtype.ext h')) ?_
    rw [← hγ, ← hγ]
    exact congrArg Subtype.val h

/-- **Self-transverse paths.**  A path from the side point to the base point is homotopic to an
immersed one that starts in the direction of the centre, ends in the opposite one, makes half a turn
in a given sense and crosses itself transversally. -/
theorem exists_isSelfTransverse_halfTurn {δ ρ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2)
    (hρ : ρ = -(1 / 2) ∨ ρ = 1 / 2) (X : Path (P.sidePoint δ) P.basePoint) :
    ∃ γ : Path (P.sidePoint δ) P.basePoint, IsImmersedPath γ ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 0 = r • (P.centre - P.basePoint)) ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 1 = -(r • (P.centre - P.basePoint))) ∧
      rotationNumber (velocity γ) 0 1 = ρ ∧ IsSelfTransverse γ ∧ γ.Homotopic X := by
  rcases hρ with rfl | rfl
  · exact exists_isSelfTransverse_of h0 h1 rfl (fun V => rotationNumber_eq_neg_half) X
  · refine exists_isSelfTransverse_of h0 h1 (T := reflect.trans (turn (P.baseAngle + π)))
      (congrArg (turn _) (by ext i; fin_cases i <;> simp [reflect])) (fun V hV h =>
        rotationNumber_eq_half hV fun t ht e => neg_neg_iff_pos.1 (h t ht e)) X

/-- Every element of the fundamental group is that of such a path. -/
theorem exists_isSelfTransverse_halfTurn_element {δ ρ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2)
    (hρ : ρ = -(1 / 2) ∨ ρ = 1 / 2) (x : P.Pi) :
    ∃ γ : Path (P.sidePoint δ) P.basePoint, IsImmersedPath γ ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 0 = r • (P.centre - P.basePoint)) ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 1 = -(r • (P.centre - P.basePoint))) ∧
      rotationNumber (velocity γ) 0 1 = ρ ∧ IsSelfTransverse γ ∧
      element ((P.sideArc δ).symm.trans γ) = x := by
  obtain ⟨X, rfl⟩ := exists_element_eq x
  obtain ⟨γ, himm, hv0, hv1, hrot, hself, hγ⟩ := exists_isSelfTransverse_halfTurn h0 h1 hρ
    ((P.sideArc δ).trans X)
  refine ⟨γ, himm, hv0, hv1, hrot, hself, element_congr (Path.Homotopic.Quotient.exact ?_)⟩
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hγ,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Every element of the fundamental group is that of a path of rotation number `-1/2`. -/
theorem exists_isSelfTransverse_element {δ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2) (x : P.Pi) :
    ∃ γ : Path (P.sidePoint δ) P.basePoint, IsImmersedPath γ ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 0 = r • (P.centre - P.basePoint)) ∧
      (∃ r : ℝ, 0 < r ∧ velocity γ 1 = -(r • (P.centre - P.basePoint))) ∧
      rotationNumber (velocity γ) 0 1 = -(1 / 2) ∧ IsSelfTransverse γ ∧
      element ((P.sideArc δ).symm.trans γ) = x :=
  exists_isSelfTransverse_halfTurn_element h0 h1 (.inl rfl) x

/-- **The self-crossings determine the self-intersection map**: two maps that are minus the sum over
the self-crossings, for all such paths and all small angles of the side point, are equal. -/
theorem eq_of_forall_selfCrossingSum {K : Type*} [Field K]
    {μ μ' : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ γ : Path (P.sidePoint δ) P.basePoint, IsImmersedPath γ →
      (∃ r : ℝ, 0 < r ∧ velocity γ 0 = r • (P.centre - P.basePoint)) →
      (∃ r : ℝ, 0 < r ∧ velocity γ 1 = -(r • (P.centre - P.basePoint))) →
      rotationNumber (velocity γ) 0 1 = -(1 / 2) → IsSelfTransverse γ →
        μ (element ((P.sideArc δ).symm.trans γ)) = -selfCrossingSum K γ)
    (h' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ γ : Path (P.sidePoint δ) P.basePoint, IsImmersedPath γ →
      (∃ r : ℝ, 0 < r ∧ velocity γ 0 = r • (P.centre - P.basePoint)) →
      (∃ r : ℝ, 0 < r ∧ velocity γ 1 = -(r • (P.centre - P.basePoint))) →
      rotationNumber (velocity γ) 0 1 = -(1 / 2) → IsSelfTransverse γ →
        μ' (element ((P.sideArc δ).symm.trans γ)) = -selfCrossingSum K γ) : μ = μ' := by
  obtain ⟨δ, ⟨hδ, hδ'⟩, h0, h1⟩ :=
    ((h.and h').and (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2))).exists
  funext x
  obtain ⟨γ, himm, hv0, hv1, hrot, hself, rfl⟩ := exists_isSelfTransverse_element h0 h1 x
  rw [hδ γ himm hv0 hv1 hrot hself, hδ' γ himm hv0 hv1 hrot hself]

end GoldmanTuraev

end
