/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.GenusZero.AxialMap
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Legs

/-!
# Discs with two holes on the real axis

A disc with two disjoint round holes on the real axis is the standard pair of pants, moved along
the axis.  A star in it becomes the standard tripod.

## Main result

* `FurtherNotions.LegoGraph.exists_isModelMap_star`: the pair of pants and its tripod.
-/

open Set Metric Surface Surface.Planar BordismPresentation

noncomputable section

namespace FurtherNotions.LegoGraph

variable {R : ℝ} {a : Finset ℂ}

/-- A disc with two holes on the real axis is the image of the standard pair of pants under a
homeomorphism of the plane which keeps the lower half plane. -/
theorem exists_isModelMap_row (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) (h2 : a.card = 2) :
    ∃ T : ℂ ≃ₜ ℂ, IsModelMap T R a ∧ ∀ z, (T z).im < 0 ↔ z.im < 0 := by
  obtain ⟨x, y, hxy, rfl⟩ : ∃ x y : ℝ, x < y ∧ a = {(x : ℂ), (y : ℂ)} := by
    obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.1 h2
    have hx : ((x.re : ℝ) : ℂ) = x := Complex.ext rfl (by simp [(ha x (by simp)).1])
    have hy : ((y.re : ℝ) : ℂ) = y := Complex.ext rfl (by simp [(ha y (by simp)).1])
    rcases lt_trichotomy x.re y.re with h | h | h
    · exact ⟨_, _, h, by rw [hx, hy]⟩
    · exact absurd (hx ▸ hy ▸ congrArg _ h) hne
    · exact ⟨_, _, h, by rw [hx, hy, Finset.pair_comm]⟩
  have hx := (ha x (by simp)).2
  have hy := (ha y (by simp)).2
  have hxy' : x + 1 < y := by
    have h := hd (show (x : ℂ) ∈ _ by simp) (show (y : ℂ) ∈ _ by simp)
      fun e => hxy.ne (Complex.ofReal_injective e)
    beta_reduce at h
    rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 hxy)] at h
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs] at hx hy
  have hR : 0 < R := by linarith [abs_nonneg x]
  have hrow : IsRow 0 2 ![-1, 1] fun _ => 1 / 2 := by
    refine ⟨two_pos, fun _ => by norm_num, ?_, ?_, ?_⟩
    · simp [Fin.forall_fin_two]; norm_num
    · simp [Fin.forall_fin_two]; norm_num
    · simp [Fin.forall_fin_two]; norm_num
  have hrow' : IsRow 0 R ![x, y] fun _ => 1 / 2 := by
    refine ⟨hR, fun _ => by norm_num, ?_, ?_, ?_⟩
    · simp [Fin.forall_fin_two]
      constructor <;> linarith [neg_abs_le x, neg_abs_le y]
    · simp [Fin.forall_fin_two]
      constructor <;> linarith [le_abs_self x, le_abs_self y]
    · simp [Fin.forall_fin_two]
      linarith
  obtain ⟨T, hT, hout, hhole⟩ := exists_axial_map hrow hrow'
  have himg : ∀ {A B : Set ℂ}, (∀ z, T z ∈ B ↔ z ∈ A) → T '' A = B := fun h => by
    ext w
    obtain ⟨z, rfl⟩ := T.surjective w
    rw [T.injective.mem_set_image, h]
  -- on the holes the map is a translation, outside the disc a scaling
  have hole : ∀ {c c' : ℂ}, (∀ z, ‖z - c‖ ≤ 1 / 2 → T z - c' = z - c) → ∀ z,
      (‖T z - c'‖ ≤ 1 / 2 ↔ ‖z - c‖ ≤ 1 / 2) ∧ (‖T z - c'‖ < 1 / 2 ↔ ‖z - c‖ < 1 / 2) := by
    intro c c' h z
    have h' : ‖T z - c'‖ ≤ 1 / 2 → T z - c' = z - c := fun hz => by
      have e := h (c + (T z - c')) (by simpa using hz)
      rw [add_sub_cancel_left, sub_left_inj] at e
      exact eq_sub_of_add_eq' (T.injective e)
    constructor
    · exact ⟨fun hz => h' hz ▸ hz, fun hz => (h z hz).symm ▸ hz⟩
    · exact ⟨fun hz => h' hz.le ▸ hz, fun hz => (h z hz.le).symm ▸ hz⟩
  have hl : ∀ z : ℂ, ‖z - -1‖ ≤ 1 / 2 → T z - x = z - -1 := fun z hz => by
    have := hhole 0 z (by simpa using hz)
    simp at this
    rw [this]
    ring
  have hr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → T z - y = z - 1 := fun z hz => by
    have := hhole 1 z (by simpa using hz)
    simp at this
    rw [this]
    ring
  have hleft := hole hl
  have hright := hole hr
  have hscale : ∀ z, 2 ≤ ‖z‖ → ‖T z‖ = R / 2 * ‖z‖ := fun z hz => by
    have := hout z (by simpa using hz)
    simp at this
    rw [this, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    norm_num
  have hback : ∀ z, R ≤ ‖T z‖ → 2 ≤ ‖z‖ := fun z hz => by
    have h2 : 2 ≤ ‖((2 / R : ℝ) : ℂ) * T z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        le_div_iff₀ hR]
      linarith
    have e := hout (((2 / R : ℝ) : ℂ) * T z) (by simpa using h2)
    have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have e' : T (((2 / R : ℝ) : ℂ) * T z) = T z := by
      rw [e]
      push_cast
      field_simp
      ring
    exact T.injective e' ▸ h2
  have houter : ∀ z, (‖T z‖ ≤ R ↔ ‖z‖ ≤ 2) ∧ (‖T z‖ < R ↔ ‖z‖ < 2) := fun z => by
    constructor
    · rw [← not_lt, ← not_lt, not_iff_not]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hscale z (hback z h.le)] at h
        nlinarith
      · rw [hscale z h.le]
        nlinarith
    · rw [← not_le, ← not_le, not_iff_not]
      refine ⟨hback z, fun h => ?_⟩
      rw [hscale z h]
      nlinarith
  have hbij : ∀ {A B : Set ℂ}, (∀ z, T z ∈ B ↔ z ∈ A) → BijOn T A B := fun h =>
    himg h ▸ T.injective.injOn.bijOn_image
  refine ⟨T, ⟨T.continuous.continuousOn, hbij fun z => ?_, hbij fun z => ?_,
    fun z _ => hT.orientation z, fun C hC => ?_, fun p hp => ?_⟩, fun z => ?_⟩
  · simp only [holedDisc, pantsHoles, mem_sdiff, mem_closedBall_zero_iff, mem_iUnion,
      mem_ball_iff_norm, Finset.mem_insert, Finset.mem_singleton, exists_prop, exists_eq_or_imp,
      exists_eq_left, (houter z).1, (hleft z).2, (hright z).2]
  · simp only [openHoledDisc, pantsHoles, mem_sdiff, mem_ball_zero_iff, mem_iUnion,
      mem_closedBall_iff_norm, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      exists_eq_or_imp, exists_eq_left, (houter z).2, (hleft z).1, (hright z).1]
  · have hs : ∀ {c c' : ℂ} {r r' : ℝ}, (∀ z, (‖T z - c'‖ ≤ r' ↔ ‖z - c‖ ≤ r) ∧
        (‖T z - c'‖ < r' ↔ ‖z - c‖ < r)) → T '' sphere c r = sphere c' r' := fun h =>
      himg fun z => by
        rw [mem_sphere_iff_norm, mem_sphere_iff_norm, eq_iff_le_not_lt, eq_iff_le_not_lt, (h z).1,
          (h z).2]
    rcases GenusZero.mem_pantsCircles.1 hC with rfl | rfl | rfl
    · rw [hs (c' := 0) (r' := R) fun z => by simpa using houter z]
      exact mem_insert _ _
    · rw [hs hleft]
      exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
    · rw [hs hright]
      exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
  · rw [PantsModel.vertices_eq] at hp
    rcases hp with rfl | rfl | rfl
    · refine Or.inl ?_
      have := hout outerPoint (by simp [outerPoint])
      simp [outerPoint] at this
      rw [outerPoint, neg_mul, this]
      ring
    · refine Or.inr ⟨x, by simp, ?_⟩
      have := hl leftPoint (by
        rw [leftPoint, show (-1 : ℂ) - Complex.I / 2 - -1 = -(Complex.I / 2) by ring]
        simp)
      rw [sub_eq_iff_eq_add.1 this, leftPoint]
      ring
    · refine Or.inr ⟨y, by simp, ?_⟩
      have := hr rightPoint (by simp [rightPoint])
      rw [sub_eq_iff_eq_add.1 this, rightPoint]
      ring
  · rw [← sign_eq_neg_one_iff, hT.sign_im, sign_eq_neg_one_iff]

/-- **The star of a disc with two holes.**  A disc with two holes on the real axis is the image of
the standard pair of pants, under a map which carries the standard tripod onto a given star. -/
theorem exists_isModelMap_star (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) (h2 : a.card = 2) {v : ℂ} (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) : ∃ σ : ℂ → ℂ, IsModelMap σ R a ∧
      (fun s => σ '' s) '' (segment ℝ (-Complex.I) '' vertices 2 pantsHoles) =
        segment ℝ v '' vertices R a := by
  obtain ⟨T, hT, him⟩ := exists_isModelMap_row ha hd h2
  obtain ⟨k, hk, hkL⟩ :=
    exists_homeomorph_tripod isTripod_segment (isTripod_image_symm ha hv hv' hT him)
  have hR := FurtherTheory.half_lt_of_vertex hv hv'
  have hfin : (vertices R a).Finite := (a.finite_toSet.image _).insert _
  have hvert : T '' vertices 2 pantsHoles = vertices R a := by
    refine eq_of_subset_of_ncard_le hT.mapsTo_vertices.image_subset ?_ hfin
    rw [ncard_image_of_injective _ T.injective, FurtherTheory.ncard_vertices hR fun z hz =>
      (ha z hz).1, FurtherTheory.ncard_vertices (by norm_num) fun z hz => (pantsHoles_spec z hz).1,
      h2, pantsHoles, Finset.card_pair (by norm_num)]
  refine ⟨T ∘ k, hT.comp (isModelMap_of_forall_notMem hk), ?_⟩
  rw [← hvert, image_image, image_image]
  refine image_congr fun p hp => ?_
  rw [image_comp, hkL p hp, ← image_comp]
  simp

end FurtherNotions.LegoGraph
