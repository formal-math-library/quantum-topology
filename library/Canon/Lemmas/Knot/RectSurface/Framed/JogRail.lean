/-
The intervals of a rail with a jog.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Shift

/-!
# The intervals of a rail with a jog

Up to the period, the intervals of a rail with a jog are the three new ones and the old ones
(`IsJogSite.vertI_cases`, `IsJogSite.horI_cases`, `IsJogSite.line_cases`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℤ} {s L h w φ₀ : ℝ}
  {c' : ℝ → EuclideanSpace ℝ (Fin 3)}

theorem Ioo_vertI_shift (hr : r.IsRailOf c) {i : ℤ} {θ : ℝ}
    (hθ : θ ∈ Ioo (r.τ (2 * i)) (r.τ (2 * i + 1))) (n : ℤ) :
    θ + n * (2 * π) ∈ Ioo (r.τ (2 * (i + n * r.m))) (r.τ (2 * (i + n * r.m) + 1)) := by
  have e1 := hr.period_int (2 * i) n
  have e2 := hr.period_int (2 * i + 1) n
  rw [show 2 * i + n * (2 * r.m) = 2 * (i + n * r.m) by ring] at e1
  rw [show 2 * i + 1 + n * (2 * r.m) = 2 * (i + n * r.m) + 1 by ring] at e2
  exact ⟨by rw [e1]; linarith [hθ.1], by rw [e2]; linarith [hθ.2]⟩

theorem exists_reduce_index (hr : r.IsRailOf c) (q i : ℤ) :
    ∃ n i₀ : ℤ, q ≤ i₀ ∧ i₀ < q + r.m ∧ i + n * r.m = i₀ := by
  have hm : (0 : ℤ) < r.m := by exact_mod_cast hr.pos
  refine ⟨-((i - q) / r.m), q + (i - q) % r.m, ?_, ?_, ?_⟩
  · linarith [Int.emod_nonneg (i - q) hm.ne']
  · linarith [Int.emod_lt_of_pos (i - q) hm]
  · have := Int.ediv_mul_add_emod (i - q) r.m
    linarith

namespace IsJogSite

variable (hs : IsJogSite r c q s L h) (hr' : (jogRail r c q s L w φ₀).IsRailOf c')
include hs hr'

/-- The vertical intervals of a rail with a jog. -/
theorem vertI_cases (i : ℤ) : ∃ n : ℤ,
    ((jogRail r c q s L w φ₀).τ (2 * i) + n * (2 * π) = r.τ (2 * q) ∧
      (jogRail r c q s L w φ₀).τ (2 * i + 1) + n * (2 * π) = s + L) ∨
    ((jogRail r c q s L w φ₀).τ (2 * i) + n * (2 * π) = s + 2 * L ∧
      (jogRail r c q s L w φ₀).τ (2 * i + 1) + n * (2 * π) = r.τ (2 * q + 1)) ∨
    ∃ i₀, q < i₀ ∧ i₀ < q + r.m ∧
      (jogRail r c q s L w φ₀).τ (2 * i) + n * (2 * π) = r.τ (2 * i₀) ∧
      (jogRail r c q s L w φ₀).τ (2 * i + 1) + n * (2 * π) = r.τ (2 * i₀ + 1) := by
  obtain ⟨n, j, rfl, hj⟩ := insertJog_index r q i
  have hm : ((jogRail r c q s L w φ₀).m : ℤ) = ((r.m + 1 : ℕ) : ℤ) := rfl
  have e1 := hr'.period_int (2 * j) n
  have e2 := hr'.period_int (2 * j + 1) n
  rw [hm, show 2 * j + n * (2 * ((r.m + 1 : ℕ) : ℤ)) = 2 * (j + n * ((r.m + 1 : ℕ) : ℤ)) by ring]
    at e1
  rw [hm, show 2 * j + 1 + n * (2 * ((r.m + 1 : ℕ) : ℤ)) =
    2 * (j + n * ((r.m + 1 : ℕ) : ℤ)) + 1 by ring] at e2
  obtain ⟨j1, -, j2, j3⟩ := hs.jogRail_joints w φ₀
  refine ⟨-n, ?_⟩
  rw [e1, e2]
  push_cast
  rcases hj with rfl | ⟨j', rfl, h0, h1⟩
  · exact Or.inl ⟨by rw [hs.jogRail_start]; ring, by rw [j1]; ring⟩
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · exact Or.inr (Or.inl ⟨by rw [j2]; ring, by rw [j3]; ring⟩)
  · obtain ⟨p1, p2⟩ := IsJogSite.jogRail_vertI_old (r := r) (c := c) (s := s) (L := L) w φ₀
      h0' h1
    exact Or.inr (Or.inr ⟨j', h0', h1, by rw [p1]; ring, by rw [p2]; ring⟩)

/-- The horizontal intervals of a rail with a jog. -/
theorem horI_cases (i : ℤ) : ∃ n : ℤ,
    ((jogRail r c q s L w φ₀).τ (2 * i + 1) + n * (2 * π) = s + L ∧
      (jogRail r c q s L w φ₀).τ (2 * i + 2) + n * (2 * π) = s + 2 * L) ∨
    ∃ i₀, q ≤ i₀ ∧ i₀ < q + r.m ∧
      (jogRail r c q s L w φ₀).τ (2 * i + 1) + n * (2 * π) = r.τ (2 * i₀ + 1) ∧
      (jogRail r c q s L w φ₀).τ (2 * i + 2) + n * (2 * π) = r.τ (2 * i₀ + 2) := by
  obtain ⟨n, j, rfl, hj⟩ := insertJog_index r q i
  have hm : ((jogRail r c q s L w φ₀).m : ℤ) = ((r.m + 1 : ℕ) : ℤ) := rfl
  have e1 := hr'.period_int (2 * j + 1) n
  have e2 := hr'.period_int (2 * j + 2) n
  rw [hm, show 2 * j + 1 + n * (2 * ((r.m + 1 : ℕ) : ℤ)) =
    2 * (j + n * ((r.m + 1 : ℕ) : ℤ)) + 1 by ring] at e1
  rw [hm, show 2 * j + 2 + n * (2 * ((r.m + 1 : ℕ) : ℤ)) =
    2 * (j + n * ((r.m + 1 : ℕ) : ℤ)) + 2 by ring] at e2
  obtain ⟨j1, j2, -, -⟩ := hs.jogRail_joints w φ₀
  refine ⟨-n, ?_⟩
  rw [e1, e2]
  push_cast
  rcases hj with rfl | ⟨j', rfl, h0, h1⟩
  · exact Or.inl ⟨by rw [j1]; ring, by rw [j2]; ring⟩
  · obtain ⟨p1, p2⟩ := IsJogSite.jogRail_horI_old (r := r) (c := c) (s := s) (L := L) w φ₀ h0 h1
    exact Or.inr ⟨j', h0, h1, by rw [p1]; ring, by rw [p2]; ring⟩

/-- The joints of a rail with a jog. -/
theorem joint_cases (i : ℤ) : ∃ n : ℤ,
    (jogRail r c q s L w φ₀).τ i + n * (2 * π) = s + L ∨
    (jogRail r c q s L w φ₀).τ i + n * (2 * π) = s + 2 * L ∨
    ∃ i₀, (jogRail r c q s L w φ₀).τ i + n * (2 * π) = r.τ i₀ := by
  rcases Int.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul]
    obtain ⟨n, ⟨e, -⟩ | ⟨e, -⟩ | ⟨i₀, -, -, e, -⟩⟩ := hs.vertI_cases hr' j
    exacts [⟨n, Or.inr (Or.inr ⟨_, e⟩)⟩, ⟨n, Or.inr (Or.inl e)⟩, ⟨n, Or.inr (Or.inr ⟨_, e⟩)⟩]
  · obtain ⟨n, ⟨e, -⟩ | ⟨i₀, -, -, e, -⟩⟩ := hs.horI_cases hr' j
    exacts [⟨n, Or.inl e⟩, ⟨n, Or.inr (Or.inr ⟨_, e⟩)⟩]

/-- An old horizontal interval is a new one. -/
theorem exists_horI_of_old {i : ℤ} {θ : ℝ} (hθ : θ ∈ Ioo (r.τ (2 * i + 1)) (r.τ (2 * i + 2))) :
    ∃ i', θ ∈ Ioo ((jogRail r c q s L w φ₀).τ (2 * i' + 1))
      ((jogRail r c q s L w φ₀).τ (2 * i' + 2)) := by
  obtain ⟨n, i₀, h0, h1, rfl⟩ := exists_reduce_index hs.rail q i
  have h2 := Ioo_horI_shift hs.rail hθ n
  obtain ⟨p1, p2⟩ := IsJogSite.jogRail_horI_old (r := r) (c := c) (s := s) (L := L) w φ₀ h0 h1
  rw [← p1, ← p2] at h2
  exact ⟨_, by simpa using Ioo_horI_shift hr' h2 (-n)⟩

/-- An old vertical interval outside the stretch is in a new one. -/
theorem exists_vertI_of_old {i : ℤ} {θ : ℝ} (hθ : θ ∈ Ioo (r.τ (2 * i)) (r.τ (2 * i + 1)))
    (hout : ∀ n : ℤ, θ + n * (2 * π) ∉ Icc s (s + 3 * L)) :
    ∃ i', θ ∈ Ioo ((jogRail r c q s L w φ₀).τ (2 * i'))
      ((jogRail r c q s L w φ₀).τ (2 * i' + 1)) := by
  obtain ⟨n, i₀, h0, h1, rfl⟩ := exists_reduce_index hs.rail q i
  have h2 := Ioo_vertI_shift hs.rail hθ n
  obtain ⟨i', h3⟩ : ∃ i', θ + n * (2 * π) ∈ Ioo ((jogRail r c q s L w φ₀).τ (2 * i'))
      ((jogRail r c q s L w φ₀).τ (2 * i' + 1)) := by
    rcases eq_or_lt_of_le h0 with e | h0'
    · obtain ⟨j1, -, j2, j3⟩ := hs.jogRail_joints w φ₀
      rw [← e] at h2
      have hL := hs.pos
      rcases lt_or_ge (θ + n * (2 * π)) s with h3 | h3
      · refine ⟨q, ?_, ?_⟩
        · rw [hs.jogRail_start]; exact h2.1
        · rw [j1]; linarith
      · refine ⟨q + 1, ?_, ?_⟩
        · rw [j2]
          linarith [not_le.1 fun h4 => hout n ⟨h3, h4⟩]
        · rw [j3]; exact h2.2
    · obtain ⟨p1, p2⟩ := IsJogSite.jogRail_vertI_old (r := r) (c := c) (s := s) (L := L) w φ₀
        h0' h1
      rw [← p1, ← p2] at h2
      exact ⟨_, h2⟩
  exact ⟨_, by simpa using Ioo_vertI_shift hr' h3 (-n)⟩

omit hr' in
/-- The lines of a rail with a jog. -/
theorem line_cases (i : ℤ) : ∃ n : ℤ,
    (i = q + n * ((r.m + 1 : ℕ) : ℤ) ∧
      (jogRail r c q s L w φ₀).X i = r.X q + w * φ₀ ∧
      (jogRail r c q s L w φ₀).Y i = c (s + 3 / 2 * L) 1) ∨
    ∃ i₀, q ≤ i₀ ∧ i₀ < q + r.m ∧ i = i₀ + 1 + n * ((r.m + 1 : ℕ) : ℤ) ∧
      (jogRail r c q s L w φ₀).X i = r.X i₀ + w * (if i₀ = q then φ₀ + 1 else 0) ∧
      (jogRail r c q s L w φ₀).Y i = r.Y i₀ := by
  obtain ⟨n, j, rfl, hj⟩ := insertJog_index r q i
  have hX : Periodic (jogRail r c q s L w φ₀).X ((r.m + 1 : ℕ) : ℤ) :=
    fun i => insertJog_X_period r q s L _ _ _ i
  have hY : Periodic (jogRail r c q s L w φ₀).Y ((r.m + 1 : ℕ) : ℤ) :=
    fun i => insertJog_Y_period r q s L _ _ _ i
  refine ⟨n, ?_⟩
  have e1 := hX.int_mul n j
  have e2 := hY.int_mul n j
  rw [Int.cast_eq] at e1 e2
  rw [e1, e2]
  rcases hj with rfl | ⟨j', rfl, h0, h1⟩
  · exact Or.inl ⟨rfl, insertJog_X_fst .., insertJog_Y_new ..⟩
  refine Or.inr ⟨j', h0, h1, rfl, ?_, insertJog_Y_old r q s L _ _ _ h0 h1⟩
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · rw [if_pos rfl]
    exact insertJog_X_snd r q s L _ _ _ (by have := hs.rail.pos; omega)
  · rw [if_neg h0'.ne', mul_zero, add_zero]
    exact insertJog_X_old r q s L _ _ _ h0' h1

end IsJogSite

end Knot.SpineModel.Framing

end
