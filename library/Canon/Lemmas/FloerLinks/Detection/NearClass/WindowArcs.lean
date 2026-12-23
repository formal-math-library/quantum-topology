/-
Lemmas only: the arcs of a link in its windows.
-/
import Canon.Lemmas.FloerLinks.Detection.NearClass.Reparam

/-!
# The arcs of a link in its windows

A link has windows of radius `R` when round each of its points it advances in a direction all over
the ball of radius `R` and two points of the ball are apart by at most `C` times their difference
along the direction.  Then it meets the ball in one arc near the middle: the arc through the
middle reaches the sphere of radius `R / 2` on both sides, at levels `R / (2 * C)` away, and
points of the link closer than `R / (2 * C)` to the middle are on it.

## Main definitions

* `Knot.Link.HasWindows`

## Main results

* `Knot.Link.HasWindows.exists_exit`: the arc through the middle leaves half the ball.
* `Knot.Link.HasWindows.linked`: close points are joined by a short arc.
* `Knot.Link.HasWindows.norm_le_of_mem`: a short arc is short all along.
-/

open scoped Manifold ContDiff InnerProductSpace

open Set

namespace Knot.Link

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- In the ball of radius `R` round each point the link advances in the direction `W` there and
is a graph over it with slope at most `C`. -/
structure HasWindows (L : Link 𝓘(ℝ, F) F n) (W : Fin n → ℝ → F) (C R : ℝ) : Prop where
  /-- The slope is at least one. -/
  one_le : 1 ≤ C
  /-- The radius is positive. -/
  pos : 0 < R
  /-- The directions are short. -/
  norm_le : ∀ i s, ‖W i s‖ ≤ 1
  /-- The link advances in the window. -/
  advance : ∀ i s j τ, ‖L j τ - L i s‖ ≤ R → 0 < ⟪deriv (L j) τ, W i s⟫_ℝ
  /-- The link is steep in the window. -/
  cone : ∀ i s j τ j' τ', ‖L j τ - L i s‖ ≤ R → ‖L j' τ' - L i s‖ ≤ R →
    ‖L j τ - L j' τ'‖ ≤ C * |⟪L j τ - L j' τ', W i s⟫_ℝ|

namespace HasWindows

variable {L : Link 𝓘(ℝ, F) F n} {W : Fin n → ℝ → F} {C R : ℝ} (h : L.HasWindows W C R)
include h

/-- The slope is positive. -/
theorem slope_pos : 0 < C := one_pos.trans_le h.one_le

/-- Levels differ by no more than the points. -/
theorem abs_inner_le (i : Fin n) (s : ℝ) (x : F) : |⟪x, W i s⟫_ℝ| ≤ ‖x‖ :=
  (abs_real_inner_le_norm x _).trans (mul_le_of_le_one_right (norm_nonneg x) (h.norm_le i s))

/-- In a window the levels grow along the link. -/
theorem inner_lt {i j : Fin n} {s a b : ℝ} (hab : a < b)
    (hball : ∀ τ ∈ Icc a b, ‖L j τ - L i s‖ ≤ R) :
    ⟪L j a, W i s⟫_ℝ < ⟪L j b, W i s⟫_ℝ :=
  inner_lt_inner_of_deriv_pos ((L.contDiff j).differentiable (by simp)) hab
    fun τ hτ => h.advance i s j τ (hball τ hτ)

/-- In a window the levels do not fall along the link. -/
theorem inner_le {i j : Fin n} {s a b : ℝ} (hab : a ≤ b)
    (hball : ∀ τ ∈ Icc a b, ‖L j τ - L i s‖ ≤ R) :
    ⟪L j a, W i s⟫_ℝ ≤ ⟪L j b, W i s⟫_ℝ := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (h.inner_lt hlt hball).le
  · rfl

/-- No whole turn is in a window. -/
theorem not_turn (i j : Fin n) (s x : ℝ) :
    ∃ τ ∈ Icc x (x + 2 * Real.pi), R < ‖L j τ - L i s‖ := by
  by_contra hn
  push Not at hn
  have := h.inner_lt (by linarith [Real.two_pi_pos]) hn
  rw [L.periodic j x] at this
  exact lt_irrefl _ this

/-- **The arc through the middle leaves half the ball on both sides.** -/
theorem exists_exit (i : Fin n) (s : ℝ) :
    ∃ a b, a < s ∧ s < b ∧ (∀ τ ∈ Icc a b, ‖L i τ - L i s‖ ≤ R / 2) ∧
      ‖L i a - L i s‖ = R / 2 ∧ ‖L i b - L i s‖ = R / 2 ∧
      ⟪L i a, W i s⟫_ℝ + R / (2 * C) ≤ ⟪L i s, W i s⟫_ℝ ∧
      ⟪L i s, W i s⟫_ℝ + R / (2 * C) ≤ ⟪L i b, W i s⟫_ℝ := by
  have hR := h.pos
  have hc : Continuous fun τ => ‖L i τ - L i s‖ :=
    ((L.contDiff i).continuous.sub continuous_const).norm
  have hs : ‖L i s - L i s‖ = 0 := by simp
  set T := {τ : ℝ | R / 2 ≤ ‖L i τ - L i s‖}
  have hT : IsClosed T := isClosed_le continuous_const hc
  obtain ⟨b, ⟨hbT, hbI⟩, hbmin⟩ := ((isCompact_Icc (a := s) (b := s + 2 * Real.pi)).inter_left hT
    ).exists_isMinOn (f := id) (by
      obtain ⟨τ, hτ, hτR⟩ := h.not_turn i i s s
      exact ⟨τ, show R / 2 ≤ _ by linarith, hτ⟩) continuousOn_id
  obtain ⟨a, ⟨haT, haI⟩, hamax⟩ := ((isCompact_Icc (a := s - 2 * Real.pi) (b := s)).inter_left hT
    ).exists_isMaxOn (f := id) (by
      obtain ⟨τ, hτ, hτR⟩ := h.not_turn i i s (s - 2 * Real.pi)
      rw [sub_add_cancel] at hτ
      exact ⟨τ, show R / 2 ≤ _ by linarith, hτ⟩) continuousOn_id
  have hsb : s < b := hbI.1.lt_of_ne fun e => by
    rw [← e] at hbT
    simp only [T, mem_ofPred_eq, hs] at hbT
    linarith
  have has : a < s := haI.2.lt_of_ne fun e => by
    rw [e] at haT
    simp only [T, mem_ofPred_eq, hs] at haT
    linarith
  have hin : ∀ τ ∈ Ioo a b, ‖L i τ - L i s‖ < R / 2 := fun τ hτ => by
    by_contra hn
    push Not at hn
    rcases le_total τ s with hle | hle
    · exact hτ.1.not_ge (hamax ⟨hn, by linarith [haI.1, hτ.1], hle⟩)
    · exact hτ.2.not_ge (hbmin ⟨hn, hle, by linarith [hbI.2, hτ.2]⟩)
  have hcl : ∀ τ ∈ Icc a b, ‖L i τ - L i s‖ ≤ R / 2 := by
    have : closure (Ioo a b) ⊆ {τ | ‖L i τ - L i s‖ ≤ R / 2} :=
      closure_minimal (fun τ hτ => (hin τ hτ).le) (isClosed_le hc continuous_const)
    rwa [closure_Ioo (has.trans hsb).ne] at this
  have ha := le_antisymm (hcl a ⟨le_rfl, (has.trans hsb).le⟩) haT
  have hb := le_antisymm (hcl b ⟨(has.trans hsb).le, le_rfl⟩) hbT
  refine ⟨a, b, has, hsb, hcl, ha, hb, ?_, ?_⟩
  · have hc' := h.cone i s i s i a (by rw [hs]; exact hR.le) (by rw [ha]; linarith)
    rw [norm_sub_rev, ha, inner_sub_left, abs_of_pos (sub_pos.2 (h.inner_lt has
      fun τ hτ => (hcl τ ⟨hτ.1, hτ.2.trans hsb.le⟩).trans (by linarith)))] at hc'
    have : R / (2 * C) ≤ ⟪L i s, W i s⟫_ℝ - ⟪L i a, W i s⟫_ℝ := by
      rw [div_le_iff₀ (by linarith [h.slope_pos])]
      linarith
    linarith
  · have hc' := h.cone i s i b i s (by rw [hb]; linarith) (by rw [hs]; exact hR.le)
    rw [hb, inner_sub_left, abs_of_pos (sub_pos.2 (h.inner_lt hsb
      fun τ hτ => (hcl τ ⟨has.le.trans hτ.1, hτ.2⟩).trans (by linarith)))] at hc'
    have : R / (2 * C) ≤ ⟪L i b, W i s⟫_ℝ - ⟪L i s, W i s⟫_ℝ := by
      rw [div_le_iff₀ (by linarith [h.slope_pos])]
      linarith
    linarith

/-- **Close points are joined by a short arc.** -/
theorem linked {i j : Fin n} {s t : ℝ} (hst : ‖L i s - L j t‖ < R / (2 * C)) :
    i = j ∧ ∃ z : ℤ, ∀ τ ∈ uIcc s (t + z * (2 * Real.pi)), ‖L i τ - L i s‖ ≤ R / 2 := by
  obtain ⟨a, b, has, hsb, hball, -, -, hla, hlb⟩ := h.exists_exit i s
  have hlev := h.abs_inner_le i s (L i s - L j t)
  rw [inner_sub_left, abs_le] at hlev
  obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc (has.trans hsb).le
    (((L.contDiff i).continuous.inner continuous_const).continuousOn)
    (show ⟪L j t, W i s⟫_ℝ ∈ Icc ⟪L i a, W i s⟫_ℝ ⟪L i b, W i s⟫_ℝ from
      ⟨by linarith, by linarith⟩)
  have hR := h.pos
  have hC : R / (2 * C) ≤ R :=
    div_le_self hR.le (by linarith [h.one_le])
  have hc := h.cone i s i τ j t ((hball τ hτ).trans (by linarith))
    (by rw [norm_sub_rev]; linarith)
  beta_reduce at hτe
  rw [inner_sub_left, hτe, sub_self, abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hc
  obtain ⟨rfl, z, hz⟩ := L.injective hc
  refine ⟨rfl, z, fun σ hσ => hball σ ?_⟩
  rw [show t + (z : ℝ) * (2 * Real.pi) = τ by linarith] at hσ
  exact uIcc_subset_Icc ⟨has.le, hsb.le⟩ hτ hσ

/-- **A short arc is short all along.** -/
theorem norm_le_of_mem {i : Fin n} {s t τ : ℝ}
    (hball : ∀ σ ∈ uIcc s t, ‖L i σ - L i s‖ ≤ R) (hτ : τ ∈ uIcc s t) :
    ‖L i τ - L i s‖ ≤ C * ‖L i t - L i s‖ := by
  have hs : ‖L i s - L i s‖ ≤ R := by simpa using h.pos.le
  refine (h.cone i s i τ i s (hball τ hτ) hs).trans
    (mul_le_mul_of_nonneg_left ?_ h.slope_pos.le)
  refine le_trans ?_ (h.abs_inner_le i s (L i t - L i s))
  rw [inner_sub_left, inner_sub_left]
  rcases le_total s t with hst | hst
  · rw [uIcc_of_le hst] at hτ hball
    have h₁ := h.inner_le hτ.1 fun σ hσ => hball σ ⟨hσ.1, hσ.2.trans hτ.2⟩
    have h₂ := h.inner_le hτ.2 fun σ hσ => hball σ ⟨hτ.1.trans hσ.1, hσ.2⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [uIcc_of_ge hst] at hτ hball
    have h₁ := h.inner_le hτ.2 fun σ hσ => hball σ ⟨hτ.1.trans hσ.1, hσ.2⟩
    have h₂ := h.inner_le hτ.1 fun σ hσ => hball σ ⟨hσ.1, hσ.2.trans hτ.2⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

end HasWindows

end Knot.Link
