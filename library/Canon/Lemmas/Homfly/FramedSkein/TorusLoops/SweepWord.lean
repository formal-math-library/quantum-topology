/-
The smoothing of the sweeping line is a closed braid on the first axis.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.SweepSwitch
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.SweepTiming

/-!
# The switches of the sweeping line as closed braids

The difference of two neighbouring positions of the sweeping line is `z` times the decoration of
the first axis by the closed curve winding `d + 1` times with its positive crossings first.

## Main results

* `Homfly.TorusLoop.element_sweep_sub`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set FramedAnnulus TorusAlgebra
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d] {R : Type*} [CommRing R] {a' z δ : R}

/-- A symmetric pattern needs to be checked for increasing pairs only. -/
theorem pattern_of_lt {n : ℕ} {u g u' g' : Fin n → ℝ}
    (h : ∀ a b, a < b → 0 < (g a - g b) * (g' a - g' b) ∨ SameGap (u a - u b) (u' a - u' b))
    {a b : Fin n} (hab : a ≠ b) :
    0 < (g a - g b) * (g' a - g' b) ∨ SameGap (u a - u b) (u' a - u' b) := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact h a b hlt
  · rcases h b a hlt with e | e
    · exact Or.inl (by nlinarith)
    · have := e.neg
      rw [neg_sub, neg_sub] at this
      exact Or.inr this

/-- The angles of a closed braid differ by less than half a turn. -/
theorem wordY_sub_mem {n : ℕ} {w : List (Fin (n - 1) × Bool)} {c c' : Fin n} {θ : ℝ}
    (h : wordY w c θ < wordY w c' θ) :
    wordY w c θ - wordY w c' θ ∈ Ioo (-(2 * Real.pi)) 0 := by
  have h1 := abs_lt.1 (abs_arctan_lt (-(strandPos w c θ).1))
  have h2 := abs_lt.1 (abs_arctan_lt (-(strandPos w c' θ).1))
  simp only [wordY] at h ⊢
  constructor <;> linarith [Real.pi_pos]

/-- Two negative numbers greater than `-2π` lie in one gap. -/
theorem sameGap_of_neg {x x' : ℝ} (hx : x ∈ Ioo (-(2 * Real.pi)) 0)
    (hx' : x' ∈ Ioo (-(2 * Real.pi)) 0) : SameGap x x' := by
  simpa using (sameGap_of_mem (x := -x) (x' := -x') ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hx'.2], by linarith [hx'.1]⟩).neg

/-- **The switch at the angle `0`** gives the closed curve with `d - i` positive crossings. -/
theorem element_sweep_sub {i : ℕ} (hi : i ≤ d) :
    element a' z δ (isLoop_sweep (d := d) (l := -(i : ℤ) - 1) (r := -1) (by omega) (by omega)) -
        element a' z δ (isLoop_sweep (d := d) (l := -(i : ℤ) - 1) (r := 0) (by omega) (by omega)) =
      z • decorate a' z δ 1 (closure a' z δ (crossingWord (d + 1) (d - i))) := by
  obtain ⟨u, g, H, e, hwind, hnear, hfar⟩ :=
    exists_sweep_switch (a' := a') (z := z) (δ := δ) hi (d - i)
  rw [e, element_word]
  congr 1
  obtain ⟨γ, hγ, hγper, hγ0, hγfar⟩ := exists_timing d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hd0 : (0 : ℝ) < d := by linarith
  have hπ := Real.pi_pos
  obtain ⟨Y, Z, -, -, hYZ, -, -, e1, e2⟩ := Homotopic.comp_add H hγ hγper
  have H₁ : IsLoop (strandPerm (crossingWord (d + 1) (d - i))) (fun c θ => u c (θ + γ θ))
      (fun c θ => g c (θ + γ θ)) := by
    rw [← e1, ← e2]; exact hYZ 1 (right_mem_Icc.2 zero_le_one)
  refine element_congr ((loopClass_eq_of_homotopic (Homotopic.comp_add H hγ hγper) H H₁).trans
    (loopClass_eq_of_homotopic (Homotopic.of_pattern_Ico H₁ (-(Real.pi / (8 * d)))
      (isLoop_word _).contDiff_y (isLoop_word _).contDiff_h (fun c θ => ?_) (isLoop_word _).shift_h
      ?_) _ _))
  · simp only [wordY_add_two_pi, hγper θ, add_right_comm θ (2 * Real.pi), hwind]
  intro θ hθ p q hpq
  refine pattern_of_lt (u := fun c => u c (θ + γ θ)) (g := fun c => g c (θ + γ θ))
    (u' := fun c => wordY (crossingWord (d + 1) (d - i)) c θ)
    (g' := fun c => wordH (crossingWord (d + 1) (d - i)) c θ) (fun c c' hlt => ?_) hpq
  set η := Real.pi / (8 * d) with hη
  have hη0 : 0 < η := by positivity
  have hcc : c.val < c'.val := hlt
  rcases le_or_gt θ η with hθn | hθn
  · -- near the beginning of the turn
    have habs : |θ| ≤ η := abs_le.2 ⟨hθ.1, hθn⟩
    have h0 := hnear θ habs c c' hlt
    have hw : |θ| * d < Real.pi := by
      refine (mul_le_mul_of_nonneg_right habs hd0.le).trans_lt ?_
      rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    simp only [hγ0 θ habs, add_zero]
    exact Or.inr (sameGap_of_neg ⟨by linarith [h0.2], by linarith [h0.1]⟩
      (wordY_sub_mem (wordY_crossingWord_start hw hlt)))
  have hθI : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith [hθ.2]⟩
  obtain ⟨hτ, hside⟩ := hγfar θ ⟨hθn.le, by linarith [hθ.2]⟩
  obtain ⟨u1, g1⟩ := hfar _ hτ c
  obtain ⟨u2, g2⟩ := hfar _ hτ c'
  set τ := θ + γ θ with hτdef
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ.1
  have hτ2 : τ < 2 * Real.pi := by
    have : 0 < Real.pi / (32 * d) := by positivity
    linarith [hτ.2]
  rw [if_neg (show c'.val ≠ 0 by omega)] at u2 g2
  by_cases hc : c.val = 0
  · obtain rfl : c = 0 := Fin.ext hc
    rw [if_pos hc] at u1 g1
    simp only [u1, u2, g1, g2]
    have hc1 : 1 ≤ c'.val := by omega
    have hc2 : c'.val ≤ d := Nat.lt_succ_iff.1 c'.isLt
    obtain ⟨s1, s2, s3⟩ := hside c'.val hc1 hc2
    have hgap : τ - (2 * Real.pi * c'.val - τ) / d =
        (τ * (d + 1) - 2 * Real.pi * c'.val) / d := by field_simp; ring
    have hcR : (1 : ℝ) ≤ c'.val := by exact_mod_cast hc1
    have hcR' : (c'.val : ℝ) ≤ d := by exact_mod_cast hc2
    rcases lt_trichotomy θ ((2 * (c'.val : ℝ) - 1) * Real.pi / d) with h | h | h
    · refine Or.inr (sameGap_of_neg ?_
        (wordY_sub_mem ((wordY_crossingWord_zero hθI (by omega)).1 h)))
      have := (lt_div_iff₀ (show (0 : ℝ) < d + 1 by linarith)).1 (s1 h)
      rw [hgap]
      refine ⟨(lt_div_iff₀ hd0).2 ?_, div_neg_of_neg_of_pos (by linarith) hd0⟩
      nlinarith
    · left
      rw [s2 h]
      have h1 := wordH_crossingWord (i := d - i) (c := c') (by omega) h
      have h2 : ∀ m : ℤ, _ := fun m => sweepHeight_crossing (d := d) (l := -(i : ℤ) - 1) (r := -1)
        (by omega) (by omega) (m := m)
      by_cases hcase : c'.val ≤ d - i
      · rw [if_pos hcase] at h1
        have h3 := h2 c'.val (by omega) (by omega)
        rw [if_neg (by omega), Int.cast_natCast] at h3
        nlinarith
      · rw [if_neg hcase] at h1
        have h3 := h2 ((c'.val : ℤ) - (d + 1)) (by omega) (by omega)
        rw [if_pos (by omega), show ((c'.val : ℤ) - (d + 1) : ℤ) = (c'.val : ℤ) + (-1) * (d + 1) by
          ring, sweepHeight_turns, Int.cast_natCast] at h3
        nlinarith
    · refine Or.inr (sameGap_of_mem ?_ ?_)
      · have := (div_lt_iff₀ (show (0 : ℝ) < d + 1 by linarith)).1 (s3 h)
        rw [hgap]
        refine ⟨div_pos (by linarith) hd0, (div_lt_iff₀ hd0).2 ?_⟩
        nlinarith
      · have := wordY_sub_mem ((wordY_crossingWord_zero (i := d - i) hθI
          (c := c') (by omega)).2 h)
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · rw [if_neg hc] at u1 g1
    simp only [u1, u2, g1, g2]
    refine Or.inr (sameGap_of_neg ?_ (wordY_sub_mem (wordY_crossingWord_lt hθI hc hlt)))
    rw [← sub_div,
      show 2 * Real.pi * c.val - τ - (2 * Real.pi * c'.val - τ) =
        2 * Real.pi * ((c.val : ℝ) - c'.val) by ring]
    have h1 : (c.val : ℝ) + 1 ≤ c'.val := by exact_mod_cast hcc
    have h2 : (c'.val : ℝ) + 1 ≤ c.val + d := by
      exact_mod_cast show c'.val + 1 ≤ c.val + d by omega
    exact ⟨(lt_div_iff₀ hd0).2 (by nlinarith), div_neg_of_neg_of_pos (by nlinarith) hd0⟩

end Homfly.TorusLoop
