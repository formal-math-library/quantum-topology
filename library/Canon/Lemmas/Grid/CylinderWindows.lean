/-
Windows: making the angle of the flipped grid link on a cylinder strictly increasing.
-/
import Canon.Lemmas.Grid.CylinderCurve
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# The angle of a flipped grid link made strictly increasing

On the cylinder the flipped standard link of a grid diagram (`Grid.Diagram.flipAngle`) has an
angle that never decreases, but stands still along the vertical segments.  Mixing it with a
small weight of the uniform rotation through the same number of turns
(`Grid.Diagram.blendAngle`) makes the angle strictly increasing, while it stays in a small
window around the angle of the column along every vertical segment.  The link moves through
embedded curves while the weight grows (`Grid.Diagram.exists_windows_isotopic_flipped`).

## Main results

* `Grid.Diagram.one_le_turns`: every component has a row run to the left.
* `Grid.Diagram.deriv_flipAngle_nonneg`: the angle of the flipped curve never decreases.
* `Grid.Diagram.cylCurve_blendAngle_injective`: the curves on the cylinder with the window
  angles are embedded and disjoint.
* `Grid.Diagram.exists_windows_isotopic_flipped`: the flipped link is isotopic to a link with
  strictly increasing angles that stay in the windows of the columns.
-/

open scoped Manifold ContDiff
open Real

namespace Grid

namespace Diagram

variable {n : ℕ}

/-! ### The angle of the flipped curve -/

/-- Along the vertical segment of a column the flipped curve stays at the angle of the column,
plus the full turns made so far. -/
theorem flipAngle_of_mem_vertical (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (q : ℤ)
    {s : ℝ} (hs : s ∈ Set.Icc (2 * q * (π / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (π / Function.minimalPeriod G.next i))) :
    G.flipAngle κ i W s = κ * ((((G.next ^ q) i : ℕ) : ℝ) + 1 / 2) + 2 * π * W q := by
  rw [flipAngle, gridCurve_apply_zero G i q hs, stair_of_mem_vertical G i _ q hs]

/-- The velocity of the angle of the flipped curve around the `q`-th horizontal segment. -/
theorem hasDerivAt_flipAngle (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (q : ℤ) {s : ℝ}
    (h1 : 2 * q * (π / Function.minimalPeriod G.next i) < s)
    (h2 : s < (2 * q + 3) * (π / Function.minimalPeriod G.next i)) :
    HasDerivAt (G.flipAngle κ i W)
      ((κ * ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) +
          2 * π * (((W (q + 1) : ℤ) : ℝ) - W q)) *
        (deriv smoothTransition (s / (π / Function.minimalPeriod G.next i) - 2 * q - 1) *
          (1 / (π / Function.minimalPeriod G.next i)))) s := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1' : 2 * (q : ℝ) < s / e := (lt_div_iff₀ he).2 h1
  have h2' : s / e < 2 * q + 3 := (div_lt_iff₀ he).2 h2
  have h4 : HasDerivAt (fun t : ℝ => t / e) (1 / e) s := (hasDerivAt_id s).div_const e
  have h3 := (Real.hasDerivAt_stair (fun q => (((G.next ^ q) i : ℕ) : ℝ)) h1' h2').comp s h4
  have h5 := (Real.hasDerivAt_stair (fun q => (W q : ℝ)) h1' h2').comp s h4
  have h6 := ((h3.const_add (1 / 2)).const_mul κ).add (h5.const_mul (2 * π))
  have h7 : HasDerivAt (G.flipAngle κ i W) _ s := h6
  exact h7.congr_deriv (by ring)

/-- The angle of the flipped curve never decreases. -/
theorem deriv_flipAngle_nonneg (G : Diagram n) {κ : ℝ} (hκ : 0 < κ) (hκn : κ * n < 2 * π)
    (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (s : ℝ) : 0 ≤ deriv (G.flipAngle κ i W) s := by
  have he := partLength_pos G i
  obtain ⟨q, h1, h2⟩ : ∃ q : ℤ, 2 * q * (π / Function.minimalPeriod G.next i) < s ∧
      s < (2 * q + 3) * (π / Function.minimalPeriod G.next i) := by
    refine ⟨⌈s / (π / Function.minimalPeriod G.next i) / 2⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one (s / (π / Function.minimalPeriod G.next i) / 2)
      rw [← lt_div_iff₀ he]
      push_cast
      linarith
    · have := Int.le_ceil (s / (π / Function.minimalPeriod G.next i) / 2)
      rw [← div_lt_iff₀ he]
      push_cast
      linarith
  rw [(hasDerivAt_flipAngle G κ i W q h1 h2).deriv]
  have hT : 0 ≤ deriv smoothTransition
      (s / (π / Function.minimalPeriod G.next i) - 2 * q - 1) :=
    smoothTransition.monotone.deriv_nonneg
  refine mul_nonneg ?_ (mul_nonneg hT (one_div_pos.2 he).le)
  have hcoln : (((G.next ^ q) i : ℕ) : ℝ) < n := by
    exact_mod_cast ((G.next ^ q) i).isLt
  have h9 : (0 : ℝ) ≤ ((G.next ^ (q + 1)) i : ℕ) := Nat.cast_nonneg _
  by_cases hlt : (G.next ^ (q + 1)) i < (G.next ^ q) i
  · rw [hW q, if_pos hlt]
    push_cast
    nlinarith [mul_pos hκ (sub_pos.2 hcoln), mul_nonneg hκ.le h9]
  · rw [hW q, if_neg hlt]
    have hge : (((G.next ^ q) i : ℕ) : ℝ) ≤ ((G.next ^ (q + 1)) i : ℕ) := by
      exact_mod_cast not_lt.1 hlt
    push_cast
    nlinarith [mul_nonneg hκ.le (sub_nonneg.2 hge)]

/-- The number of turns never decreases. -/
theorem turns_le_succ (G : Diagram n) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (q : ℤ) : W q ≤ W (q + 1) ∧ W (q + 1) ≤ W q + 1 := by
  rw [hW q]
  split_ifs <;> omega

/-- In `k` steps the number of turns grows by at most `k`. -/
theorem turns_add_natCast (G : Diagram n) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (q : ℤ) (k : ℕ) : W q ≤ W (q + k) ∧ W (q + k) ≤ W q + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := turns_le_succ G i hW (q + k)
    push_cast
    rw [← add_assoc]
    omega

/-- **Every component turns at least once**: one of its rows is run to the left. -/
theorem one_le_turns (G : Diagram n) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0) :
    1 ≤ W (Function.minimalPeriod G.next i) - W 0 := by
  by_contra hcon
  have hp := minimalPeriod_pos G.next i
  have hcol : ∀ k : ℕ, k ≤ Function.minimalPeriod G.next i →
      (i : ℕ) + k ≤ ((G.next ^ (k : ℤ)) i : ℕ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : ¬(G.next ^ ((k : ℤ) + 1)) i < (G.next ^ (k : ℤ)) i := by
        intro hlt
        have h3 := hW k
        rw [if_pos hlt] at h3
        have h4 := (turns_add_natCast G i hW 0 k).1
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
        have h5 := (turns_add_natCast G i hW ((k : ℤ) + 1) d).1
        rw [show ((k : ℤ) + 1) + d = (Function.minimalPeriod G.next i : ℤ) by
          rw [hd]; push_cast; ring] at h5
        simp only [zero_add] at h4
        omega
      have h3 := zpow_add_one_ne G k i
      have h4 : (G.next ^ (k : ℤ)) i < (G.next ^ ((k : ℤ) + 1)) i :=
        lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h3)
      have h5 : ((G.next ^ (k : ℤ)) i : ℕ) < ((G.next ^ ((k : ℤ) + 1)) i : ℕ) := h4
      push_cast
      omega
  have h1 := hcol _ le_rfl
  have h2 := zpow_add_minimalPeriod G i 0
  rw [zero_add] at h2
  rw [h2] at h1
  simp at h1
  omega

/-! ### Blending the angle with the uniform rotation -/

/-- The angle function between the angle of the flipped curve (weight `η = 0`) and the uniform
rotation through the same number of turns (weight `η = 1`). -/
noncomputable def blendAngle (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (η s : ℝ) : ℝ :=
  (1 - η) * G.flipAngle κ i W s +
    η * (((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) * s)

/-- At the weight `0` the blended angle is the angle of the flipped curve. -/
theorem blendAngle_zero (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (s : ℝ) :
    G.blendAngle κ i W 0 s = G.flipAngle κ i W s := by
  simp [blendAngle]

/-- The blended angle is smooth in the weight and the time together. -/
theorem contDiff_blendAngle (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => G.blendAngle κ i W p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul ((contDiff_flipAngle G κ i W).comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_const.mul contDiff_snd))

/-- In a period the blended angle grows by the full turns of the period. -/
theorem blendAngle_add_two_pi (G : Diagram n) (κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (η s : ℝ) : G.blendAngle κ i W η (s + 2 * π) = G.blendAngle κ i W η s +
      ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) * (2 * π) := by
  simp only [blendAngle]
  rw [flipAngle_add_two_pi G κ i hW]
  push_cast
  ring

/-- In `j` periods the blended angle grows by the full turns of the periods. -/
theorem blendAngle_add_int_mul (G : Diagram n) (κ : ℝ) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (η : ℝ) (j : ℤ) (s : ℝ) : G.blendAngle κ i W η (s + j * (2 * π)) =
      G.blendAngle κ i W η s +
        ((j * (W (Function.minimalPeriod G.next i) - W 0) : ℤ) : ℝ) * (2 * π) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    have h := blendAngle_add_two_pi G κ i hW η (s + ((j : ℤ) : ℝ) * (2 * π))
    rw [ih] at h
    rw [show s + (((j : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = s + ((j : ℤ) : ℝ) * (2 * π) + 2 * π by
      push_cast; ring, h]
    push_cast
    ring
  | pred j ih =>
    have h := blendAngle_add_two_pi G κ i hW η (s + ((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
    rw [show s + ((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = s + ((-(j : ℤ) : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, ih] at h
    push_cast at h ⊢
    linarith

/-- The velocity of the blended angle. -/
theorem hasDerivAt_blendAngle (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (η s : ℝ) :
    HasDerivAt (G.blendAngle κ i W η) ((1 - η) * deriv (G.flipAngle κ i W) s +
      η * ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ)) s := by
  have h1 : HasDerivAt (G.flipAngle κ i W) (deriv (G.flipAngle κ i W) s) s :=
    ((contDiff_flipAngle G κ i W).differentiable (by simp) s).hasDerivAt
  have h2 := (h1.const_mul (1 - η)).add
    (((hasDerivAt_id s).const_mul
      ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ)).const_mul η)
  have h3 : HasDerivAt (G.blendAngle κ i W η) _ s := h2
  exact h3.congr_deriv (by ring)

/-- With a positive weight the blended angle increases strictly. -/
theorem deriv_blendAngle_pos (G : Diagram n) {κ : ℝ} (hκ : 0 < κ) (hκn : κ * n < 2 * π)
    (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (s : ℝ) : 0 < deriv (G.blendAngle κ i W η) s := by
  rw [(hasDerivAt_blendAngle G κ i W η s).deriv]
  have h1 := deriv_flipAngle_nonneg G hκ hκn i hW s
  have h2 : (1 : ℝ) ≤ ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) := by
    exact_mod_cast one_le_turns G i hW
  have h3 := mul_nonneg (sub_nonneg.2 hη1) h1
  have h4 := mul_le_mul_of_nonneg_left h2 hη0.le
  linarith

/-- Along a closed horizontal segment the blended angle grows by less than a full turn. -/
theorem blendAngle_sub_lt (G : Diagram n) {κ : ℝ} (hκ : 0 < κ) (hκn : κ * n < 2 * π)
    (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q : ℤ) {s t : ℝ}
    (hs : (2 * q + 1) * (π / Function.minimalPeriod G.next i) ≤ s) (hst : s ≤ t)
    (ht : t ≤ (2 * q + 2) * (π / Function.minimalPeriod G.next i)) :
    G.blendAngle κ i W η t - G.blendAngle κ i W η s < 2 * π := by
  have he := partLength_pos G i
  have hp : (0 : ℝ) < Function.minimalPeriod G.next i :=
    Nat.cast_pos.2 (minimalPeriod_pos G.next i)
  have hmono : Monotone (G.flipAngle κ i W) :=
    monotone_of_deriv_nonneg ((contDiff_flipAngle G κ i W).differentiable (by simp))
      (deriv_flipAngle_nonneg G hκ hκn i hW)
  have h1 := hmono hs
  have h2 := hmono ht
  rw [flipAngle_of_mem_vertical G κ i W q ⟨by nlinarith, le_rfl⟩] at h1
  rw [show (2 * (q : ℝ) + 2) * (π / Function.minimalPeriod G.next i) =
      2 * ((q + 1 : ℤ) : ℝ) * (π / Function.minimalPeriod G.next i) by push_cast; ring,
    flipAngle_of_mem_vertical G κ i W (q + 1) ⟨le_rfl, by nlinarith⟩] at h2
  have hcoln : (((G.next ^ q) i : ℕ) : ℝ) < n := by
    exact_mod_cast ((G.next ^ q) i).isLt
  have hcoln' : (((G.next ^ (q + 1)) i : ℕ) : ℝ) < n := by
    exact_mod_cast ((G.next ^ (q + 1)) i).isLt
  have h9 : (0 : ℝ) ≤ ((G.next ^ (q + 1)) i : ℕ) := Nat.cast_nonneg _
  have h9' : (0 : ℝ) ≤ ((G.next ^ q) i : ℕ) := Nat.cast_nonneg _
  have ha : G.flipAngle κ i W t - G.flipAngle κ i W s < 2 * π := by
    by_cases hlt : (G.next ^ (q + 1)) i < (G.next ^ q) i
    · have hcols : (((G.next ^ (q + 1)) i : ℕ) : ℝ) < ((G.next ^ q) i : ℕ) := by
        exact_mod_cast hlt
      rw [hW q, if_pos hlt] at h2
      push_cast at h2
      nlinarith [mul_pos hκ (sub_pos.2 hcols)]
    · rw [hW q, if_neg hlt] at h2
      push_cast at h2
      nlinarith [mul_pos hκ (sub_pos.2 hcoln'), mul_nonneg hκ.le h9']
  have hl0 : (0 : ℝ) ≤ ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) := by
    have := one_le_turns G i hW
    exact_mod_cast (by omega : (0 : ℤ) ≤ W (Function.minimalPeriod G.next i) - W 0)
  have hlp : ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) ≤
      Function.minimalPeriod G.next i := by
    have := (turns_add_natCast G i hW 0 (Function.minimalPeriod G.next i)).2
    rw [zero_add] at this
    exact_mod_cast (by omega : W (Function.minimalPeriod G.next i) - W 0 ≤
      (Function.minimalPeriod G.next i : ℤ))
  have hts : t - s ≤ π / Function.minimalPeriod G.next i := by linarith
  have hb : ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) * (t - s) < 2 * π := by
    have h3 := mul_le_mul hlp hts (by linarith) hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at h3
    linarith [pi_pos]
  have hc : 0 < min (2 * π - (G.flipAngle κ i W t - G.flipAngle κ i W s))
      (2 * π - ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) * (t - s)) :=
    lt_min (by linarith) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left (min_le_left
    (2 * π - (G.flipAngle κ i W t - G.flipAngle κ i W s))
    (2 * π - ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) * (t - s)))
    (sub_nonneg.2 hη1)
  have h6 := mul_le_mul_of_nonneg_left (min_le_right
    (2 * π - (G.flipAngle κ i W t - G.flipAngle κ i W s))
    (2 * π - ((W (Function.minimalPeriod G.next i) - W 0 : ℤ) : ℝ) * (t - s))) hη0
  simp only [blendAngle]
  nlinarith

/-- On a closed horizontal segment the blended angle of a positive weight takes no two values
that differ by full turns. -/
theorem eq_of_blendAngle_sub_eq (G : Diagram n) {κ : ℝ} (hκ : 0 < κ) (hκn : κ * n < 2 * π)
    (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (q : ℤ) {s t : ℝ}
    (hs : s ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i)))
    (ht : t ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) {N : ℤ}
    (h : G.blendAngle κ i W η s - G.blendAngle κ i W η t = N * (2 * π)) : s = t := by
  have hsm : StrictMono (G.blendAngle κ i W η) :=
    strictMono_of_deriv_pos (deriv_blendAngle_pos G hκ hκn i hW hη0 hη1)
  have hN : N = 0 := by
    rcases le_total s t with hst | hst
    · have h1 := blendAngle_sub_lt G hκ hκn i hW hη0.le hη1 q hs.1 hst ht.2
      have h2 := hsm.monotone hst
      have hN1 : (N : ℝ) ≤ 0 := by nlinarith [pi_pos]
      have hN2 : (-1 : ℝ) < N := by nlinarith [pi_pos]
      have hN1' : N ≤ 0 := by exact_mod_cast hN1
      have hN2' : -1 < N := by exact_mod_cast hN2
      omega
    · have h1 := blendAngle_sub_lt G hκ hκn i hW hη0.le hη1 q ht.1 hst hs.2
      have h2 := hsm.monotone hst
      have hN1 : (0 : ℝ) ≤ N := by nlinarith [pi_pos]
      have hN2 : (N : ℝ) < 1 := by nlinarith [pi_pos]
      have hN1' : 0 ≤ N := by exact_mod_cast hN1
      have hN2' : N < 1 := by exact_mod_cast hN2
      omega
  rw [hN] at h
  exact hsm.injective (by push_cast at h; linarith)

/-! ### Curves on the cylinder with increasing angle -/

/-- A curve on the cylinder is closed if its angle grows by full turns in a period. -/
theorem periodic_cylCurve (G : Diagram n) (r₀ : ℝ) (i : Fin n) {Θ : ℝ → ℝ} {N : ℤ}
    (hΘ : ∀ s, Θ (s + 2 * π) = Θ s + N * (2 * π)) :
    Function.Periodic (G.cylCurve r₀ i Θ) (2 * π) := by
  intro s
  simp only [cylCurve]
  rw [hΘ, (periodic_gridCurve G i) s, Braid.ClosedBraid.cyl_add_int_mul_two_pi]

/-- The velocity of a curve on the cylinder does not vanish where its angle moves. -/
theorem deriv_cylCurve_ne_zero (G : Diagram n) {r₀ : ℝ} (hr₀ : 1 < r₀) (i : Fin n) {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) {s : ℝ} (hs : deriv Θ s ≠ 0) : deriv (G.cylCurve r₀ i Θ) s ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (G.cylCurve r₀ i Θ) s :=
    (contDiff_cylCurve G r₀ i hΘ).differentiable (by simp) s
  have hcoord : ∀ j : Fin 3, deriv (fun t => G.cylCurve r₀ i Θ t j) s = 0 := by
    intro j
    rw [← deriv_euclidean_apply hd j, h0]
    rfl
  have hρ := radius_pos G hr₀ i s
  have hρd : HasDerivAt (fun t => r₀ + G.gridCurve i t 2)
      (Function.minimalPeriod G.next i * cos (Function.minimalPeriod G.next i * s)) s :=
    (hasDerivAt_gridCurve_two G i s).const_add r₀
  have hΘd : HasDerivAt Θ (deriv Θ s) s := (hΘ.differentiable (by simp) s).hasDerivAt
  have hc := hρd.mul ((hasDerivAt_cos (Θ s)).comp s hΘd)
  have hsn := hρd.mul ((hasDerivAt_sin (Θ s)).comp s hΘd)
  have h0' := hc.deriv.symm.trans (hcoord 0)
  have h1' := hsn.deriv.symm.trans (hcoord 1)
  simp only [Function.comp_apply] at h0' h1'
  have h2 : (r₀ + G.gridCurve i s 2) * deriv Θ s = 0 := by
    have := cos_sq_add_sin_sq (Θ s)
    linear_combination (-sin (Θ s)) * h0' + cos (Θ s) * h1' -
      (r₀ + G.gridCurve i s 2) * deriv Θ s * this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hρ.ne' h3
  · exact hs h3

/-- A point of the standard curve that is not under the plane lies on a closed vertical
segment. -/
theorem exists_mem_vertical_of_nonneg (G : Diagram n) (i : Fin n) {s : ℝ}
    (hs : 0 ≤ G.gridCurve i s 2) :
    ∃ q : ℤ, s ∈ Set.Icc (2 * q * (π / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (π / Function.minimalPeriod G.next i)) := by
  have he := partLength_pos G i
  obtain ⟨q, h | h | h | h⟩ := exists_part he s
  · exact ⟨q, h.ge, by rw [h]; nlinarith⟩
  · exact ⟨q, Set.Ioo_subset_Icc_self h⟩
  · exact ⟨q, by rw [h]; nlinarith, h.le⟩
  · exact absurd (gridCurve_apply_two_neg G i q h) (not_lt.2 hs)

variable {l : ℕ} {start : Fin l → Fin n}

/-- **The curves on the cylinder with the blended angles are embedded and disjoint**, when the
blended angles stay within `w` of the angles of the flipped curves and `2 w` is less than the
angle `κ` between two columns. -/
theorem cylCurve_blendAngle_injective (G : Diagram n)
    (hstart : Function.Injective (G.comp ∘ start)) {κ w r₀ : ℝ} (hκ : 0 < κ) (hκn : κ * n < π)
    (hwκ : 2 * w < κ) (hr₀ : 1 < r₀) {W : Fin l → ℤ → ℤ}
    (hW : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hwin : ∀ k s, |G.blendAngle κ (start k) (W k) η s - G.flipAngle κ (start k) (W k) s| < w)
    {k k' : Fin l} {s s' : ℝ}
    (h : G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) η) s =
      G.cylCurve r₀ (start k') (G.blendAngle κ (start k') (W k') η) s') :
    k = k' ∧ ∃ m : ℤ, s - s' = m * (2 * π) := by
  have hκn' : κ * n < 2 * π := by linarith [pi_pos]
  obtain ⟨hp, m, hm⟩ := Braid.ClosedBraid.cyl_eq_cyl (radius_pos G hr₀ (start k) s)
    (radius_pos G hr₀ (start k') s') h
  have hζ : G.gridCurve (start k) s 2 = G.gridCurve (start k') s' 2 :=
    add_left_cancel (congrArg Prod.fst hp)
  have hy : G.gridCurve (start k) s 1 = G.gridCurve (start k') s' 1 := congrArg Prod.snd hp
  rcases lt_or_ge (G.gridCurve (start k) s 2) 0 with hneg | hnn
  · -- both points lie under horizontal segments
    obtain ⟨q, hq⟩ := (isNearGridCurve_gridCurve G (start k)).exists_of_neg hneg
    obtain ⟨q', hq'⟩ := (isNearGridCurve_gridCurve G (start k')).exists_of_neg (hζ ▸ hneg)
    rw [gridCurve_apply_one G (start k) q (Set.Ioo_subset_Icc_self hq),
      gridCurve_apply_one G (start k') q' (Set.Ioo_subset_Icc_self hq')] at hy
    have h3 : ((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) = (G.O ((G.next ^ q') (start k')) : ℕ) :=
      add_right_cancel hy
    have hcol : (G.next ^ q) (start k) = (G.next ^ q') (start k') := by
      apply G.O.injective
      apply Fin.ext
      exact_mod_cast h3
    obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart hcol
    refine ⟨rfl, j, ?_⟩
    have h8 := two_mul_sub_mul_partLength G (start k) hj
    have h7 : s' + j * (2 * π) ∈
        Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next (start k)))
          ((2 * q + 2) * (π / Function.minimalPeriod G.next (start k))) := by
      rw [← h8]
      constructor
      · have := hq'.1; linarith
      · have := hq'.2; linarith
    have hsh := blendAngle_add_int_mul G κ (start k) (hW k) η j s'
    have hN : G.blendAngle κ (start k) (W k) η s -
        G.blendAngle κ (start k) (W k) η (s' + j * (2 * π)) =
        ((m - j * (W k (Function.minimalPeriod G.next (start k)) - W k 0) : ℤ) : ℝ) *
          (2 * π) := by
      rw [hsh]
      push_cast
      linarith
    have := eq_of_blendAngle_sub_eq G hκ hκn' (start k) (hW k) hη0 hη1 q
      (Set.Ioo_subset_Icc_self hq) h7 hN
    linarith
  · -- both points lie over vertical segments
    have hnn' : 0 ≤ G.gridCurve (start k') s' 2 := hζ ▸ hnn
    obtain ⟨q, hq⟩ := exists_mem_vertical_of_nonneg G (start k) hnn
    obtain ⟨q', hq'⟩ := exists_mem_vertical_of_nonneg G (start k') hnn'
    have hw1 := abs_lt.1 (hwin k s)
    have hw2 := abs_lt.1 (hwin k' s')
    rw [flipAngle_of_mem_vertical G κ (start k) (W k) q hq] at hw1
    rw [flipAngle_of_mem_vertical G κ (start k') (W k') q' hq'] at hw2
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (start k).pos
    have hcoln : (((G.next ^ q) (start k) : ℕ) : ℝ) < n := by
      exact_mod_cast ((G.next ^ q) (start k)).isLt
    have hcoln' : (((G.next ^ q') (start k') : ℕ) : ℝ) < n := by
      exact_mod_cast ((G.next ^ q') (start k')).isLt
    have h9 : (0 : ℝ) ≤ ((G.next ^ q) (start k) : ℕ) := Nat.cast_nonneg _
    have h9' : (0 : ℝ) ≤ ((G.next ^ q') (start k') : ℕ) := Nat.cast_nonneg _
    have hkey1 : -κ < κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) - ((G.next ^ q') (start k') : ℕ)) +
        2 * π * ((W k q - W k' q' - m : ℤ) : ℝ) := by
      push_cast
      linarith
    have hkey2 : κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) - ((G.next ^ q') (start k') : ℕ)) +
        2 * π * ((W k q - W k' q' - m : ℤ) : ℝ) < κ := by
      push_cast
      linarith
    have hκc1 : κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) - ((G.next ^ q') (start k') : ℕ)) <
        κ * n := by
      have := mul_lt_mul_of_pos_left hcoln hκ
      have := mul_nonneg hκ.le h9'
      linarith
    have hκc2 : -(κ * n) <
        κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) - ((G.next ^ q') (start k') : ℕ)) := by
      have := mul_lt_mul_of_pos_left hcoln' hκ
      have := mul_nonneg hκ.le h9
      linarith
    have hκ1 : κ ≤ κ * n := by
      have := mul_le_mul_of_nonneg_left hn hκ.le
      linarith
    have hN : W k q - W k' q' - m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h10 : ((W k q - W k' q' - m : ℤ) : ℝ) ≤ -1 := by
          exact_mod_cast Int.le_sub_one_of_lt hlt
        have := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith
      · have h10 : (1 : ℝ) ≤ ((W k q - W k' q' - m : ℤ) : ℝ) := by
          exact_mod_cast Int.add_one_le_of_lt hgt
        have := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith
    rw [hN] at hkey1 hkey2
    simp only [Int.cast_zero, mul_zero, add_zero] at hkey1 hkey2
    have hcol : (G.next ^ q) (start k) = (G.next ^ q') (start k') := by
      apply Fin.ext
      apply natCast_eq_of_abs_sub_lt_one
      rw [abs_lt]
      constructor
      · by_contra hcon
        have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hκ.le
        linarith
      · by_contra hcon
        have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hκ.le
        linarith
    obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart hcol
    refine ⟨rfl, j, ?_⟩
    have h8 := two_mul_sub_mul_partLength G (start k) hj
    have h7 : s' + j * (2 * π) ∈
        Set.Icc (2 * q * (π / Function.minimalPeriod G.next (start k)))
          ((2 * q + 1) * (π / Function.minimalPeriod G.next (start k))) := by
      rw [← h8]
      constructor
      · have := hq'.1; linarith
      · have := hq'.2; linarith
    have h5 : G.gridCurve (start k) (s' + j * (2 * π)) = G.gridCurve (start k) s' :=
      (periodic_gridCurve G (start k)).int_mul j s'
    have h6 : Set.InjOn (fun t => G.gridCurve (start k) t 1)
        (Set.Icc (2 * q * (π / Function.minimalPeriod G.next (start k)))
          ((2 * q + 1) * (π / Function.minimalPeriod G.next (start k)))) :=
      injOn_of_mul_deriv_pos (contDiff_gridCurve_apply G (start k) 1).continuous.continuousOn
        (fun t ht => gridCurve_deriv_one_pos G (start k) q ht)
    have h11 : s = s' + j * (2 * π) :=
      h6 hq h7 (by
        show G.gridCurve (start k) s 1 = G.gridCurve (start k) (s' + j * (2 * π)) 1
        rw [h5, hy])
    linarith

/-- **Windows.**  The flipped link on the cylinder is isotopic to a link on the cylinder whose
angle increases strictly and stays, along the vertical segment of every column, in a window of
half-width `w` around the angle of the column. -/
theorem exists_windows_isotopic_flipped (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Bijective (G.comp ∘ start)) {κ w r₀ : ℝ} (hκ : 0 < κ)
    (hκn : κ * n < π) (hw : 0 < w) (hwκ : 2 * w < κ) (hr₀ : 1 < r₀) (W : Fin l → ℤ → ℤ)
    (hW : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0)
    (F : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
    (hF : ∀ k s, F k s = G.cylCurve r₀ (start k) (G.flipAngle κ (start k) (W k)) s) :
    ∃ (Θ : Fin l → ℝ → ℝ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
      (∀ k, ContDiff ℝ ∞ (Θ k)) ∧ (∀ k s, 0 < deriv (Θ k) s) ∧
      (∀ k s, Θ k (s + 2 * π) = Θ k s + 2 * π *
        (W k (Function.minimalPeriod G.next (start k)) - W k 0)) ∧
      (∀ k (q : ℤ), ∀ s ∈ Set.Icc (2 * q * (π / Function.minimalPeriod G.next (start k)))
          ((2 * q + 1) * (π / Function.minimalPeriod G.next (start k))),
        |Θ k s - (κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) + 1 / 2) + 2 * π * W k q)| < w) ∧
      (∀ k s, L k s = G.cylCurve r₀ (start k) (Θ k) s) ∧ F.IsotopicB L := by
  have hκn' : κ * n < 2 * π := by linarith [pi_pos]
  -- the distance between the uniform rotation and the flipped angle is bounded
  have hbound : ∀ k, ∃ C, ∀ s,
      |((W k (Function.minimalPeriod G.next (start k)) - W k 0 : ℤ) : ℝ) * s -
        G.flipAngle κ (start k) (W k) s| ≤ C := by
    intro k
    have hper : Function.Periodic (fun s =>
        ((W k (Function.minimalPeriod G.next (start k)) - W k 0 : ℤ) : ℝ) * s -
          G.flipAngle κ (start k) (W k) s) (2 * π) := by
      intro s
      show _ * (s + 2 * π) - G.flipAngle κ (start k) (W k) (s + 2 * π) = _
      rw [flipAngle_add_two_pi G κ (start k) (hW k)]
      push_cast
      ring
    have hcont : Continuous fun s =>
        ((W k (Function.minimalPeriod G.next (start k)) - W k 0 : ℤ) : ℝ) * s -
          G.flipAngle κ (start k) (W k) s :=
      (continuous_const.mul continuous_id).sub (contDiff_flipAngle G κ (start k) (W k)).continuous
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (hper.isBounded_of_continuous (by positivity) hcont)
    exact ⟨C, fun s => hC _ ⟨s, rfl⟩⟩
  choose C hC using hbound
  have hM : ∀ k s, |((W k (Function.minimalPeriod G.next (start k)) - W k 0 : ℤ) : ℝ) * s -
      G.flipAngle κ (start k) (W k) s| ≤ ∑ k, |C k| :=
    fun k s => (hC k s).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
  have hM0 : 0 ≤ ∑ k, |C k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ k, |C k| := ⟨_, rfl⟩
  rw [← hMdef] at hM hM0
  -- the weight of the uniform rotation
  obtain ⟨ε, hε0, hε1, hεM⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * M < w := by
    refine ⟨min 1 (w / (M + 1)), lt_min one_pos (div_pos hw (by linarith)), min_le_left _ _, ?_⟩
    have h1 : min 1 (w / (M + 1)) ≤ w / (M + 1) := min_le_right _ _
    have h2 : w / (M + 1) * M < w := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 hM0).trans_lt h2
  have hwin : ∀ η, 0 ≤ η → η ≤ ε → ∀ k s,
      |G.blendAngle κ (start k) (W k) η s - G.flipAngle κ (start k) (W k) s| < w := by
    intro η hη0 hηε k s
    have h1 : G.blendAngle κ (start k) (W k) η s - G.flipAngle κ (start k) (W k) s =
        η * (((W k (Function.minimalPeriod G.next (start k)) - W k 0 : ℤ) : ℝ) * s -
          G.flipAngle κ (start k) (W k) s) := by
      simp only [blendAngle]
      ring
    rw [h1, abs_mul, abs_of_nonneg hη0]
    exact (mul_le_mul hηε (hM k s) (abs_nonneg _) hε0.le).trans_lt hεM
  -- the family of curves: the weight runs from `0` to `ε`
  have hzero : ∀ k s, G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) (0 * ε)) s =
      F k s := by
    intro k s
    rw [hF]
    simp only [cylCurve, zero_mul, blendAngle_zero]
  have hΓinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k k' s s',
      G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) (u * ε)) s =
        G.cylCurve r₀ (start k') (G.blendAngle κ (start k') (W k') (u * ε)) s' →
      k = k' ∧ ∃ m : ℤ, s - s' = m * (2 * π) := by
    intro u hu k k' s s' h
    rcases hu.1.eq_or_lt with rfl | hupos
    · rw [hzero, hzero] at h
      exact F.injective h
    · have hu1 : u * ε ≤ ε := by nlinarith [hu.2]
      exact cylCurve_blendAngle_injective G hstart.1 hκ hκn hwκ hr₀ hW (mul_pos hupos hε0)
        (hu1.trans hε1) (hwin _ (mul_pos hupos hε0).le hu1) h
  have hsmooth : ∀ k η, ContDiff ℝ ∞ (G.blendAngle κ (start k) (W k) η) := fun k η =>
    (contDiff_blendAngle G κ (start k) (W k)).comp (contDiff_const.prodMk contDiff_id)
  have hΓderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k s,
      deriv (G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) (u * ε))) s ≠ 0 := by
    intro u hu k s
    rcases hu.1.eq_or_lt with rfl | hupos
    · rw [show G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) (0 * ε)) = F k from
        funext (hzero k)]
      exact F.deriv_ne_zero k s
    · have hu1 : u * ε ≤ ε := by nlinarith [hu.2]
      exact deriv_cylCurve_ne_zero G hr₀ (start k) (hsmooth k _)
        (deriv_blendAngle_pos G hκ hκn' (start k) (hW k) (mul_pos hupos hε0) (hu1.trans hε1)
          s).ne'
  have hΓper : ∀ u k, Function.Periodic
      (G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) u)) (2 * π) :=
    fun u k => periodic_cylCurve G r₀ (start k) (blendAngle_add_two_pi G κ (start k) (hW k) u)
  have hΓsmooth : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) (p.1 * ε)) p.2 := by
    intro k
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => G.blendAngle κ (start k) (W k) (p.1 * ε) p.2 :=
      (contDiff_blendAngle G κ (start k) (W k)).comp
        ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
    exact Braid.ClosedBraid.contDiff_cyl
      ((contDiff_const.add ((contDiff_gridCurve_apply G (start k) 2).comp contDiff_snd)).prodMk
        ((contDiff_gridCurve_apply G (start k) 1).comp contDiff_snd)) h1
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun k => G.blendAngle κ (start k) (W k) ε,
    Knot.Link.ofContDiff
      (fun k => G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) (1 * ε)))
      (fun k => contDiff_cylCurve G r₀ (start k) (hsmooth k _)) (fun k => hΓper _ k)
      (hΓderiv 1 hone) (hΓinj 1 hone),
    fun k => hsmooth k ε,
    fun k s => deriv_blendAngle_pos G hκ hκn' (start k) (hW k) hε0 hε1 s,
    fun k s => by
      show G.blendAngle κ (start k) (W k) ε (s + 2 * π) = _
      rw [blendAngle_add_two_pi G κ (start k) (hW k)]
      push_cast
      ring,
    ?_, fun k s => by simp, ?_⟩
  · intro k q s hs
    have := hwin ε hε0.le le_rfl k s
    rwa [flipAngle_of_mem_vertical G κ (start k) (W k) q hs] at this
  · exact Knot.Link.isotopic_of_curveFamily F _
      (fun u k s => G.cylCurve r₀ (start k) (G.blendAngle κ (start k) (W k) (u * ε)) s)
      hΓsmooth (fun u _ k => hΓper _ k) hΓderiv hΓinj hzero (fun k s => rfl)

end Diagram

end Grid
