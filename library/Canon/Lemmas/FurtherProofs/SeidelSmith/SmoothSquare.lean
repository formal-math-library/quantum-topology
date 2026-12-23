import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth approximation with given values on the boundary of the square

A continuous function on the unit square that agrees on the boundary with a smooth one is a
uniform limit of smooth functions with the same boundary values, and likewise for an interval.

## Main results

* `SeidelSmith.exists_contDiff_near_of_ends`: paths with given ends.
* `SeidelSmith.exists_contDiff_near_of_edges`: squares with given edges.
-/

open Set
open scoped ContDiff

namespace SeidelSmith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A convex combination of two vectors of norm less than `ε` has norm less than `ε`. -/
theorem norm_combination_lt {ε r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v w : F} (hv : ‖v‖ < ε)
    (hw : ‖w‖ < ε) : ‖(1 - r) • v + r • w‖ < ε := by
  have h := (convex_ball (0 : F) ε) (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw)
    (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
  exact mem_ball_zero_iff.1 h

/-- A continuous path is near smooth ones with the same ends. -/
theorem exists_contDiff_near_of_ends {f : ℝ → F} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖g s - f s‖ < ε := by
  obtain ⟨P, hP, hd, -⟩ := hf.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε / 2)
    continuous_const fun _ => half_pos hε
  have hd' : ∀ s, ‖f s - P s‖ < ε / 2 := fun s => by
    rw [← dist_eq_norm, dist_comm]; exact hd s
  refine ⟨fun s => P s + ((1 - s) • (f 0 - P 0) + s • (f 1 - P 1)), ?_, by simp, by simp,
    fun s hs => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun s : ℝ => (1 - s) • (f 0 - P 0) :=
      (contDiff_const.sub contDiff_id).smul contDiff_const
    have h2 : ContDiff ℝ ∞ fun s : ℝ => s • (f 1 - P 1) := contDiff_id.smul contDiff_const
    exact hP.add (h1.add h2)
  · calc ‖P s + ((1 - s) • (f 0 - P 0) + s • (f 1 - P 1)) - f s‖
        = ‖((1 - s) • (f 0 - P 0) + s • (f 1 - P 1)) - (f s - P s)‖ := by congr 1; abel
      _ ≤ ‖(1 - s) • (f 0 - P 0) + s • (f 1 - P 1)‖ + ‖f s - P s‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (norm_combination_lt hs (hd' 0) (hd' 1)) (hd' s)
      _ = ε := add_halves ε

/-- The bilinear correction that makes a function of two variables vanish on the four lines
through the edges of the unit square. -/
def edgeCorrection (P : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  P x - ((1 - x.1) • P (0, x.2) + x.1 • P (1, x.2)) -
      ((1 - x.2) • P (x.1, 0) + x.2 • P (x.1, 1)) +
    ((1 - x.1) • ((1 - x.2) • P (0, 0) + x.2 • P (0, 1)) +
      x.1 • ((1 - x.2) • P (1, 0) + x.2 • P (1, 1)))

/-- The corrected function is smooth. -/
theorem contDiff_edgeCorrection {P : ℝ × ℝ → F} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (edgeCorrection P) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 := contDiff_snd
  have c1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 - x.1 := contDiff_const.sub h1
  have c2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 - x.2 := contDiff_const.sub h2
  have e : ∀ a : ℝ, ContDiff ℝ ∞ fun x : ℝ × ℝ => P (a, x.2) := fun a =>
    hP.comp (contDiff_const.prodMk h2)
  have e' : ∀ a : ℝ, ContDiff ℝ ∞ fun x : ℝ × ℝ => P (x.1, a) := fun a =>
    hP.comp (h1.prodMk contDiff_const)
  have k : ∀ v : F, ContDiff ℝ ∞ fun _ : ℝ × ℝ => v := fun _ => contDiff_const
  exact ((hP.sub ((c1.smul (e 0)).add (h1.smul (e 1)))).sub
    ((c2.smul (e' 0)).add (h2.smul (e' 1)))).add
      ((c1.smul ((c2.smul (k _)).add (h2.smul (k _)))).add
        (h1.smul ((c2.smul (k _)).add (h2.smul (k _)))))

/-- The corrected function vanishes on the line over `0`. -/
theorem edgeCorrection_zero_left (P : ℝ × ℝ → F) (s : ℝ) : edgeCorrection P (0, s) = 0 := by
  simp [edgeCorrection]

/-- The corrected function vanishes on the line over `1`. -/
theorem edgeCorrection_one_left (P : ℝ × ℝ → F) (s : ℝ) : edgeCorrection P (1, s) = 0 := by
  simp [edgeCorrection]

/-- The corrected function vanishes on the line at `0`. -/
theorem edgeCorrection_zero_right (P : ℝ × ℝ → F) (r : ℝ) : edgeCorrection P (r, 0) = 0 := by
  simp [edgeCorrection]

/-- The corrected function vanishes on the line at `1`. -/
theorem edgeCorrection_one_right (P : ℝ × ℝ → F) (r : ℝ) : edgeCorrection P (r, 1) = 0 := by
  simp [edgeCorrection]

/-- A continuous function that agrees on the edges of the unit square with the smooth function
`b` is near smooth ones that agree with `b` on the lines through the edges. -/
theorem exists_contDiff_near_of_edges {h b : ℝ × ℝ → F} (hh : Continuous h)
    (hb : ContDiff ℝ ∞ b) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, h (0, s) = b (0, s))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, h (1, s) = b (1, s))
    (h2 : ∀ r ∈ Icc (0 : ℝ) 1, h (r, 0) = b (r, 0))
    (h3 : ∀ r ∈ Icc (0 : ℝ) 1, h (r, 1) = b (r, 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ × ℝ → F, ContDiff ℝ ∞ g ∧ (∀ s, g (0, s) = b (0, s) ∧ g (1, s) = b (1, s)) ∧
      (∀ r, g (r, 0) = b (r, 0) ∧ g (r, 1) = b (r, 1)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖g (r, s) - h (r, s)‖ < ε := by
  obtain ⟨P, hP, hd, -⟩ := (hh.sub hb.continuous).exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ => ε / 4) continuous_const fun _ => by linarith
  have hd' : ∀ x, ‖P x - (h x - b x)‖ < ε / 4 := fun x => by
    rw [← dist_eq_norm]; exact hd x
  have hs : ∀ x, h x = b x → ‖P x‖ < ε / 4 := fun x hx => by
    simpa [hx] using hd' x
  refine ⟨fun x => b x + edgeCorrection P x, hb.add (contDiff_edgeCorrection hP),
    fun s => ⟨by simp [edgeCorrection_zero_left], by simp [edgeCorrection_one_left]⟩,
    fun r => ⟨by simp [edgeCorrection_zero_right], by simp [edgeCorrection_one_right]⟩,
    fun r hr s hs' => ?_⟩
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 := norm_combination_lt hr (hs _ (h0 s hs')) (hs _ (h1 s hs'))
  have e2 := norm_combination_lt hs' (hs _ (h2 r hr)) (hs _ (h3 r hr))
  have e3 := norm_combination_lt hr
    (norm_combination_lt hs' (hs _ (h0 0 z)) (hs _ (h0 1 o)))
    (norm_combination_lt hs' (hs _ (h1 0 z)) (hs _ (h1 1 o)))
  have e0 := hd' (r, s)
  calc ‖b (r, s) + edgeCorrection P (r, s) - h (r, s)‖
      = ‖(P (r, s) - (h (r, s) - b (r, s))) - ((1 - r) • P (0, s) + r • P (1, s)) -
          ((1 - s) • P (r, 0) + s • P (r, 1)) +
          ((1 - r) • ((1 - s) • P (0, 0) + s • P (0, 1)) +
            r • ((1 - s) • P (1, 0) + s • P (1, 1)))‖ := by
        congr 1
        simp only [edgeCorrection]
        abel
    _ ≤ ‖P (r, s) - (h (r, s) - b (r, s))‖ + ‖(1 - r) • P (0, s) + r • P (1, s)‖ +
          ‖(1 - s) • P (r, 0) + s • P (r, 1)‖ +
          ‖(1 - r) • ((1 - s) • P (0, 0) + s • P (0, 1)) +
            r • ((1 - s) • P (1, 0) + s • P (1, 1))‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ < ε := by linarith

end SeidelSmith
