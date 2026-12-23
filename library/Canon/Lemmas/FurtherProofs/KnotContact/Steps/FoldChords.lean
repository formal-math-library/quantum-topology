/-
The chords near a pair of chords that are born together.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineFamily

/-!
# The chords near a fold

Near a pair of chords that are born together there are no further chords, and the longer one is not
twice as long as the shorter one.

## Main results

* `KnotContact.LineFamily.IsFold.exists_eq_point`: the chords near a fold.
* `KnotContact.LineFamily.IsFold.length_lt`: their lengths.
-/

open Set Metric

noncomputable section

namespace KnotContact.LineFamily

open Compactness (Chord)

variable {F : LineFamily} {L : Set Phase} {r b ϱ a ε : ℝ} {h : ℝ → ℝ}

theorem reebFlow_point (F : LineFamily) (ζ : ℂ × ℂ) (z τ : ℝ) :
    reebFlow τ (F.point ζ z 1) = F.point ζ (z + τ) 1 := by
  simp [reebFlow, point, add_smul, add_assoc]

/-- A segment of the Reeb flow in the region is on one line. -/
theorem IsContact.exists_eq_point (hF : F.IsContact r b) {x : Phase} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hx : ‖x.2‖ = 1) (h : ∀ τ ∈ Icc 0 ℓ, reebFlow τ x ∈ F.region r b) :
    ∃ ζ ∈ ball (0 : ℂ × ℂ) r, ∃ z : ℝ, -r < z ∧ z + ℓ < b + r ∧ x = F.point ζ z 1 := by
  have key : ∀ τ ∈ Icc 0 ℓ, ∃ ζ ∈ ball (0 : ℂ × ℂ) r, ∃ z ∈ Ioo (-r) (b + r),
      reebFlow τ x = F.point ζ z 1 := by
    intro τ hτ
    obtain ⟨ζ, hζ, z, hz, t, ht, h1⟩ := h τ hτ
    have h2 : t = 1 := by
      simpa [reebFlow, point, norm_smul, hF.norm_direction ζ hζ, hx, abs_of_pos ht] using
        (congrArg (fun y => ‖y.2‖) h1).symm
    exact ⟨ζ, hζ, z, hz, h2 ▸ h1⟩
  obtain ⟨ζ, hζ, z, hz, h1⟩ := key 0 ⟨le_rfl, hℓ⟩
  have h0 : x = F.point ζ z 1 := by simpa [reebFlow] using h1
  refine ⟨ζ, hζ, z, hz.1, ?_, h0⟩
  by_contra! hcon
  obtain ⟨ζ', hζ', z', hz', h2⟩ := key (b + r - z) ⟨by linarith [hz.2], by linarith⟩
  obtain ⟨δ, hδ, h3⟩ := exists_between (lt_min (sub_pos.2 hz.2) (neg_lt_iff_pos_add.1 hz'.1))
  obtain ⟨h4, h5⟩ := lt_min_iff.1 h3
  have h6 := hF.injOn (x₁ := (ζ, b + r - δ)) (x₂ := (ζ', z' - δ))
    ⟨hζ, by linarith [hz.1], by linarith⟩ ⟨hζ', by linarith, by linarith [hz'.2]⟩ (by
      have h7 := congrArg (reebFlow (-δ)) h2
      rw [h0, reebFlow_point, reebFlow_point, reebFlow_point] at h7
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using h7)
  linarith [hz'.2, congrArg Prod.snd h6]

/-- The position of a point of the second sheet. -/
theorem IsFold.lt_position (hF : F.IsFold L r b ϱ a ε h) {ζ : ℂ × ℂ} (hζ : ζ ∈ ball 0 r) :
    r < h ζ.1.re + ε * ζ.2.re ^ 2 / 2 := by
  rw [mem_ball_zero_iff] at hζ
  have h2 := abs_lt.1 (hF.abs_sub_lt ζ.1.re (abs_lt.1 (((Complex.abs_re_le_norm _).trans
    (norm_fst_le ζ)).trans_lt hζ)))
  have h3 := ((Complex.abs_re_le_norm _).trans (norm_snd_le ζ)).trans_lt hζ
  have h4 : |ε * ζ.2.re ^ 2 / 2| ≤ r / 2 := by
    rw [abs_div, abs_mul, hF.abs_eq_one, one_mul, abs_of_pos (two_pos (α := ℝ)), abs_pow]
    nlinarith [abs_nonneg ζ.2.re, hF.lt_one]
  linarith [abs_le.1 h4, hF.lt_length]

/-- **The chords near a fold** are the two chords of the fold. -/
theorem IsFold.exists_eq_point (hF : F.IsFold L r b ϱ a ε h) (c : Chord L)
    (hc : ∀ τ ∈ Icc 0 c.length, reebFlow τ c.start ∈ F.region r b) :
    ∃ s : ℝ, |s| = a ∧ c.start = F.point (s, 0) 0 1 ∧ c.length = h s := by
  obtain ⟨ζ, hζ, z, h1, h2, h3⟩ := hF.toIsContact.exists_eq_point c.length_pos.le c.norm_start hc
  have hℓ := c.length_pos
  have h4 := (hF.mem_iff ζ hζ z ⟨h1, by linarith⟩ 1 one_pos).1 (h3 ▸ c.start_mem)
  have h5 := (hF.mem_iff ζ hζ (z + c.length) ⟨by linarith, h2⟩ 1 one_pos).1 (by
    rw [← reebFlow_point, ← h3]
    exact c.finish_mem)
  have hr := hF.pos
  have h6 := hF.lt_position hζ
  obtain ⟨h7, h8, rfl⟩ := h4.resolve_right fun h7 => by
    rcases h5 with h8 | h8 <;> linarith [h7.2.2, h8.2.2]
  obtain ⟨h9, h10, h11⟩ := h5.resolve_left fun h9 => by linarith [h9.2.2]
  have hε : ε ≠ 0 := fun h => by simpa [h] using hF.abs_eq_one
  have h12 : ζ.2 = 0 := Complex.ext (by simpa [h8, hε] using h10.symm) h8
  have h13 : |ζ.1.re| < r :=
    ((Complex.abs_re_le_norm _).trans (norm_fst_le ζ)).trans_lt (mem_ball_zero_iff.1 hζ)
  have hrϱ := hF.lt_radius
  have h14 : ζ.1.re ^ 2 = a ^ 2 := by
    have h15 : √(ϱ ^ 2 - ζ.1.re ^ 2) = √(ϱ ^ 2 - a ^ 2) := by
      rw [h7, arcHeight] at h9
      linarith
    have h16 := abs_lt.1 h13
    have h17 := hF.lt
    have h18 := hF.nonneg
    rw [Real.sqrt_inj (by nlinarith) (by nlinarith)] at h15
    linarith
  refine ⟨ζ.1.re, ?_, ?_, by simpa [h12] using h11⟩
  · rw [← abs_of_nonneg hF.nonneg]
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h14
  · rw [h3]
    congr 1
    exact Prod.ext (Complex.ext rfl h7) h12

/-- **The lengths of the chords at a fold.** -/
theorem IsFold.length_lt (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) :
    h (-a) < h a ∧ h a < 2 * h (-a) := by
  have hlt := hF.lt
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc (-a) a) (fun x hx => (hF.hasDerivAt x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt) (fun x hx => ?_)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [(hF.hasDerivAt x hx').deriv]
    refine mul_pos (hF.density_pos x hx') (sub_pos.2 (Real.sqrt_lt_sqrt ?_ ?_))
    · nlinarith [hF.lt_radius]
    · nlinarith [hx.1, hx.2]
  · have h1 := abs_lt.1 (hF.abs_sub_lt a ⟨by linarith, hlt⟩)
    have h2 := abs_lt.1 (hF.abs_sub_lt (-a) ⟨by linarith, by linarith⟩)
    linarith [hF.lt_length, hF.pos]

end KnotContact.LineFamily

end
