/-
Dehn twists of the lower torus of a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceMap

/-!
# Twists of the lower torus

A double torus has diffeomorphisms which are the identity on the upper torus off squares about the
holes, and are Dehn twists of the lower torus.

## Main definitions

* `FurtherProofs.PropertyP.planeTwist`: the twist in the coordinates of the lower torus.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.exists_lowerTwist`: the diffeomorphism.
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function which grows by one over every interval of length one and is constant on the greater
part of it. -/
def steepTurns (y : ℝ) : ℝ := stair (fun q => (q / 4 : ℤ)) (8 * y + 7 / 2)

theorem contDiff_steepTurns : ContDiff ℝ ∞ steepTurns :=
  (contDiff_stair _).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem steepTurns_add_int (y : ℝ) (n : ℤ) : steepTurns (y + n) = steepTurns y + n := by
  have h : 8 * (y + n) + 7 / 2 = 8 * y + 7 / 2 + 2 * (4 * n : ℤ) := by
    push_cast
    ring
  have h1 : ∀ q : ℤ, (q + 4 * n) / 4 = q / 4 + n := fun q => by omega
  rw [steepTurns, steepTurns, h, ← stair_shift]
  simp only [stair, h1]
  push_cast
  ring

theorem steepTurns_eq_zero {y : ℝ} (hy : |y| ≤ 7 / 16) : steepTurns y = 0 := by
  rw [abs_le] at hy
  have h : ∀ q : ℤ, 0 ≤ q → q < 3 → 2 * (q : ℝ) ≤ 8 * y + 7 / 2 → 8 * y + 7 / 2 ≤ 2 * q + 3 →
      steepTurns y = 0 := fun q h0 h3 h1 h2 => by
    rw [steepTurns, stair_eq _ h1 h2, show q / 4 = 0 by omega, show (q + 1) / 4 = 0 by omega]
    simp
  rcases le_or_gt (8 * y + 7 / 2) 3 with h1 | h1
  · exact h 0 le_rfl (by norm_num) (by push_cast; linarith [hy.1]) (by push_cast; linarith)
  rcases le_or_gt (8 * y + 7 / 2) 5 with h2 | h2
  · exact h 1 (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact h 2 (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith [hy.2])

/-- The Dehn twist of the plane along the vector `⟨-q, p⟩`, `s` times. -/
def planeTwist (p q s : ℤ) (z : ℂ) : ℂ :=
  z + (s * steepTurns (p * z.re + q * z.im)) • (⟨-q, p⟩ : ℂ)

theorem contDiff_planeTwist (p q s : ℤ) : ContDiff ℝ ∞ (planeTwist p q s) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (p : ℝ) * z.re + q * z.im :=
    (contDiff_const.mul Complex.reCLM.contDiff).add (contDiff_const.mul Complex.imCLM.contDiff)
  exact contDiff_id.add ((contDiff_const.mul (contDiff_steepTurns.comp h1)).smul contDiff_const)

theorem planeTwist_neg (p q s : ℤ) (z : ℂ) : planeTwist p q (-s) (planeTwist p q s z) = z := by
  have h : (p : ℝ) * (planeTwist p q s z).re + q * (planeTwist p q s z).im =
      p * z.re + q * z.im := by
    simp only [planeTwist, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  rw [planeTwist, h, planeTwist]
  push_cast
  module

theorem planeTwist_add (p q s : ℤ) (z : ℂ) (m n : ℤ) :
    planeTwist p q s (z + ⟨m, n⟩) = planeTwist p q s z +
      ⟨(m - s * q * (p * m + q * n) : ℤ), (n + s * p * (p * m + q * n) : ℤ)⟩ := by
  have h : (p : ℝ) * (z + ⟨m, n⟩).re + q * (z + ⟨m, n⟩).im =
      p * z.re + q * z.im + (p * m + q * n : ℤ) := by
    simp only [Complex.add_re, Complex.add_im]
    push_cast
    ring
  rw [planeTwist, h, steepTurns_add_int, planeTwist]
  apply Complex.ext <;> simp <;> ring

/-- The twist is the identity about the holes. -/
theorem planeTwist_eq_self {p q : ℤ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (s : ℤ) {z : ℂ}
    (hz : |z.re| + |z.im| ≤ 7 / 16) : planeTwist p q s z = z := by
  have hp' : |(p : ℝ)| ≤ 1 := by exact_mod_cast hp
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h1 := mul_le_of_le_one_left (abs_nonneg z.re) hp'
  have h2 := mul_le_of_le_one_left (abs_nonneg z.im) hq'
  rw [← abs_mul] at h1 h2
  rw [planeTwist, steepTurns_eq_zero ((abs_add_le _ _).trans (by linarith)), mul_zero, zero_smul,
    add_zero]

theorem planeTwist_mem {p q : ℤ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (s : ℤ) {z : ℂ}
    (hz : z ∈ holedPlane) : planeTwist p q s z ∈ holedPlane := by
  intro m n
  by_contra h
  simp only [not_or, not_lt] at h
  set w := planeTwist p q s z - ⟨m, n⟩ with hw
  have h1 : |w.re| ≤ 1 / 8 ∧ |w.im| ≤ 1 / 8 := h
  have h2 := planeTwist_neg p q s z
  rw [← sub_add_cancel (planeTwist p q s z) ⟨m, n⟩, ← hw, planeTwist_add,
    planeTwist_eq_self hp hq _ (by linarith [h1.1, h1.2])] at h2
  rw [← h2] at hz
  have h3 := lt_max_of_mem_holedPlane (mem_holedPlane_of_add hz)
  exact (max_le h1.1 h1.2).not_gt h3

/-- The points of the lower torus in the part of the upper one off squares about the holes. -/
theorem abs_add_abs_ringInversion_le {w : ℂ} (hw : 1 / 5 < max |w.re| |w.im|) :
    |(ringInversion w).re| + |(ringInversion w).im| ≤ 7 / 16 := by
  have h1 : Complex.normSq w = |w.re| ^ 2 + |w.im| ^ 2 := by
    rw [Complex.normSq_apply, sq_abs, sq_abs, sq, sq]
  have h2 : 0 < |w.re| ^ 2 + |w.im| ^ 2 := by
    rcases lt_max_iff.1 hw with h | h <;> nlinarith [abs_nonneg w.re, abs_nonneg w.im]
  rw [ringInversion, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    ← mul_add, h1, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  rcases lt_max_iff.1 hw with h | h <;>
    nlinarith [sq_nonneg (14 * |w.re| - 1), sq_nonneg (14 * |w.im| - 1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R} {p q : ℤ}

/-- The twist of the lower torus as a map. -/
theorem IsDoubleTorus.exists_lowerTwist_map (h : IsDoubleTorus I up low) (hp : |p| ≤ 1)
    (hq : |q| ≤ 1) (s : ℤ) : ∃ φ : R → R, ContMDiff I I ∞ φ ∧ (∀ z ∈ widePlane, φ (up z) = up z) ∧
      ∀ z ∈ holedPlane, φ (low z) = low (planeTwist p q s z) := by
  have hl := h.isHoledTorus_low
  have hu := h.isHoledTorus_up
  refine h.exists_map (fun z hz =>
      (hu.isLocalDiffeomorphAt z (widePlane_subset hz)).contMDiffAt.contMDiffWithinAt)
    (fun z hz m n => hu.add_eq (widePlane_subset hz) m n) (fun z hz =>
      ((hl.isLocalDiffeomorphAt _ (planeTwist_mem hp hq s hz)).contMDiffAt.comp z
        (contDiff_planeTwist p q s).contMDiff.contMDiffAt).contMDiffWithinAt)
    (fun z hz m n => ?_) fun w hw hw' => ?_
  · show low _ = low _
    rw [planeTwist_add, hl.add_eq (planeTwist_mem hp hq s hz)]
  · rw [planeTwist_eq_self hp hq s (abs_add_abs_ringInversion_le hw'), h.up_eq hw]

/-- **The twist of the lower torus.** -/
theorem IsDoubleTorus.exists_lowerTwist (h : IsDoubleTorus I up low) (hp : |p| ≤ 1)
    (hq : |q| ≤ 1) : ∃ Φ : R ≃ₘ^∞⟮I, I⟯ R, (∀ z ∈ widePlane, Φ (up z) = up z) ∧
      ∀ z ∈ holedPlane, Φ (low z) = low (planeTwist p q 1 z) := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.exists_lowerTwist_map hp hq 1
  obtain ⟨ψ, hψ, h3, h4⟩ := h.exists_lowerTwist_map hp hq (-1)
  refine ⟨⟨⟨φ, ψ, fun x => ?_, fun x => ?_⟩, hφ, hψ⟩, h1, h2⟩
  · obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.exists_eq_or x
    · rw [h1 z hz, h3 z hz]
    · rw [h2 z hz, h4 _ (planeTwist_mem hp hq 1 hz), planeTwist_neg]
  · obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.exists_eq_or x
    · rw [h3 z hz, h1 z hz]
    · rw [h4 z hz, h2 _ (planeTwist_mem hp hq (-1) hz)]
      exact congrArg low (planeTwist_neg p q (-1) z)

end FurtherProofs.PropertyP
