/-
Loops of configurations of bundles that turn around a ring.
-/
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Homfly.Satellite.RingChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Bundles on a ring

Let the strands of a word on `l` strands move quickly at the start of a turn.  Their copies in
`m` bundles, the bundle `j` seen at the angle `(θ + 2 π j) / m` of the pattern, sit on a ring
around the core circle, and the bundles make `n / m` turns of the ring in a turn around the core.
For the parameter `s = 0` the position in a bundle is that of the pattern in a tube along the
torus knot of type `(m, n)`; for `s = 1` the places of the pattern are spread evenly along the
ring and the height of the pattern becomes the distance.

## Main definitions

* `Homfly.bundleSucc`: the monodromy of the bundles.
* `Homfly.bundleSigma`, `Homfly.bundleAngle`: the distance and the angle of a strand.
* `Homfly.bundleR`, `Homfly.bundleZ`: the loop of configurations.

## Main results

* `Homfly.isConfLoop_bundle`, `Homfly.confHomotopic_bundle`.
* `Homfly.bundleAngle_window`: the places while the bundles rest.
-/

noncomputable section

namespace Homfly

open Set AnnulusLoop
open Braid (IsConfLoop ConfHomotopic strand strandPerm pathLoopR pathLoopZ ReadsOn)
open Braid.ClosedBraid
open scoped ContDiff

variable {m l : ℕ}

/-- The monodromy of the bundles: the bundle `j` becomes the bundle `j + 1`, and the last one
becomes the first with its strands permuted by `π`. -/
def bundleSucc (m : ℕ) (π : Equiv.Perm (Fin l)) : Equiv.Perm (Fin m × Fin l) :=
  Equiv.prodShear (finRotate m) fun j => if (j : ℕ) + 1 = m then π else Equiv.refl _

/-- The depth reached after one turn of the pattern, so that it rests after the angle `π / m`. -/
def patternDepth (m : ℕ) (u : List (Fin (l - 1) × Bool)) : ℝ :=
  2 * m * (u.length + 1)

/-- The radii of the pattern. -/
def patternR (m : ℕ) (u : List (Fin (l - 1) × Bool)) : Fin l → ℝ → ℝ :=
  pathLoopR (strandPerm u) (strand u) (patternDepth m u)

/-- The heights of the pattern. -/
def patternZ (m : ℕ) (u : List (Fin (l - 1) × Bool)) : Fin l → ℝ → ℝ :=
  pathLoopZ (strandPerm u) (strand u) (patternDepth m u)

/-- The angle of the pattern seen in the bundle `j`. -/
def bundlePhase (m : ℕ) (j : Fin m) (θ : ℝ) : ℝ :=
  (θ + 2 * Real.pi * (j : ℕ)) / m

/-- The distance of a strand from the core circle, for the parameter `s`. -/
def bundleSigma (m : ℕ) (u : List (Fin (l - 1) × Bool)) (s : ℝ) (x : Fin m × Fin l) (θ : ℝ) :
    ℝ :=
  (2 + ((1 - s) * (3 / 2 - squash (patternR m u x.2 (bundlePhase m x.1 θ))) -
    s * patternZ m u x.2 (bundlePhase m x.1 θ) / 2)) / 8

/-- The angle of a strand on the ring, for the parameter `s` and the change `Φ` of the angle. -/
def bundleAngle (m : ℕ) (n : ℤ) (u : List (Fin (l - 1) × Bool)) (s : ℝ) (Φ : ℝ → ℝ)
    (x : Fin m × Fin l) (θ : ℝ) : ℝ :=
  n * ((1 - s) * θ + s * Φ θ + 2 * Real.pi * (x.1 : ℕ)) / m +
    (1 - s) * (Real.arctan (patternZ m u x.2 (bundlePhase m x.1 θ)) / m) +
    s * ((Real.pi + 2 * Real.pi * ((l : ℝ) - patternR m u x.2 (bundlePhase m x.1 θ))) /
      (m * l : ℕ))

/-- The radii of the bundles. -/
def bundleR (m : ℕ) (n : ℤ) (u : List (Fin (l - 1) × Bool)) (a t s : ℝ) (Φ : ℝ → ℝ)
    (x : Fin m × Fin l) (θ : ℝ) : ℝ :=
  ringR a t (bundleSigma m u s x θ) (bundleAngle m n u s Φ x θ)

/-- The heights of the bundles. -/
def bundleZ (m : ℕ) (n : ℤ) (u : List (Fin (l - 1) × Bool)) (a s : ℝ) (Φ : ℝ → ℝ)
    (x : Fin m × Fin l) (θ : ℝ) : ℝ :=
  ringZ a (bundleSigma m u s x θ) (bundleAngle m n u s Φ x θ)

variable {n : ℤ} {u : List (Fin (l - 1) × Bool)}

/-! ### The pattern -/

/-- The depth is positive and at least the length of the word. -/
theorem patternDepth_mem (hm : 0 < m) :
    0 < patternDepth m u ∧ (u.length : ℝ) ≤ patternDepth m u := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  unfold patternDepth
  constructor <;> nlinarith

/-- The pattern is a loop of configurations. -/
theorem isConfLoop_pattern (hm : 0 < m) :
    IsConfLoop (strandPerm u) (patternR m u) (patternZ m u) :=
  Braid.isConfLoop_pathLoop (Braid.isBraidPath_strand u (patternDepth_mem hm).2)
    (Braid.strand_injective u)

/-- The pattern stays in a fixed box. -/
theorem pattern_bounds (b : Fin l) (θ : ℝ) :
    1 ≤ patternR m u b θ ∧ patternR m u b θ ≤ l ∧ |patternZ m u b θ| ≤ 1 / 2 := by
  unfold patternR patternZ pathLoopR pathLoopZ Braid.monodromyExtend
  refine ⟨?_, ?_, ?_⟩
  · linarith [(Braid.strand_re_mem u ((strandPerm u ^ Braid.turns θ) b) (patternDepth m u *
      ((θ - Braid.turns θ * (2 * Real.pi)) / (2 * Real.pi)))).2]
  · linarith [(Braid.strand_re_mem u ((strandPerm u ^ Braid.turns θ) b) (patternDepth m u *
      ((θ - Braid.turns θ * (2 * Real.pi)) / (2 * Real.pi)))).1]
  · rw [abs_neg]
    exact Braid.strand_abs_im_le u _ _

/-- After the angle `π / m` the pattern rests. -/
theorem pattern_rest (hm : 0 < m) (b : Fin l) {φ : ℝ}
    (hφ : φ ∈ Icc (Real.pi / m) (2 * Real.pi)) :
    patternR m u b φ = (l : ℝ) - (strandPerm u b : ℕ) ∧ patternZ m u b φ = 0 := by
  have hπ := Real.pi_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hp := Braid.isBraidPath_strand u (patternDepth_mem (u := u) hm).2
  have hI : φ ∈ Icc 0 (2 * Real.pi) := ⟨le_trans (by positivity) hφ.1, hφ.2⟩
  have h1 : Real.pi ≤ φ * m := (div_le_iff₀ hm').1 hφ.1
  have hd : (u.length : ℝ) ≤ patternDepth m u * (φ / (2 * Real.pi)) := by
    rw [patternDepth, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) u.length]
  rw [patternR, patternZ, Braid.pathLoopR_of_mem_Icc hp b hI,
    Braid.pathLoopZ_of_mem_Icc hp b hI, Braid.strand_of_length_le u b hd]
  simp

/-- Up to the angle `π / m` the pattern reads the word. -/
theorem readsOn_pattern (hm : 0 < m) :
    ReadsOn (patternR m u) (patternZ m u) u (Equiv.refl (Fin l)) 0 (Real.pi / m) := by
  have hπ := Real.pi_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨hΛ, hΛ'⟩ := patternDepth_mem (u := u) hm
  have hp := Braid.isBraidPath_strand u hΛ'
  have hI : Icc (0 : ℝ) (Real.pi / m) ⊆ Icc 0 (2 * Real.pi) := Icc_subset_Icc le_rfl <| by
    rw [div_le_iff₀ hm']
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have harg : ∀ θ, (θ - 0) / (2 * Real.pi / patternDepth m u) =
      patternDepth m u * (θ / (2 * Real.pi)) := fun θ => by
    rw [sub_zero]
    field_simp
  refine Braid.readsOn_of_strand (l : ℝ) (div_pos Real.two_pi_pos hΛ) u (Equiv.refl _)
    (by positivity) ?_ ?_ ?_
  · rw [zero_add, div_mul_eq_mul_div, div_le_div_iff₀ hΛ hm', patternDepth]
    nlinarith [mul_pos hπ hm']
  · intro θ hθ b
    rw [patternR, Braid.pathLoopR_of_mem_Icc hp b (hI hθ), harg]
    rfl
  · intro θ hθ b
    rw [patternZ, Braid.pathLoopZ_of_mem_Icc hp b (hI hθ), harg]
    rfl

/-! ### The family -/

/-- One turn of a strand. -/
theorem pattern_phase_succ (hm : 0 < m) (x : Fin m × Fin l) (θ : ℝ) :
    patternR m u x.2 (bundlePhase m x.1 (θ + 2 * Real.pi)) =
        patternR m u (bundleSucc m (strandPerm u) x).2
          (bundlePhase m (bundleSucc m (strandPerm u) x).1 θ) ∧
      patternZ m u x.2 (bundlePhase m x.1 (θ + 2 * Real.pi)) =
        patternZ m u (bundleSucc m (strandPerm u) x).2
          (bundlePhase m (bundleSucc m (strandPerm u) x).1 θ) := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hc := isConfLoop_pattern (u := u) hm
  have h1 : ((finRotate m x.1 : Fin m) : ℕ) = ((x.1 : ℕ) + 1) % m := val_finRotate x.1
  by_cases hj : (x.1 : ℕ) + 1 = m
  · have e : bundlePhase m x.1 (θ + 2 * Real.pi) =
        bundlePhase m (finRotate m x.1) θ + 2 * Real.pi := by
      rw [hj, Nat.mod_self] at h1
      have hj' : ((x.1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast hj
      simp only [bundlePhase, h1, Nat.cast_zero]
      field_simp
      linear_combination 2 * Real.pi * hj'
    simp only [bundleSucc, Equiv.prodShear_apply, if_pos hj, e, hc.shift_r, hc.shift_z, and_self]
  · have e : bundlePhase m x.1 (θ + 2 * Real.pi) = bundlePhase m (finRotate m x.1) θ := by
      rw [Nat.mod_eq_of_lt (lt_of_le_of_ne x.1.isLt hj)] at h1
      simp only [bundlePhase, h1]
      push_cast
      ring
    simp only [bundleSucc, Equiv.prodShear_apply, if_neg hj, e, Equiv.refl_apply, and_self]

/-- One turn keeps the distance. -/
theorem bundleSigma_succ (hm : 0 < m) (s : ℝ) (x : Fin m × Fin l) (θ : ℝ) :
    bundleSigma m u s x (θ + 2 * Real.pi) =
      bundleSigma m u s (bundleSucc m (strandPerm u) x) θ := by
  obtain ⟨h1, h2⟩ := pattern_phase_succ (u := u) hm x θ
  rw [bundleSigma, bundleSigma, h1, h2]

/-- One turn changes the angle to that of the next strand, up to `n` turns after the last
bundle. -/
theorem bundleAngle_succ (hm : 0 < m) (s : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi) (x : Fin m × Fin l) (θ : ℝ) :
    bundleAngle m n u s Φ x (θ + 2 * Real.pi) =
      bundleAngle m n u s Φ (bundleSucc m (strandPerm u) x) θ +
        ((if (x.1 : ℕ) + 1 = m then n else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := pattern_phase_succ (u := u) hm x θ
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hr : ((finRotate m x.1 : Fin m) : ℕ) = ((x.1 : ℕ) + 1) % m := val_finRotate x.1
  rw [bundleAngle, bundleAngle, h1, h2, hΦ, show (bundleSucc m (strandPerm u) x).1 =
    finRotate m x.1 from rfl]
  by_cases hj : (x.1 : ℕ) + 1 = m
  · rw [hj, Nat.mod_self] at hr
    have hj' : ((x.1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast hj
    simp only [hr, if_pos hj, Nat.cast_zero]
    field_simp
    linear_combination (n : ℝ) * 2 * Real.pi * hj'
  · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne x.1.isLt hj)] at hr
    simp only [hr, if_neg hj, Int.cast_zero]
    push_cast
    ring

/-- The distances lie strictly between `0` and `1/2`. -/
theorem bundleSigma_mem (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : Fin m × Fin l)
    (θ : ℝ) : bundleSigma m u s x θ ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hp := (isConfLoop_pattern (u := u) hm).pos x.2 (bundlePhase m x.1 θ)
  obtain ⟨h1, h2⟩ := abs_le.1 (pattern_bounds (m := m) (u := u) x.2 (bundlePhase m x.1 θ)).2.2
  have h3 := one_lt_squash hp
  have h4 := squash_lt_two hp
  unfold bundleSigma
  constructor <;> nlinarith

/-- The two mixed equations of two points of a pattern force equal coordinates. -/
theorem eq_of_mix_eq {s L rx ry zx zy : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hL : 0 < L) (hx : 0 < rx)
    (hy : 0 < ry)
    (e : (1 - s) * ((Real.arctan zx - Real.arctan zy) * L) = s * (2 * Real.pi * (rx - ry)))
    (e' : (1 - s) * (squash rx - squash ry) + s * ((zx - zy) / 2) = 0) :
    rx = ry ∧ zx = zy := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases hs1.eq_or_lt with rfl | hs1'
  · simp only [sub_self, zero_mul, one_mul, zero_add] at e e'
    refine ⟨?_, by linarith⟩
    nlinarith [Real.pi_pos]
  have hs2 : 0 < 1 - s := by linarith
  have key : ∀ {a b c d : ℝ}, 0 < a → a < b →
      (1 - s) * ((Real.arctan c - Real.arctan d) * L) = s * (2 * Real.pi * (a - b)) →
      (1 - s) * (squash a - squash b) + s * ((c - d) / 2) = 0 → False := by
    intro a b c d ha hab h h'
    have g1 : (1 - s) * (squash a - squash b) < 0 :=
      mul_neg_of_pos_of_neg hs2 (sub_neg.2 (squash_lt_squash ha hab))
    have g2 : s * (2 * Real.pi * (a - b)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have g3 : c ≤ d := Real.arctan_strictMono.le_iff_le.1 <| by
      by_contra g4
      have : 0 < (1 - s) * ((Real.arctan c - Real.arctan d) * L) :=
        mul_pos hs2 (mul_pos (sub_pos.2 (not_le.1 g4)) hL)
      linarith
    have g5 : s * ((c - d) / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    linarith
  rcases lt_trichotomy rx ry with hr | hr | hr
  · exact (key hx hr e e').elim
  · refine ⟨hr, Real.arctan_injective (sub_eq_zero.1 ?_)⟩
    rw [hr, sub_self, mul_zero, mul_zero] at e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hs2.ne')).resolve_right hL.ne'
  · exact (key hy hr (c := zy) (d := zx) (by linear_combination -e)
      (by linear_combination -e')).elim

/-- The difference of two angles on the ring determines the bundle. -/
theorem place_eq_of_angle_eq {m : ℕ} {n : ℤ} (hmn : IsCoprime (m : ℤ) n) {i j : Fin m}
    {s L T A B C D : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hL : 0 < L)
    (hA : |A - B| < 2 * Real.pi) (hC : |C - D| < L) {k : ℤ}
    (h : n * (T + 2 * Real.pi * (i : ℕ)) / m + (1 - s) * (A / m) +
          s * ((Real.pi + 2 * Real.pi * C) / (m * L)) -
        (n * (T + 2 * Real.pi * (j : ℕ)) / m + (1 - s) * (B / m) +
          s * ((Real.pi + 2 * Real.pi * D) / (m * L))) = k * (2 * Real.pi)) :
    i = j ∧ (1 - s) * ((A - B) * L) = -(s * (2 * Real.pi * (C - D))) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 i.pos
  set E : ℤ := n * ((i : ℕ) - (j : ℕ) : ℤ) - k * m with hE
  have hfrac : (E : ℝ) * (2 * Real.pi * L) =
      -((1 - s) * ((A - B) * L) + s * (2 * Real.pi * (C - D))) := by
    rw [hE]
    field_simp at h
    push_cast
    linear_combination h
  have hE1 : |(E : ℝ)| < 1 := by
    have h2 : |(E : ℝ) * (2 * Real.pi * L)| < 2 * Real.pi * L := by
      obtain ⟨a1, a2⟩ := abs_lt.1 hA
      obtain ⟨c1, c2⟩ := abs_lt.1 hC
      have b1 := mul_lt_mul_of_pos_right a2 hL
      have b2 := mul_lt_mul_of_pos_right a1 hL
      have b3 := mul_lt_mul_of_pos_left c2 Real.two_pi_pos
      have b4 := mul_lt_mul_of_pos_left c1 Real.two_pi_pos
      rw [hfrac, abs_neg, abs_lt]
      rcases hs0.eq_or_lt with rfl | hs0'
      · simp only [sub_zero, one_mul, zero_mul, add_zero]
        constructor <;> linarith
      · have d1 := mul_lt_mul_of_pos_left b3 hs0'
        have d2 := mul_lt_mul_of_pos_left b4 hs0'
        have d3 := mul_le_mul_of_nonneg_left b1.le (sub_nonneg.2 hs1)
        have d4 := mul_le_mul_of_nonneg_left b2.le (sub_nonneg.2 hs1)
        constructor <;> linarith
    rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi * L by positivity)] at h2
    exact lt_of_mul_lt_mul_right (by linarith) (show 0 ≤ 2 * Real.pi * L by positivity)
  have hE0 : E = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hE1)
  have hdvd : (m : ℤ) ∣ ((i : ℕ) - (j : ℕ) : ℤ) :=
    hmn.dvd_of_dvd_mul_left ⟨k, by linarith⟩
  have h3 := Int.eq_zero_of_abs_lt_dvd hdvd (by
    have := i.isLt
    have := j.isLt
    rw [abs_lt]
    constructor <;> omega)
  refine ⟨Fin.ext (by omega), ?_⟩
  rw [hE0, Int.cast_zero, zero_mul] at hfrac
  linarith

/-- **The distance and the angle determine the strand.** -/
theorem eq_of_bundle_eq (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {Φ : ℝ → ℝ} {x y : Fin m × Fin l} {θ : ℝ}
    (hσ : bundleSigma m u s x θ = bundleSigma m u s y θ) {k : ℤ}
    (hψ : bundleAngle m n u s Φ x θ - bundleAngle m n u s Φ y θ = k * (2 * Real.pi)) :
    x = y := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.2 x.2.pos
  obtain ⟨hx1, hx2, -⟩ := pattern_bounds (m := m) (u := u) x.2 (bundlePhase m x.1 θ)
  obtain ⟨hy1, hy2, -⟩ := pattern_bounds (m := m) (u := u) y.2 (bundlePhase m y.1 θ)
  have hc := isConfLoop_pattern (u := u) hm
  have hpx := hc.pos x.2 (bundlePhase m x.1 θ)
  have hpy := hc.pos y.2 (bundlePhase m y.1 θ)
  simp only [bundleAngle, Nat.cast_mul] at hψ
  have hat : ∀ v w : ℝ, |Real.arctan v - Real.arctan w| < 2 * Real.pi := fun v w => by
    rw [abs_lt]
    constructor <;> linarith [Real.arctan_lt_pi_div_two v, Real.arctan_lt_pi_div_two w,
      Real.neg_pi_div_two_lt_arctan v, Real.neg_pi_div_two_lt_arctan w, Real.pi_pos]
  obtain ⟨hj, e⟩ := place_eq_of_angle_eq hmn hs hl' (hat _ _) (abs_lt.2 ⟨by linarith, by linarith⟩)
    hψ
  obtain ⟨hr, hz⟩ := eq_of_mix_eq hs hl' hpx hpy
    (zx := patternZ m u x.2 (bundlePhase m x.1 θ)) (zy := patternZ m u y.2 (bundlePhase m y.1 θ))
    (by linear_combination e) (by unfold bundleSigma at hσ; linear_combination -8 * hσ)
  rw [← hj] at hr hz
  exact Prod.ext hj (hc.inj _ _ _ hr hz)

/-- The distance depends smoothly on the parameter and the angle. -/
theorem contDiff_bundleSigma (hm : 0 < m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s θ : E → ℝ} (hs : ContDiff ℝ ∞ s) (hθ : ContDiff ℝ ∞ θ) (x : Fin m × Fin l) :
    ContDiff ℝ ∞ fun p => bundleSigma m u (s p) x (θ p) := by
  have hc := isConfLoop_pattern (u := u) hm
  have hph : ContDiff ℝ ∞ fun p => bundlePhase m x.1 (θ p) :=
    (hθ.add contDiff_const).div_const _
  exact ((contDiff_const.add (((contDiff_const.sub hs).mul (contDiff_const.sub
    (contDiff_squash ((hc.contDiff_r _).comp hph) fun p => hc.pos _ _))).sub
      ((hs.mul ((hc.contDiff_z _).comp hph)).div_const _))).div_const _)

/-- The angle depends smoothly on the parameter and the angle around the axis. -/
theorem contDiff_bundleAngle (hm : 0 < m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s θ : E → ℝ} (hs : ContDiff ℝ ∞ s) (hθ : ContDiff ℝ ∞ θ) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (x : Fin m × Fin l) :
    ContDiff ℝ ∞ fun p => bundleAngle m n u (s p) Φ x (θ p) := by
  have hc := isConfLoop_pattern (u := u) hm
  have hph : ContDiff ℝ ∞ fun p => bundlePhase m x.1 (θ p) :=
    (hθ.add contDiff_const).div_const _
  exact (((contDiff_const.mul ((((contDiff_const.sub hs).mul hθ).add
      (hs.mul (hΦ.comp hθ))).add contDiff_const)).div_const _).add
    ((contDiff_const.sub hs).mul
      ((Real.contDiff_arctan.comp ((hc.contDiff_z _).comp hph)).div_const _))).add
    (hs.mul ((contDiff_const.add (contDiff_const.mul
      (contDiff_const.sub ((hc.contDiff_r _).comp hph)))).div_const _))

/-- The data under which the bundles form a loop of configurations. -/
structure IsBundleParam (m : ℕ) (n : ℤ) (u : List (Fin (l - 1) × Bool)) (a t s : ℝ)
    (Φ : ℝ → ℝ) : Prop where
  /-- The Möbius parameter is admissible. -/
  a_mem : a ∈ Ico (0 : ℝ) 1
  /-- The parameter of the chart is admissible. -/
  t_mem : t ∈ Icc (0 : ℝ) 1
  /-- The parameter of the position in the bundle is admissible. -/
  s_mem : s ∈ Icc (0 : ℝ) 1
  /-- Where the height coordinate vanishes the distance is `1/4` unless `t = 0`. -/
  rest : ∀ θ ∈ Ico 0 (2 * Real.pi), ∀ x : Fin m × Fin l,
    t = 0 ∨ bundleSigma m u s x θ = 1 / 4 ∨ trackV a (bundleAngle m n u s Φ x θ) ≠ 0

/-- **The bundles form a loop of configurations.** -/
theorem isConfLoop_bundle (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) {a t s : ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦs : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi)
    (h : IsBundleParam m n u a t s Φ) :
    IsConfLoop (bundleSucc m (strandPerm u)) (bundleR m n u a t s Φ) (bundleZ m n u a s Φ) := by
  have hσ := bundleSigma_mem (u := u) hm h.s_mem
  have hshift : ∀ x θ,
      bundleR m n u a t s Φ x (θ + 2 * Real.pi) =
          bundleR m n u a t s Φ (bundleSucc m (strandPerm u) x) θ ∧
        bundleZ m n u a s Φ x (θ + 2 * Real.pi) =
          bundleZ m n u a s Φ (bundleSucc m (strandPerm u) x) θ := fun x θ => by
    rw [bundleR, bundleZ, bundleSigma_succ hm, bundleAngle_succ hm s hΦs]
    exact ring_add_int_mul_two_pi _ _ _ _ _
  refine ⟨fun x => ?_, fun x => ?_, fun x θ => ?_, fun θ x y hr hz => ?_, fun x θ =>
    (hshift x θ).1, fun x θ => (hshift x θ).2⟩
  · exact contDiff_ringR contDiff_const contDiff_const
      (contDiff_bundleSigma hm contDiff_const contDiff_id x)
      (contDiff_bundleAngle hm contDiff_const contDiff_id hΦ x) (fun _ => h.a_mem.1)
      (fun _ => h.a_mem.2) (fun _ => h.t_mem) (hσ x)
  · exact contDiff_ringZ contDiff_const (contDiff_bundleSigma hm contDiff_const contDiff_id x)
      (contDiff_bundleAngle hm contDiff_const contDiff_id hΦ x) (fun _ => h.a_mem.1)
      (fun _ => h.a_mem.2)
  · exact ringR_pos h.a_mem.1 h.a_mem.2 h.t_mem (hσ x θ) _
  · by_contra hxy
    refine (Braid.forall_of_forall_Ico (π := bundleSucc m (strandPerm u))
      (P := fun x y θ => ¬(bundleR m n u a t s Φ x θ = bundleR m n u a t s Φ y θ ∧
        bundleZ m n u a s Φ x θ = bundleZ m n u a s Φ y θ))
      (fun x y θ => by simp only [hshift]) (fun θ hθ x y hxy he => hxy ?_) θ x y hxy) ⟨hr, hz⟩
    obtain ⟨e1, k, e2⟩ := eq_of_ring_eq h.a_mem.1 h.a_mem.2 h.t_mem (hσ x θ) (hσ y θ)
      (fun v1 v2 => by
        rcases h.rest θ hθ x with h1 | h1 | h1
        · exact Or.inl h1
        · rcases h.rest θ hθ y with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (h1.trans h2.symm)
          · exact absurd v2 h2
        · exact absurd v1 h1) he.1 he.2
    exact eq_of_bundle_eq hm hmn h.s_mem e1 e2

/-- A smooth change of the three parameters gives homotopic bundles. -/
theorem confHomotopic_bundle (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) {a t s : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (ht : ContDiff ℝ ∞ t) (hs : ContDiff ℝ ∞ s) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦs : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi)
    (h : ∀ v, IsBundleParam m n u (a v) (t v) (s v) Φ) :
    ConfHomotopic (bundleSucc m (strandPerm u))
      (bundleR m n u (a 0) (t 0) (s 0) Φ) (bundleZ m n u (a 0) (s 0) Φ)
      (bundleR m n u (a 1) (t 1) (s 1) Φ) (bundleZ m n u (a 1) (s 1) Φ) := by
  refine ⟨fun v => bundleR m n u (a v) (t v) (s v) Φ, fun v => bundleZ m n u (a v) (s v) Φ,
    fun x => ?_, fun x => ?_, fun v _ => isConfLoop_bundle hm hmn hΦ hΦs (h v),
    rfl, rfl, rfl, rfl⟩
  · exact contDiff_ringR (ha.comp contDiff_fst) (ht.comp contDiff_fst)
      (contDiff_bundleSigma hm (hs.comp contDiff_fst) contDiff_snd x)
      (contDiff_bundleAngle hm (hs.comp contDiff_fst) contDiff_snd hΦ x)
      (fun p => (h p.1).a_mem.1) (fun p => (h p.1).a_mem.2) (fun p => (h p.1).t_mem)
      (fun p => bundleSigma_mem hm (h p.1).s_mem x p.2)
  · exact contDiff_ringZ (ha.comp contDiff_fst)
      (contDiff_bundleSigma hm (hs.comp contDiff_fst) contDiff_snd x)
      (contDiff_bundleAngle hm (hs.comp contDiff_fst) contDiff_snd hΦ x)
      (fun p => (h p.1).a_mem.1) (fun p => (h p.1).a_mem.2)

/-! ### The places while the bundles rest -/

/-- The bundle `j` has the place `n j` modulo `m`. -/
theorem exists_bundlePlace (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) :
    ∃ T : Equiv.Perm (Fin m), (∀ j : Fin m, ∃ q : ℤ, n * (j : ℕ) = ((T j : ℕ) : ℤ) + m * q) ∧
      ∀ j : Fin m, (T j : ℕ) = 0 ↔ (j : ℕ) = 0 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  let f : Fin m → Fin m := fun j => ⟨((n * (j : ℕ)) % m).toNat, by
    have := Int.emod_lt_of_pos (n * (j : ℕ)) hm'
    omega⟩
  have hf : ∀ j : Fin m, ∃ q : ℤ, n * (j : ℕ) = ((f j : ℕ) : ℤ) + m * q :=
    fun j => ⟨n * (j : ℕ) / m, by
    have h0 := Int.emod_nonneg (n * (j : ℕ)) hm'.ne'
    simp only [f, Int.toNat_of_nonneg h0]
    exact (Int.emod_add_mul_ediv _ _).symm⟩
  have hinj : Function.Injective f := fun i j h => by
    obtain ⟨q, hq⟩ := hf i
    obtain ⟨q', hq'⟩ := hf j
    rw [h] at hq
    have hdvd : (m : ℤ) ∣ ((i : ℕ) - (j : ℕ) : ℤ) :=
      hmn.dvd_of_dvd_mul_left ⟨q - q', by linear_combination hq - hq'⟩
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by
      have := i.isLt
      have := j.isLt
      rw [abs_lt]
      constructor <;> omega)
    exact Fin.ext (by omega)
  have h0 : f ⟨0, hm⟩ = ⟨0, hm⟩ := Fin.ext (by simp [f])
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf, fun j => ?_⟩
  constructor
  · intro hj
    exact congrArg Fin.val (hinj ((Fin.ext hj : f j = ⟨0, hm⟩).trans h0.symm))
  · intro hj
    obtain rfl : j = ⟨0, hm⟩ := Fin.ext hj
    exact congrArg Fin.val h0

/-- Outside the first bundle, and there after the angle `π`, the pattern rests. -/
theorem pattern_phase_rest (hm : 0 < m) (x : Fin m × Fin l) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) (h : (x.1 : ℕ) ≠ 0 ∨ Real.pi ≤ θ) :
    patternR m u x.2 (bundlePhase m x.1 θ) = (l : ℝ) - (strandPerm u x.2 : ℕ) ∧
      patternZ m u x.2 (bundlePhase m x.1 θ) = 0 := by
  have hπ := Real.pi_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hj : ((x.1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast x.1.isLt
  refine pattern_rest hm x.2 ⟨?_, ?_⟩
  · rw [bundlePhase, div_le_div_iff_of_pos_right hm']
    rcases h with h | h
    · have : (1 : ℝ) ≤ (x.1 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      nlinarith [hθ.1]
    · nlinarith [Nat.cast_nonneg (α := ℝ) (x.1 : ℕ)]
  · rw [bundlePhase, div_le_iff₀ hm']
    nlinarith [hθ.2]

/-- **The angles while the bundles rest.** -/
theorem bundleAngle_window (hm : 0 < m) {Φ : ℝ → ℝ} {θ : ℝ} (x : Fin m × Fin l)
    {i q : ℤ} (hi : n * (x.1 : ℕ) = i + m * q) :
    bundleAngle m n u 1 Φ x θ = ((n * l : ℤ) * Φ θ + Real.pi + 2 * Real.pi *
        (i * l + ((l : ℝ) - patternR m u x.2 (bundlePhase m x.1 θ)))) / (m * l : ℕ) +
      q * (2 * Real.pi) := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hl' : (l : ℝ) ≠ 0 := (Nat.cast_pos.2 x.2.pos).ne'
  have hi' : (n : ℝ) * (x.1 : ℕ) = i + m * q := by exact_mod_cast hi
  unfold bundleAngle
  push_cast
  field_simp
  linear_combination 2 * Real.pi * (l : ℝ) * hi'

/-- The first bundle lies on the open lower arc during the window. -/
theorem trackV_bundleAngle_ne_zero (hm : 0 < m) {Φ : ℝ → ℝ} {θ : ℝ} (hΦ0 : Φ θ = 0)
    {x : Fin m × Fin l} (hx : (x.1 : ℕ) = 0) :
    trackV (trackParam (torusWidth (m * l))) (bundleAngle m n u 1 Φ x θ) ≠ 0 := by
  have hπ := Real.pi_pos
  have hp : 0 < m * l := Nat.mul_pos hm x.2.pos
  have hp' : (0 : ℝ) < (m * l : ℕ) := Nat.cast_pos.2 hp
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ := torusWidth_pos hp
  have h2δ := two_mul_torusWidth hp
  have hb := pattern_bounds (m := m) (u := u) x.2 (bundlePhase m x.1 θ)
  rw [bundleAngle_window hm x (i := 0) (q := 0) (by simp [hx]), hΦ0]
  simp only [Int.cast_zero, zero_mul, zero_add, mul_zero, add_zero]
  set K := (l : ℝ) - patternR m u x.2 (bundlePhase m x.1 θ)
  have hK0 : 0 ≤ K := by simp only [K]; linarith [hb.2.1]
  have hK1 : K + 1 ≤ (m * l : ℕ) := by
    simp only [K]; push_cast; nlinarith [hb.1, Nat.cast_nonneg (α := ℝ) l]
  refine (trackV_neg (trackParam_nonneg hδ.le (torusWidth_le hp))
    (trackParam_lt_one hδ (torusWidth_le hp)) hδ.le
    (two_mul_trackParam hδ.le (torusWidth_le hp)) ?_ ?_).ne
  · rw [lt_div_iff₀ hp']
    have : torusWidth (m * l) * (m * l : ℕ) = Real.pi / 2 := by
      unfold torusWidth; field_simp
    nlinarith
  · rw [div_lt_iff₀ hp']
    have : torusWidth (m * l) * (m * l : ℕ) = Real.pi / 2 := by
      unfold torusWidth; field_simp
    nlinarith

/-- The parameters of the deformation to the evenly spread bundles are admissible. -/
theorem isBundleParam_spread {a s : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (Φ : ℝ → ℝ) : IsBundleParam m n u a 0 s Φ :=
  ⟨ha, ⟨le_rfl, zero_le_one⟩, hs, fun _ _ _ => Or.inl rfl⟩

/-- The parameters of the change of chart are admissible when the bundles rest up to the
angle `π`. -/
theorem isBundleParam_chart (hm : 0 < m) (hl : 0 < l) {Φ : ℝ → ℝ}
    (hΦ0 : ∀ θ ∈ Icc 0 Real.pi, Φ θ = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsBundleParam m n u (trackParam (torusWidth (m * l))) t 1 Φ := by
  have hp : 0 < m * l := Nat.mul_pos hm hl
  refine ⟨⟨trackParam_nonneg (torusWidth_pos hp).le (torusWidth_le hp),
    trackParam_lt_one (torusWidth_pos hp) (torusWidth_le hp)⟩, ht, ⟨zero_le_one, le_rfl⟩,
    fun θ hθ x => Or.inr ?_⟩
  by_cases h : (x.1 : ℕ) ≠ 0 ∨ Real.pi ≤ θ
  · left
    have hz := (pattern_phase_rest (u := u) hm x ⟨hθ.1, hθ.2.le⟩ h).2
    rw [bundleSigma, hz]
    norm_num
  · right
    push Not at h
    exact trackV_bundleAngle_ne_zero hm (hΦ0 θ ⟨hθ.1, h.2.le⟩) h.1

end Homfly
