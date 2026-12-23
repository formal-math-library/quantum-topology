/-
Directions between the strands of a thin knot in one step.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatWords

/-!
# Directions in one step

In one step of a thin knot along a braid word the strands rest one above the other, on an arc that
bends away from the axis, but for the two strands of a letter.  So few ways lead from strand to
strand in one direction, and they are those of the boundaries of discs between two slices.

## Main definitions

* `KnotContact.Thin.IsAlong τ φ v`: the vector `v` has the angle `φ`, up to about `τ`.
* `KnotContact.Thin.IsPlaced ℓ D g η P`: the places `P` of the strands in a step with the letter
  `ℓ`.
* `KnotContact.Thin.IsSmall n D g τ η`: how small `τ` and `η` have to be.

## Main results

* `KnotContact.Thin.IsPlaced.exists_letter`: level steps belong to the letter.
* `KnotContact.Thin.IsPlaced.step_lt`: ways in one direction.
* `KnotContact.Thin.exists_isSmall`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

/-- The vector `v` of the plane has the angle `φ`, up to about `τ`. -/
def IsAlong (τ φ : ℝ) (v : ℂ) : Prop :=
  (1 - τ ^ 2 / 2) * ‖v‖ ≤ v.re * Real.cos φ + v.im * Real.sin φ

namespace IsAlong

variable {τ φ : ℝ} {v w : ℂ}

theorem neg (h : IsAlong τ Real.pi v) : IsAlong τ 0 (-v) := by
  simpa [IsAlong] using h

private theorem sq_norm_eq (v : ℂ) (φ : ℝ) : ‖v‖ ^ 2 =
    (v.re * Real.cos φ + v.im * Real.sin φ) ^ 2 + (v.im * Real.cos φ - v.re * Real.sin φ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination -(v.re ^ 2 + v.im ^ 2) * Real.sin_sq_add_cos_sq φ

private theorem abs_re_le (v : ℂ) (φ : ℝ) : |v.re * Real.cos φ + v.im * Real.sin φ| ≤ ‖v‖ :=
  abs_le_of_sq_le_sq (by nlinarith [sq_norm_eq v φ]) (norm_nonneg v)

variable (hτ : τ ^ 2 < 2)
include hτ

private theorem add (hv : IsAlong τ φ v) (hw : IsAlong τ φ w) : IsAlong τ φ (v + w) := by
  have h1 := mul_le_mul_of_nonneg_left (norm_add_le v w) (show 0 ≤ 1 - τ ^ 2 / 2 by linarith)
  rw [IsAlong] at hv hw ⊢
  rw [Complex.add_re, Complex.add_im]
  linarith

private theorem nonneg (h : IsAlong τ φ v) : 0 ≤ v.re * Real.cos φ + v.im * Real.sin φ :=
  (mul_nonneg (by linarith) (norm_nonneg _)).trans h

private theorem abs_cross_le (h0 : 0 < τ) (h : IsAlong τ φ v) :
    |v.im * Real.cos φ - v.re * Real.sin φ| ≤ τ * ‖v‖ := by
  have h1 := sq_norm_eq v φ
  have h2 := norm_nonneg v
  have h3 := pow_le_pow_left₀ (mul_nonneg (by linarith) h2) h 2
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg h0.le h2)
  nlinarith [sq_nonneg (τ ^ 2 * ‖v‖)]

/-- The height of the vector is nearly a multiple of the sine of its angle. -/
private theorem abs_im_sub_le (h0 : 0 < τ) (h : IsAlong τ φ v) :
    |v.im - (v.re * Real.cos φ + v.im * Real.sin φ) * Real.sin φ| ≤ τ * ‖v‖ := by
  have h1 : v.im - (v.re * Real.cos φ + v.im * Real.sin φ) * Real.sin φ =
      (v.im * Real.cos φ - v.re * Real.sin φ) * Real.cos φ := by
    linear_combination -v.im * Real.sin_sq_add_cos_sq φ
  rw [h1, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans
    (h.abs_cross_le hτ h0)

end IsAlong

/-- The strand `i` is not one of the letter `ℓ`, if there is one. -/
def IsResting {n : ℕ} (ℓ : Option (Fin (n - 1) × Bool)) (i : Fin n) : Prop :=
  ∀ h, ℓ = some h → i ≠ outer h ∧ i ≠ inner h

/-- The places `P` of the strands in a step with the letter `ℓ`, up to `η`.  They have the size `D`
and the gaps `g`. -/
structure IsPlaced {n : ℕ} (ℓ : Option (Fin (n - 1) × Bool)) (D g η : ℝ) (P : Fin n → ℂ) :
    Prop where
  protected le : ∀ i, |(P i).re| ≤ D ∧ |(P i).im| ≤ D
  gap : ∀ i j, i ≠ j → g ≤ |(P i).re - (P j).re| + |(P i).im - (P j).im|
  rest : ∀ i, IsResting ℓ i → |(P i).re - (n ^ 2 - i ^ 2)| ≤ η ∧ |(P i).im + i| ≤ η
  im_mem : ∀ h, ℓ = some h → ∀ i, i = outer h ∨ i = inner h →
    (P i).im ∈ Icc (-(h.1 + 1 : ℝ) - η) (-(h.1 : ℝ) + η)
  re_le : ∀ h, ℓ = some h → |(P (outer h)).im - (P (inner h)).im| ≤ 1 / (8 * n) →
    1 / 2 ≤ (P (outer h)).re - (P (inner h)).re

/-- The bounds `τ` for directions and `η` for places are small enough for `n` strands of the size
`D` with the gaps `g`. -/
structure IsSmall (n : ℕ) (D g τ η : ℝ) : Prop where
  pos : 0 < τ
  gap_pos : 0 < g
  sq_lt : τ ^ 2 < 2
  place_le : 64 * η ≤ τ ^ 2 * g
  area_lt : 32 * τ * D ^ 2 + 16 * η * D + 8 * η ^ 2 < 1
  height_lt : 2 * η + 4 * D * τ < 1
  height_le : 4 * D * τ ≤ 1 / (8 * n)
  step_lt : 2 * D * τ ^ 2 < (1 - τ ^ 2 / 2) * (g / 2)

/-- First `τ` has to be small, and then `η`. -/
theorem exists_isSmall {n : ℕ} (hn : 0 < n) (D : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ τ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsSmall n D g τ η := by
  have hlt {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (h0 : f 0 < c) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), f a < c :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt_const h0)
  obtain ⟨τ, hτ : 0 < τ, h1, h2, h3, h4, h5⟩ := (eventually_mem_nhdsWithin.and
    ((hlt (f := fun τ => τ ^ 2) (c := 2) (by fun_prop) (by norm_num)).and
    ((hlt (f := fun τ => 2 * D * τ ^ 2 + τ ^ 2 / 2 * (g / 2)) (c := g / 2) (by fun_prop)
      (by simpa)).and
    ((hlt (f := fun τ => 4 * D * τ) (c := 1 / (8 * n)) (by fun_prop)
      (by simpa using hn)).and
    ((hlt (f := fun τ => 32 * τ * D ^ 2) (c := 1) (by fun_prop) (by simp)).and
    (hlt (f := fun τ => 4 * D * τ) (c := 1) (by fun_prop) (by simp))))))).exists
  have hτ' : 0 < τ ^ 2 * g := mul_pos (pow_pos hτ 2) hg
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hlt (f := fun η => 64 * η) (c := τ ^ 2 * g) (by fun_prop) (by simpa),
    hlt (f := fun η => 32 * τ * D ^ 2 + 16 * η * D + 8 * η ^ 2) (c := 1) (by fun_prop) (by simpa),
    hlt (f := fun η => 2 * η + 4 * D * τ) (c := 1) (by fun_prop) (by simpa)] with η h6 h7 h8
  exact ⟨hτ, hg, h1, h6.le, h7, h8, h3.le, by linarith⟩

namespace IsPlaced

variable {n : ℕ} {ℓ : Option (Fin (n - 1) × Bool)} {D g η τ φ : ℝ} {P : Fin n → ℂ}
  (h : IsPlaced ℓ D g η P) {a b d : Fin n}
include h

private theorem norm_sub_le (a b : Fin n) : ‖P a - P b‖ ≤ 4 * D := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith [abs_sub (P a).re (P b).re, abs_sub (P a).im (P b).im, (h.le a).1, (h.le a).2,
    (h.le b).1, (h.le b).2]

theorem le_norm_sub (hab : a ≠ b) : g / 2 ≤ ‖P a - P b‖ := by
  have h1 := h.gap a b hab
  rw [← Complex.sub_re, ← Complex.sub_im] at h1
  linarith [Complex.abs_re_le_norm (P a - P b), Complex.abs_im_le_norm (P a - P b)]

/-- A strand at rest is above or below any other one. -/
private theorem le_im_sub (ha : IsResting ℓ a) :
    (a < b → 1 - 2 * η ≤ (P a).im - (P b).im) ∧ (b < a → 1 - 2 * η ≤ (P b).im - (P a).im) := by
  have h1 := abs_le.1 (h.rest a ha).2
  by_cases hb : IsResting ℓ b
  · have h2 := abs_le.1 (h.rest b hb).2
    constructor <;> intro h3
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h3
      linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h3
      linarith
  · rw [IsResting] at hb
    push Not at hb
    obtain ⟨g, hg, hb⟩ := hb
    have hb' : b = outer g ∨ b = inner g := or_iff_not_imp_left.2 hb
    have h2 := h.im_mem g hg b hb'
    have h3 : (a : ℕ) ≠ g.1 ∧ (a : ℕ) ≠ g.1 + 1 ∧ ((b : ℕ) = g.1 ∨ (b : ℕ) = g.1 + 1) := by
      have h3 := ha g hg
      rcases g with ⟨k, _ | _⟩ <;>
        simp [outer, inner, NgDGA.lowStrand, NgDGA.highStrand, Fin.ext_iff] at h3 hb' ⊢ <;> tauto
    constructor <;> intro h4
    · have : (a : ℝ) + 1 ≤ (g.1 : ℕ) := by exact_mod_cast (by omega : (a : ℕ) + 1 ≤ g.1)
      linarith [h2.2]
    · have : ((g.1 : ℕ) : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : (g.1 : ℕ) + 2 ≤ a)
      linarith [h2.1]

variable (hs : IsSmall n D g τ η)
include hs

/-- Of three strands at rest no two steps have the same direction. -/
private theorem not_isAlong_of_rest (ha : IsResting ℓ a) (hb : IsResting ℓ b) (hd : IsResting ℓ d)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) (h1 : IsAlong τ φ (P a - P b))
    (h2 : IsAlong τ φ (P b - P d)) : False := by
  -- the area of the triangle is small
  have h3 : |(P a - P b).im * (P b - P d).re - (P a - P b).re * (P b - P d).im| ≤
      32 * τ * D ^ 2 := by
    set V := P a - P b
    set R := P b - P d
    have h4 : V.im * R.re - V.re * R.im =
        (V.im * Real.cos φ - V.re * Real.sin φ) * (R.re * Real.cos φ + R.im * Real.sin φ) -
        (V.re * Real.cos φ + V.im * Real.sin φ) * (R.im * Real.cos φ - R.re * Real.sin φ) := by
      linear_combination -(V.im * R.re - V.re * R.im) * Real.sin_sq_add_cos_sq φ
    rw [h4]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h5 := mul_le_mul (h1.abs_cross_le hs.sq_lt hs.pos) (IsAlong.abs_re_le R φ) (abs_nonneg _)
      (mul_nonneg hs.pos.le (norm_nonneg _))
    have h6 := mul_le_mul (IsAlong.abs_re_le V φ) (h2.abs_cross_le hs.sq_lt hs.pos) (abs_nonneg _)
      (norm_nonneg _)
    have h7 := mul_le_mul (h.norm_sub_le a b) (h.norm_sub_le b d) (norm_nonneg _)
      ((norm_nonneg _).trans (h.norm_sub_le a b))
    nlinarith [hs.pos]
  -- for the places at rest it is a whole number
  have h4 : (1 : ℝ) ≤ |((b : ℝ) - a) * (d ^ 2 - b ^ 2) - (b ^ 2 - a ^ 2) * (d - b)| := by
    have h5 : (1 : ℤ) ≤ |((b : ℤ) - a) * (d - b) * (d - a)| := by
      refine Int.one_le_abs (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) <;>
        simp only [ne_eq, sub_eq_zero, Nat.cast_inj, Fin.val_inj] <;> tauto
    have h6 : ((b : ℤ) - a) * (d - b) * (d - a) =
      ((b : ℤ) - a) * (d ^ 2 - b ^ 2) - (b ^ 2 - a ^ 2) * (d - b) := by ring
    rw [h6] at h5
    exact_mod_cast h5
  have key {x y x₀ y₀ : ℝ} (hx : |x| ≤ 2 * D) (hy : |y| ≤ 2 * D) (hx' : |x - x₀| ≤ 2 * η)
      (hy' : |y - y₀| ≤ 2 * η) : |x * y - x₀ * y₀| ≤ 8 * η * D + 4 * η ^ 2 := by
    have h5 : x * y - x₀ * y₀ = x * (y - y₀) + (x - x₀) * y - (x - x₀) * (y - y₀) := by ring
    rw [h5]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul]
    have h6 := mul_le_mul hx hy' (abs_nonneg _) ((abs_nonneg _).trans hx)
    have h7 := mul_le_mul hx' hy (abs_nonneg _) ((abs_nonneg _).trans hx')
    have h8 := mul_le_mul hx' hy' (abs_nonneg _) ((abs_nonneg _).trans hx')
    linarith
  have hle (i j : Fin n) : |(P i - P j).re| ≤ 2 * D ∧ |(P i - P j).im| ≤ 2 * D := by
    have h5 := h.le i
    have h6 := h.le j
    rw [Complex.sub_re, Complex.sub_im]
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  have hrest {i j : Fin n} (hi : IsResting ℓ i) (hj : IsResting ℓ j) :
      |(P i - P j).re - ((j : ℝ) ^ 2 - i ^ 2)| ≤ 2 * η ∧
        |(P i - P j).im - ((j : ℝ) - i)| ≤ 2 * η := by
    have h5 := h.rest i hi
    have h6 := h.rest j hj
    simp only [abs_le, Complex.sub_re, Complex.sub_im] at h5 h6 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h5 := abs_le.1 (key (hle a b).2 (hle b d).1 (hrest ha hb).2 (hrest hb hd).1)
  have h6 := abs_le.1 (key (hle a b).1 (hle b d).2 (hrest ha hb).1 (hrest hb hd).2)
  have h7 := hs.area_lt
  rw [abs_le] at h3
  rcases le_abs.1 h4 with h8 | h8 <;> linarith

/-- A strand at rest is not on the way from one strand of the letter to the other one. -/
private theorem not_isAlong_of_letter {f : Fin (n - 1) × Bool} (hb : IsResting ℓ b)
    (hf : ℓ = some f) (had : a = outer f ∧ d = inner f ∨ a = inner f ∧ d = outer f)
    (h1 : IsAlong τ φ (P a - P b)) (h2 : IsAlong τ φ (P b - P d)) : False := by
  have h3 := abs_le.1 (h1.abs_im_sub_le hs.sq_lt hs.pos)
  have h4 := abs_le.1 (h2.abs_im_sub_le hs.sq_lt hs.pos)
  have h5 := mul_le_mul_of_nonneg_left (h.norm_sub_le a b) hs.pos.le
  have h6 := mul_le_mul_of_nonneg_left (h.norm_sub_le b d) hs.pos.le
  have h7 := h1.nonneg hs.sq_lt
  have h8 := h2.nonneg hs.sq_lt
  have h9 := hs.height_lt
  have h10 : (b : ℕ) < a ∧ (b : ℕ) < d ∨ (a : ℕ) < b ∧ (d : ℕ) < b := by
    have h11 := hb f hf
    rcases f with ⟨k, _ | _⟩ <;>
      simp [outer, inner, NgDGA.lowStrand, NgDGA.highStrand, Fin.ext_iff] at had h11 <;> omega
  simp only [Complex.sub_im (P a), Complex.sub_im (P b)] at h3 h4 h7 h8
  rcases le_total 0 (Real.sin φ) with h11 | h11
  · have h12 := mul_nonneg h7 h11
    have h13 := mul_nonneg h8 h11
    obtain ⟨h14, -⟩ | ⟨-, h14⟩ := h10
    · linarith [(h.le_im_sub hb).1 h14]
    · linarith [(h.le_im_sub hb).2 h14]
  · have h12 := mul_nonpos_of_nonneg_of_nonpos h7 h11
    have h13 := mul_nonpos_of_nonneg_of_nonpos h8 h11
    obtain ⟨-, h14⟩ | ⟨h14, -⟩ := h10
    · linarith [(h.le_im_sub hb).1 h14]
    · linarith [(h.le_im_sub hb).2 h14]

/-- A level step goes from the outer strand of the letter to the inner one. -/
theorem exists_letter (hab : a ≠ b) (h1 : IsAlong τ 0 (P a - P b)) :
    ∃ f, ℓ = some f ∧ a = outer f ∧ b = inner f := by
  have h2 := h1.abs_im_sub_le hs.sq_lt hs.pos
  rw [Real.sin_zero, mul_zero, sub_zero, Complex.sub_im] at h2
  have h3 : |(P a).im - (P b).im| ≤ 4 * D * τ :=
    h2.trans ((mul_le_mul_of_nonneg_left (h.norm_sub_le a b) hs.pos.le).trans_eq (mul_comm _ _))
  have key {i j : Fin n} (hij : i ≠ j) (h4 : |(P i).im - (P j).im| ≤ 4 * D * τ) :
      ∃ f, ℓ = some f ∧ (i = outer f ∨ i = inner f) := by
    by_contra! h5
    have h6 := hs.height_lt
    rw [abs_le] at h4
    rcases hij.lt_or_gt with h7 | h7
    · linarith [(h.le_im_sub h5).1 h7]
    · linarith [(h.le_im_sub h5).2 h7]
  obtain ⟨f, hf, ha⟩ := key hab h3
  obtain ⟨f', hf', hb⟩ := key hab.symm (by rwa [abs_sub_comm])
  obtain rfl : f = f' := Option.some.inj (hf.symm.trans hf')
  refine ⟨f, hf, ?_⟩
  obtain rfl | rfl := ha <;> obtain rfl | rfl := hb
  · exact absurd rfl hab
  · exact ⟨rfl, rfl⟩
  · have h4 := h.re_le f hf (by rw [abs_sub_comm]; exact h3.trans hs.height_le)
    have h5 := h1.nonneg hs.sq_lt
    rw [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, Complex.sub_re] at h5
    linarith
  · exact absurd rfl hab

variable {k : ℕ} {c : Fin (k + 1) → Fin n}
  (hc : ∀ i : Fin k, c i.castSucc ≠ c i.succ ∧ IsAlong τ φ (P (c i.castSucc) - P (c i.succ)))
include hc

/-- A way in one direction does not come back. -/
private theorem way {i j : Fin (k + 1)} (hij : i < j) :
    c i ≠ c j ∧ IsAlong τ φ (P (c i) - P (c j)) := by
  induction j using Fin.induction with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j ih =>
    obtain rfl | hij := (Fin.le_castSucc_iff.2 hij).eq_or_lt
    · exact hc j
    obtain ⟨-, h1⟩ := ih hij
    obtain ⟨h2, h3⟩ := hc j
    have h4 := h1.add hs.sq_lt h3
    rw [sub_add_sub_cancel] at h4
    refine ⟨fun e => ?_, h4⟩
    have h5 := h1.nonneg hs.sq_lt
    have h6 := (mul_pos (by linarith [hs.sq_lt])
      ((half_pos hs.gap_pos).trans_le (h.le_norm_sub h2))).trans_le h3
    rw [e] at h5
    simp only [Complex.sub_re, Complex.sub_im] at h5 h6
    linarith

/-- **Ways in one direction.**  If a way from one strand to another one has more than one step,
there is a letter, the two strands are not those of the letter, and the steps are shorter than the
way. -/
theorem step_lt (hk : 2 ≤ k) : (∃ f, ℓ = some f ∧ (c 0, c (Fin.last k)) ≠ (outer f, inner f) ∧
      (c 0, c (Fin.last k)) ≠ (inner f, outer f)) ∧
    ∀ i : Fin k, ‖P (c i.castSucc) - P (c i.succ)‖ < ‖P (c 0) - P (c (Fin.last k))‖ := by
  have hway {i j : Fin (k + 1)} (hij : i < j) := h.way hs hc hij
  constructor
  · obtain ⟨l, h1, h2⟩ : ∃ l : Fin (k + 1), 0 < l ∧ l < Fin.last k :=
      ⟨⟨1, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def]; omega⟩
    obtain ⟨h3, h4⟩ := hway h1
    obtain ⟨h5, h6⟩ := hway h2
    obtain ⟨f, hf⟩ : ∃ f, ℓ = some f := by
      by_contra! h7
      have h8 (i : Fin n) : IsResting ℓ i := fun f hf => absurd hf (h7 f)
      exact h.not_isAlong_of_rest hs (h8 _) (h8 _) (h8 _) h3 h5 (hway (h1.trans h2)).1 h4 h6
    have h7 : ¬ (c 0 = outer f ∧ c (Fin.last k) = inner f ∨
        c 0 = inner f ∧ c (Fin.last k) = outer f) := fun h7 =>
      h.not_isAlong_of_letter hs (b := c l) (fun f' hf' => by
        obtain rfl := Option.some.inj (hf.symm.trans hf')
        obtain ⟨h8, h9⟩ | ⟨h8, h9⟩ := h7 <;> rw [← h8, ← h9]
        exacts [⟨h3.symm, h5⟩, ⟨h5, h3.symm⟩]) hf h7 h4 h6
    exact ⟨f, hf, fun e => h7 (.inl (Prod.ext_iff.1 e)), fun e => h7 (.inr (Prod.ext_iff.1 e))⟩
  · intro i
    have h0 := hs.sq_lt
    have hle {i j : Fin (k + 1)} (hij : i < j) : (1 - τ ^ 2 / 2) * (g / 2) ≤
        (P (c i) - P (c j)).re * Real.cos φ + (P (c i) - P (c j)).im * Real.sin φ := by
      obtain ⟨h1, h2⟩ := hway hij
      exact (mul_le_mul_of_nonneg_left (h.le_norm_sub h1) (by linarith)).trans h2
    have hle' {i j : Fin (k + 1)} (hij : i ≤ j) : 0 ≤
        (P (c i) - P (c j)).re * Real.cos φ + (P (c i) - P (c j)).im * Real.sin φ := by
      obtain rfl | hij := hij.eq_or_lt
      · simp
      · exact (hway hij).2.nonneg h0
    have h1 := (le_abs_self _).trans (IsAlong.abs_re_le (P (c 0) - P (c (Fin.last k))) φ)
    have h2 := (hc i).2
    have h3 := mul_le_mul_of_nonneg_left (h.norm_sub_le (c i.castSucc) (c i.succ)) (sq_nonneg τ)
    have h4 := hle' (Fin.zero_le i.castSucc)
    have h5 := hle' (Fin.le_last i.succ)
    have h6 := hs.step_lt
    simp only [Complex.sub_re, Complex.sub_im, IsAlong] at hle h1 h2 h4 h5
    obtain h7 | h7 : 0 < i.castSucc ∨ i.succ < Fin.last k := by
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      omega
    · linarith [hle h7]
    · linarith [hle h7]

end IsPlaced

end KnotContact.Thin

end
