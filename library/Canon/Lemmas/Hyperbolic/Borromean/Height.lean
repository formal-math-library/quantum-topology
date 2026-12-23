/-
Congruence matrices that do not lower the height of a point of the chamber.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Group

/-!
# Which congruence matrices do not lower the height of a point of the chamber

Let `p = (z, t)` be a point of the chamber `Hyperbolic.Borromean.chamber` and let `(c, d)` be the
second row of a matrix of the Picard group that satisfies the congruence
`Hyperbolic.Borromean.Cong`.  The Möbius transformation of the matrix divides the height of `p`
by `|c z + d|² + |c|² t²`.  The theorem `Hyperbolic.Borromean.wall_of_rowForm_le_one` says when
this number is at most `1`: only if `c = 0`, or `d = 0` and `p` lies on the unit hemisphere
centred at `0`, or `d = -(1 + i) c` and `p` lies on the unit hemisphere centred at `1 + i`, or
`2 d = -(1 + i) c` and `p` lies on both hemispheres.

The proof goes by the norm `n = |c|²` of `c`.  With `ω = -d / c`, the number is
`n (|z - ω|² + t²)`.

* `n = 1`: `ω` is a Gaussian integer within distance `1` of a point of the unit square, so a
  corner of the square; the corners `1` and `i` are excluded by the congruence.
* `n = 2`: `2 ω` is a Gaussian integer with coordinates of the same parity, and
  `|z - ω|² + t² ≤ 1 / 2` leaves `ω = (1 + i) / 2` and, again, the two excluded corners.
* `n ≥ 4`: the height is at most `1 / 2`, so `p` is closer to one of the ideal vertices `1` and
  `i` than `t²`, while `|c v + d| ≥ 1` for these two vertices `v`; this is impossible.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-! ### Arithmetic -/

/-- The sum of the squares of two integers is `0`, and then both vanish, or `1`, or `2`, and then
both are odd, or at least `4`. -/
private theorem sq_add_sq_cases (c₁ c₂ : ℤ) :
    (c₁ = 0 ∧ c₂ = 0) ∨ c₁ ^ 2 + c₂ ^ 2 = 1 ∨ (c₁ ^ 2 + c₂ ^ 2 = 2 ∧ 2 ∣ c₁ - c₂) ∨
      4 ≤ c₁ ^ 2 + c₂ ^ 2 := by
  by_cases h : 4 ≤ c₁ ^ 2 + c₂ ^ 2
  · exact Or.inr (Or.inr (Or.inr h))
  · have h1 : -2 < c₁ := by nlinarith [sq_nonneg c₂]
    have h2 : c₁ < 2 := by nlinarith [sq_nonneg c₂]
    have h3 : -2 < c₂ := by nlinarith [sq_nonneg c₁]
    have h4 : c₂ < 2 := by nlinarith [sq_nonneg c₁]
    interval_cases c₁ <;> interval_cases c₂ <;> simp

/-- The second row `(c, d)` of a matrix of the Picard group that satisfies the congruence has
neither `d = -c` nor `d = -i c`: otherwise the determinant would be divisible by `2`. -/
private theorem ne_neg_of_cong {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) :
    M 1 1 ≠ -(M 1 0) ∧ M 1 1 ≠ -(⟨0, 1⟩ * M 1 0) := by
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hM
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := M.det_coe
    rwa [Matrix.det_fin_two] at this
  have hI : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by decide
  have h2 : ∀ w : GaussianInt, (1 : GaussianInt) ≠ 2 * w := by
    intro w hw
    have := congrArg Zsqrtd.re hw
    simp at this
    omega
  constructor
  · intro h
    apply h2 (α * M 1 1 - β * M 1 0)
    linear_combination -hdet + M 1 1 * hα - M 1 0 * hβ + (M 1 1 - M 1 0) * h
  · intro h
    apply h2 (α * M 1 1 - β * M 1 0 - M 1 0 ^ 2)
    linear_combination -hdet + M 1 1 * hα - M 1 0 * hβ + (M 1 1 - ⟨0, 1⟩ * M 1 0) * h
      + M 1 0 ^ 2 * hI

/-- A non-zero Gaussian integer has absolute value at least one. -/
private theorem one_le_norm_of_ne_zero {w : GaussianInt} (hw : w ≠ 0) : 1 ≤ ‖(w : ℂ)‖ := by
  have h1 : 0 < w.norm := GaussianInt.norm_pos.2 hw
  have h2 : (1 : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast h1
  rw [GaussianInt.intCast_real_norm, ← Complex.sq_norm] at h2
  nlinarith [norm_nonneg (w : ℂ)]

/-! ### Lattice points near a point of the chamber -/

/-- A point with integer coordinates whose distance from a point `(x, y)` of the unit square is
less than one is a corner of the square. -/
private theorem int_corner {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht : 0 < t) {P Q : ℤ} (h : (x - P) ^ 2 + (y - Q) ^ 2 + t ^ 2 ≤ 1) :
    (P = 0 ∨ P = 1) ∧ (Q = 0 ∨ Q = 1) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have key : ∀ {u : ℝ} {K : ℤ}, 0 ≤ u → u ≤ 1 → (u - K) ^ 2 < 1 → K = 0 ∨ K = 1 := by
    intro u K hu0 hu1 hK
    have h1 : (-1 : ℝ) < K := by nlinarith
    have h2 : (K : ℝ) < 2 := by nlinarith
    have h1' : -1 < K := by exact_mod_cast h1
    have h2' : K < 2 := by exact_mod_cast h2
    omega
  exact ⟨key hx0 hx1 (by nlinarith [sq_nonneg (y - Q)]),
    key hy0 hy1 (by nlinarith [sq_nonneg (x - P)])⟩

/-- A point `(x, y, t)` with `x ≥ 0`, `y ≤ 1` and `x + 1 ≤ y` lies over the corner `i` of the
unit square, strictly outside the unit ball centred at `0`. -/
private theorem one_lt_of_add_one_le {x y t : ℝ} (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (ht : 0 < t)
    (h : x + 1 ≤ y) : 1 < x ^ 2 + y ^ 2 + t ^ 2 := by
  have hx : x = 0 := by linarith
  have hy : y = 1 := by linarith
  subst hx hy
  have ht2 : 0 < t ^ 2 := by positivity
  linarith

/-- Let `(x, y, t)` be a point of the chamber and `P`, `Q` integers of the same parity such that
the point `(P / 2, Q / 2, 0)` has distance at most `1 / √2` from it.  Then either
`P = Q = 1` and the point lies on both unit spheres, centred at `(0, 0, 0)` and at `(1, 1, 0)`,
or `(P, Q)` is `(2, 0)` or `(0, 2)`. -/
private theorem half_corner {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht : 0 < t) (hd0 : 1 ≤ x ^ 2 + y ^ 2 + t ^ 2)
    (hd1 : 1 ≤ (x - 1) ^ 2 + (y - 1) ^ 2 + t ^ 2) {P Q : ℤ} (hpar : 2 ∣ P - Q)
    (h : (2 * x - P) ^ 2 + (2 * y - Q) ^ 2 + 4 * t ^ 2 ≤ 2) :
    (P = 1 ∧ Q = 1 ∧ x ^ 2 + y ^ 2 + t ^ 2 = 1 ∧ (x - 1) ^ 2 + (y - 1) ^ 2 + t ^ 2 = 1) ∨
      (P = 2 ∧ Q = 0) ∨ (P = 0 ∧ Q = 2) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have key : ∀ {u : ℝ} {K : ℤ}, 0 ≤ u → u ≤ 1 → (2 * u - K) ^ 2 < 2 → -2 < K ∧ K < 4 := by
    intro u K hu0 hu1 hK
    have h1 : (-2 : ℝ) < K := by nlinarith
    have h2 : (K : ℝ) < 4 := by nlinarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨hP1, hP2⟩ := key hx0 hx1 (by nlinarith [sq_nonneg (2 * y - Q)])
  obtain ⟨hQ1, hQ2⟩ := key hy0 hy1 (by nlinarith [sq_nonneg (2 * x - P)])
  have h' : 4 * (x ^ 2 + y ^ 2 + t ^ 2) ≤ 2 + 4 * P * x + 4 * Q * y - P ^ 2 - Q ^ 2 := by
    linarith
  have hd1' : 2 * x + 2 * y - 1 ≤ x ^ 2 + y ^ 2 + t ^ 2 := by linarith
  have ha := @one_lt_of_add_one_le x y t hx0 hy1 ht
  have hb : y + 1 ≤ x → 1 < x ^ 2 + y ^ 2 + t ^ 2 := fun hyx => by
    have := @one_lt_of_add_one_le y x t hy0 hx1 ht hyx
    linarith
  clear h hd1 key
  interval_cases P <;> interval_cases Q <;> first
    | omega
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | (push_cast at h'; exfalso; linarith)
    | (push_cast at h'; exact absurd (ha (by linarith)) (by linarith))
    | (push_cast at h'; exact absurd (hb (by linarith)) (by linarith))
    | (push_cast at h'; exact Or.inl ⟨rfl, rfl, by linarith, by linarith⟩)

/-! ### Points of small height -/

/-- Two numbers `u`, `v` in `[0, 1 / 2]` with `2 u ≤ A + u² + v²` and `2 v ≤ A + u² + v²`, where
`0 < A ≤ 1 / 4`, satisfy `u² + v² < A²`. -/
private theorem sq_add_sq_lt_of_le_half {u v A : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2) (hA0 : 0 < A) (hA : A ≤ 1 / 4) (h1 : 2 * u ≤ A + (u ^ 2 + v ^ 2))
    (h2 : 2 * v ≤ A + (u ^ 2 + v ^ 2)) : u ^ 2 + v ^ 2 < A ^ 2 := by
  set M : ℝ := u ^ 2 + v ^ 2 with hM
  have hM2 : M ≤ 1 / 2 := by nlinarith
  have hf : 2 * M ≤ (A + M) ^ 2 := by nlinarith [mul_nonneg hu0 hu0, mul_nonneg hv0 hv0]
  by_contra hcon
  rw [not_lt] at hcon
  have p1 : 0 ≤ (M - A ^ 2) * (1 / 2 - M) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (M - A ^ 2) * (3 / 2 - A ^ 2 - 2 * A) :=
    mul_nonneg (by linarith) (by nlinarith)
  have p3 : 0 < A ^ 2 * (1 - 2 * A - A ^ 2) := mul_pos (by positivity) (by nlinarith)
  nlinarith

/-- A point `(x, y, t)` of the chamber of height `t ≤ 1 / 2` is closer to one of the ideal
vertices `1` and `i` than the square of its height. -/
private theorem exists_corner_of_sq_le {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (ht : 0 < t) (hd0 : 1 ≤ x ^ 2 + y ^ 2 + t ^ 2)
    (hd1 : 1 ≤ (x - 1) ^ 2 + (y - 1) ^ 2 + t ^ 2) (ht4 : t ^ 2 ≤ 1 / 4) :
    (x - 1) ^ 2 + y ^ 2 < (t ^ 2) ^ 2 ∨ x ^ 2 + (y - 1) ^ 2 < (t ^ 2) ^ 2 := by
  have ht2 : 0 < t ^ 2 := by positivity
  rcases le_total x (1 / 2) with hx | hx <;> rcases le_total y (1 / 2) with hy | hy
  · exfalso
    nlinarith
  · right
    have := sq_add_sq_lt_of_le_half hx0 hx (sub_nonneg.2 hy1) (by linarith : 1 - y ≤ 1 / 2)
      ht2 ht4 (by nlinarith) (by nlinarith)
    nlinarith
  · left
    have := sq_add_sq_lt_of_le_half (sub_nonneg.2 hx1) (by linarith : 1 - x ≤ 1 / 2) hy0 hy
      ht2 ht4 (by nlinarith) (by nlinarith)
    nlinarith
  · exfalso
    nlinarith

/-- Let `c`, `d`, `v`, `z` be complex numbers with `|c| ≥ 2` and `|c v + d| ≥ 1`, and let
`A > |z - v|`.  Then `|c z + d|² + |c|² A > 1`. -/
private theorem false_of_norm_lt {z c d v : ℂ} {A : ℝ} (hc : 2 ≤ ‖c‖) (hv : 1 ≤ ‖d + c * v‖)
    (hm : ‖z - v‖ < A) (h : normSq (c * z + d) + normSq c * A ≤ 1) : False := by
  rw [← Complex.sq_norm, ← Complex.sq_norm] at h
  have hm0 : 0 ≤ ‖z - v‖ := norm_nonneg _
  have hg0 : 0 ≤ ‖c * z + d‖ := norm_nonneg _
  have htri : 1 ≤ ‖c * z + d‖ + ‖c‖ * ‖z - v‖ := by
    have h1 : d + c * v = (c * z + d) - c * (z - v) := by ring
    calc (1 : ℝ) ≤ ‖d + c * v‖ := hv
      _ = ‖(c * z + d) - c * (z - v)‖ := by rw [h1]
      _ ≤ ‖c * z + d‖ + ‖c * (z - v)‖ := norm_sub_le _ _
      _ = ‖c * z + d‖ + ‖c‖ * ‖z - v‖ := by rw [norm_mul]
  set C := ‖c‖
  set m := ‖z - v‖
  set g := ‖c * z + d‖
  have hCA : C ^ 2 * m < C ^ 2 * A := mul_lt_mul_of_pos_left hm (by positivity)
  rcases le_total (C * m) 1 with hle | hle
  · have h2 : (1 - C * m) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : 2 * (C * m) ≤ C ^ 2 * m := by nlinarith [mul_nonneg hm0 (by linarith : 0 ≤ C - 2)]
    nlinarith [sq_nonneg (C * m)]
  · have h3 : C ≤ C ^ 2 * m := by nlinarith
    nlinarith [sq_nonneg g]

/-! ### The theorem -/

/-- The statement of `wall_of_rowForm_le_one` for a pair `(c, d)` of Gaussian integers with
`d ≠ -c` and `d ≠ -i c` and a point `(z, t)` of the chamber, in coordinates. -/
private theorem wall_of_normSq_le_one {c d : GaussianInt} (hne1 : d ≠ -c) (hnei : d ≠ -(⟨0, 1⟩ * c))
    {z : ℂ} {t : ℝ} (hx0 : 0 ≤ z.re) (hx1 : z.re ≤ 1) (hy0 : 0 ≤ z.im) (hy1 : z.im ≤ 1)
    (ht : 0 < t) (hd0 : 1 ≤ normSq z + t ^ 2) (hd1 : 1 ≤ normSq (z - (1 + I)) + t ^ 2)
    (h : normSq ((c : ℂ) * z + d) + normSq (c : ℂ) * t ^ 2 ≤ 1) :
    c = 0 ∨ (d = 0 ∧ normSq z + t ^ 2 = 1) ∨
      (d = -(⟨1, 1⟩ * c) ∧ normSq (z - (1 + I)) + t ^ 2 = 1) ∨
      (2 * d = -(⟨1, 1⟩ * c) ∧ normSq z + t ^ 2 = 1 ∧ normSq (z - (1 + I)) + t ^ 2 = 1) := by
  have e0 : normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [normSq_apply]
    ring
  have e1 : normSq (z - (1 + I)) = (z.re - 1) ^ 2 + (z.im - 1) ^ 2 := by
    rw [normSq_apply]
    simp
    ring
  rw [e0] at hd0 ⊢
  rw [e1] at hd1 ⊢
  have eN : normSq ((c : ℂ) * z + d) =
      ((c.re : ℝ) * z.re - c.im * z.im + d.re) ^ 2 +
        ((c.re : ℝ) * z.im + c.im * z.re + d.im) ^ 2 := by
    rw [normSq_apply]
    simp
    ring
  have en : normSq (c : ℂ) = (c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2 := by
    rw [normSq_apply]
    simp
    ring
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = -(c.re * d.re + c.im * d.im) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = -(c.re * d.im - c.im * d.re) := ⟨_, rfl⟩
  rcases sq_add_sq_cases c.re c.im with ⟨h1, h2⟩ | hn | ⟨hn, hpar⟩ | hn
  · exact Or.inl (Zsqrtd.ext h1 h2)
  · -- `|c|² = 1`
    have hn' : (c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2 = 1 := by exact_mod_cast hn
    have hG : (z.re - P) ^ 2 + (z.im - Q) ^ 2 + t ^ 2 ≤ 1 := by
      rw [eN, en] at h
      rw [hP, hQ]
      push_cast
      linear_combination h +
        ((d.re : ℝ) ^ 2 + (d.im : ℝ) ^ 2 - (z.re ^ 2 + z.im ^ 2 + t ^ 2)) * hn'
    have hd₁ : d.re = -(P * c.re - Q * c.im) := by
      rw [hP, hQ]
      linear_combination (-d.re) * hn
    have hd₂ : d.im = -(P * c.im + Q * c.re) := by
      rw [hP, hQ]
      linear_combination (-d.im) * hn
    clear hP hQ
    obtain ⟨hP, hQ⟩ := int_corner hx0 hx1 hy0 hy1 ht hG
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
    · refine Or.inr (Or.inl ⟨Zsqrtd.ext (by simpa using hd₁) (by simpa using hd₂),
        le_antisymm ?_ hd0⟩)
      simpa using hG
    · exact absurd (Zsqrtd.ext (by simpa using hd₁) (by simpa using hd₂)) hnei
    · exact absurd (Zsqrtd.ext (by simpa using hd₁) (by simpa using hd₂)) hne1
    · refine Or.inr (Or.inr (Or.inl ⟨Zsqrtd.ext (by simp; omega) (by simp; omega),
        le_antisymm ?_ hd1⟩))
      simpa using hG
  · -- `|c|² = 2`
    have hn' : (c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2 = 2 := by exact_mod_cast hn
    have hG : (2 * z.re - P) ^ 2 + (2 * z.im - Q) ^ 2 + 4 * t ^ 2 ≤ 2 := by
      rw [eN, en] at h
      rw [hP, hQ]
      push_cast
      linear_combination 2 * h +
        ((d.re : ℝ) ^ 2 + (d.im : ℝ) ^ 2 - 2 * (z.re ^ 2 + z.im ^ 2 + t ^ 2)) * hn'
    have hd₁ : 2 * d.re = -(P * c.re - Q * c.im) := by
      rw [hP, hQ]
      linear_combination (-d.re) * hn
    have hd₂ : 2 * d.im = -(P * c.im + Q * c.re) := by
      rw [hP, hQ]
      linear_combination (-d.im) * hn
    have hpar' : 2 ∣ P - Q := by
      obtain ⟨k, hk⟩ := hpar
      exact ⟨(d.im - d.re) * k - d.re * c.im, by
        rw [hP, hQ]
        linear_combination (d.im - d.re) * hk⟩
    clear hP hQ
    rcases half_corner hx0 hx1 hy0 hy1 ht hd0 hd1 hpar' hG with
      ⟨rfl, rfl, e0', e1'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨Zsqrtd.ext (by simp; omega) (by simp; omega), e0', e1'⟩))
    · exact absurd (Zsqrtd.ext (by simp; omega) (by simp; omega)) hne1
    · exact absurd (Zsqrtd.ext (by simp; omega) (by simp; omega)) hnei
  · -- `|c|² ≥ 4`
    exfalso
    have hn' : (4 : ℝ) ≤ (c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2 := by exact_mod_cast hn
    have hC : 2 ≤ ‖(c : ℂ)‖ := by
      by_contra hlt
      rw [not_le] at hlt
      have h2 := Complex.sq_norm (c : ℂ)
      rw [en] at h2
      nlinarith [norm_nonneg (c : ℂ)]
    have ht4 : t ^ 2 ≤ 1 / 4 := by
      have h2 := normSq_nonneg ((c : ℂ) * z + d)
      rw [en] at h
      nlinarith [sq_nonneg t]
    have h1 : 1 ≤ ‖(d : ℂ) + (c : ℂ) * 1‖ := by
      have h2 := one_le_norm_of_ne_zero (w := d + c)
        fun h0 => hne1 (eq_neg_of_add_eq_zero_left h0)
      simpa using h2
    have hi : 1 ≤ ‖(d : ℂ) + (c : ℂ) * I‖ := by
      have h2 := one_le_norm_of_ne_zero (w := d + ⟨0, 1⟩ * c)
        fun h0 => hnei (eq_neg_of_add_eq_zero_left h0)
      have h3 : (((⟨0, 1⟩ : GaussianInt)) : ℂ) = I := by
        rw [GaussianInt.toComplex_def']
        simp
      rw [map_add, map_mul, h3, mul_comm I] at h2
      exact h2
    rcases exists_corner_of_sq_le hx0 hx1 hy0 hy1 ht hd0 hd1 ht4 with hcor | hcor
    · refine false_of_norm_lt hC h1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_) h
      rw [Complex.sq_norm, normSq_apply]
      simp
      nlinarith
    · refine false_of_norm_lt hC hi (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_) h
      rw [Complex.sq_norm, normSq_apply]
      simp
      nlinarith

/-- **Congruence matrices that do not lower the height.**  Let `p = (z, t)` be a point of the
chamber and `(c, d)` the second row of a matrix `M` of the Picard group with `a ≡ d` and
`b ≡ c` modulo `2`.  If `|c z + d|² + |c|² t² ≤ 1`, that is, if the Möbius transformation of `M`
does not lower the height of `p`, then `c = 0`, or `d = 0` and `p` lies on the unit hemisphere
centred at `0`, or `d = -(1 + i) c` and `p` lies on the unit hemisphere centred at `1 + i`, or
`2 d = -(1 + i) c` and `p` lies on both hemispheres. -/
theorem wall_of_rowForm_le_one {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M)
    {p : UpperHalfSpace} (hp : p ∈ chamber) (h : Picard.rowForm p (M 1 0, M 1 1) ≤ 1) :
    M 1 0 = 0 ∨ (M 1 1 = 0 ∧ p ∈ wallOf 4) ∨
      (M 1 1 = -(⟨1, 1⟩ * M 1 0) ∧ p ∈ wallOf 5) ∨
      (2 * M 1 1 = -(⟨1, 1⟩ * M 1 0) ∧ p ∈ wallOf 4 ∧ p ∈ wallOf 5) := by
  obtain ⟨hx0, hx1, hy0, hy1, hd0, hd1⟩ := hp
  obtain ⟨hne1, hnei⟩ := ne_neg_of_cong hM
  exact wall_of_normSq_le_one hne1 hnei hx0 hx1 hy0 hy1 p.t_pos hd0 hd1 h

end Borromean

end Hyperbolic
