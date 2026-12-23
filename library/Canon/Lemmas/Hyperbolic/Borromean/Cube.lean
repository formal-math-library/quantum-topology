/-
The chamber of the right-angled reflection group is a cube without three skew edges.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Group

/-!
# The chamber is a cube without three skew edges

The chamber `Hyperbolic.Borromean.chamber` has six faces and three ideal vertices.  This file
shows that it is homeomorphic to the unit cube without the three skew edges
`Hyperbolic.Borromean.skewEdges`, by a homeomorphism under which the two faces of the chamber
of colour `i` are the two faces `c (i + 2) = 0` and `c i = 1` of the cube
(`Hyperbolic.Borromean.exists_homeomorph_cube_chamber`); each ideal vertex is blown up to one of
the removed edges.

Write `(X, Y, Z)` for the coordinates of the cube and `(x + i y, t)` for a point of the chamber,
with the excesses `d₀ = x² + y² + t² - 1` and `d₁ = (x - 1)² + (y - 1)² + t² - 1` over the two
hemispheres.  The homeomorphism is given by

`y = X`, `x = Y (2 (1 - X) (1 - Z) + Z) / (1 + Y - Z)`,
`d₀ = Z (1 - Y + 2 X Y) / (1 + Y - Z)`,

and its inverse by `X = y`, `Y = x / (x + d₁)`, `Z = d₀ / (d₀ + 1 - x)`.
-/

open Complex

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-! ### The walls in coordinates -/

/-- The walls of colour `0` are the plane `Im z = 1` and the unit hemisphere centred at `0`. -/
theorem mem_wall_zero_iff {p : UpperHalfSpace} :
    p ∈ wall 0 ↔ p.z.im = 1 ∨ normSq p.z + p.t ^ 2 = 1 := by
  constructor
  · rintro ⟨f, hf, hp⟩
    fin_cases f <;> simp [colour] at hf
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨3, rfl, h⟩
    · exact ⟨4, rfl, h⟩

/-- The walls of colour `1` are the plane `Im z = 0` and the unit hemisphere centred at
`1 + i`. -/
theorem mem_wall_one_iff {p : UpperHalfSpace} :
    p ∈ wall 1 ↔ p.z.im = 0 ∨ normSq (p.z - (1 + I)) + p.t ^ 2 = 1 := by
  constructor
  · rintro ⟨f, hf, hp⟩
    fin_cases f <;> simp [colour] at hf
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨2, rfl, h⟩
    · exact ⟨5, rfl, h⟩

/-- The walls of colour `2` are the planes `Re z = 0` and `Re z = 1`. -/
theorem mem_wall_two_iff {p : UpperHalfSpace} : p ∈ wall 2 ↔ p.z.re = 0 ∨ p.z.re = 1 := by
  constructor
  · rintro ⟨f, hf, hp⟩
    fin_cases f <;> simp [colour] at hf
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨0, rfl, h⟩
    · exact ⟨1, rfl, h⟩

/-- The excess of a point over the unit hemisphere centred at `0`, in real coordinates. -/
theorem normSq_z_add_sq (p : UpperHalfSpace) :
    normSq p.z + p.t ^ 2 = p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 := by
  rw [normSq_apply]
  ring

/-- The excess of a point over the unit hemisphere centred at `1 + i`, in real coordinates. -/
theorem normSq_z_sub_add_sq (p : UpperHalfSpace) :
    normSq (p.z - (1 + I)) + p.t ^ 2 = (p.z.re - 1) ^ 2 + (p.z.im - 1) ^ 2 + p.t ^ 2 := by
  rw [normSq_apply]
  simp only [sub_re, add_re, one_re, I_re, add_zero, sub_im, add_im, one_im, I_im, zero_add]
  ring

/-! ### From the cube to the chamber -/

/-- Off the three skew edges, the three quantities `1 + Y - Z`, `1 - Y + 2 X Y` and
`2 (1 - X) (1 - Z) + Z` of a point `(X, Y, Z)` of the cube are positive: each vanishes on the
cube along one of the skew edges only. -/
theorem cube_denom_pos {c : Fin 3 → ℝ} (hc : c ∈ cube \ skewEdges) :
    0 < 1 + c 1 - c 2 ∧ 0 < 1 - c 1 + 2 * c 0 * c 1 ∧ 0 < 2 * (1 - c 0) * (1 - c 2) + c 2 := by
  obtain ⟨⟨h0, h1⟩, hs⟩ := hc
  have e0 : ¬(c 2 = 0 ∧ c 0 = 1) := fun h => hs ⟨0, h⟩
  have e1 : ¬(c 0 = 0 ∧ c 1 = 1) := fun h => hs ⟨1, h⟩
  have e2 : ¬(c 1 = 0 ∧ c 2 = 1) := fun h => hs ⟨2, h⟩
  have hX0 : 0 ≤ c 0 := h0 0
  have hX1 : c 0 ≤ 1 := h1 0
  have hY0 : 0 ≤ c 1 := h0 1
  have hY1 : c 1 ≤ 1 := h1 1
  have hZ0 : 0 ≤ c 2 := h0 2
  have hZ1 : c 2 ≤ 1 := h1 2
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact e2 ⟨by linarith, by linarith⟩
  · by_contra h
    have hxy : 0 ≤ c 0 * c 1 := mul_nonneg hX0 hY0
    have hY : c 1 = 1 := by linarith
    have hX : c 0 = 0 := by
      rw [hY] at h
      linarith
    exact e1 ⟨hX, hY⟩
  · by_contra h
    have hp : 0 ≤ (1 - c 0) * (1 - c 2) := mul_nonneg (by linarith) (by linarith)
    have hZ : c 2 = 0 := by linarith
    have hX : c 0 = 1 := by
      rw [hZ] at h
      linarith
    exact e0 ⟨hZ, hX⟩

/-- The real part `x = Y (2 (1 - X) (1 - Z) + Z) / (1 + Y - Z)` of the point of the chamber
with the cube coordinates `c = (X, Y, Z)`. -/
def cubeRe (c : Fin 3 → ℝ) : ℝ :=
  c 1 * (2 * (1 - c 0) * (1 - c 2) + c 2) / (1 + c 1 - c 2)

/-- The excess `d₀ = Z (1 - Y + 2 X Y) / (1 + Y - Z)` over the unit hemisphere centred at `0`
of the point of the chamber with the cube coordinates `c = (X, Y, Z)`. -/
def cubeGap (c : Fin 3 → ℝ) : ℝ :=
  c 2 * (1 - c 1 + 2 * c 0 * c 1) / (1 + c 1 - c 2)

/-- The distance of the real part to `1` in cube coordinates:
`1 - x = (1 - Z) (1 - Y + 2 X Y) / (1 + Y - Z)`. -/
theorem one_sub_cubeRe {c : Fin 3 → ℝ} (hD : 1 + c 1 - c 2 ≠ 0) :
    1 - cubeRe c = (1 - c 2) * (1 - c 1 + 2 * c 0 * c 1) / (1 + c 1 - c 2) := by
  unfold cubeRe
  field_simp
  ring

/-- The excess over the unit hemisphere centred at `1 + i` in cube coordinates:
`d₁ = d₀ + 2 - 2 x - 2 y = (1 - Y) (2 (1 - X) (1 - Z) + Z) / (1 + Y - Z)`. -/
theorem cubeGap_add_two_sub {c : Fin 3 → ℝ} (hD : 1 + c 1 - c 2 ≠ 0) :
    cubeGap c + 2 - 2 * cubeRe c - 2 * c 0 =
      (1 - c 1) * (2 * (1 - c 0) * (1 - c 2) + c 2) / (1 + c 1 - c 2) := by
  unfold cubeRe cubeGap
  field_simp
  ring

/-- The point with the cube coordinates `c` satisfies the inequalities of the chamber:
`0 ≤ x ≤ 1`, `d₀ ≥ 0`, `d₁ ≥ 0`, and the square `d₀ + 1 - x² - y²` of its height is positive. -/
theorem cube_forward_bounds {c : Fin 3 → ℝ} (hc : c ∈ cube \ skewEdges) :
    0 ≤ cubeRe c ∧ cubeRe c ≤ 1 ∧ 0 ≤ cubeGap c ∧ 0 ≤ cubeGap c + 2 - 2 * cubeRe c - 2 * c 0 ∧
      0 < cubeGap c + 1 - cubeRe c ^ 2 - c 0 ^ 2 := by
  obtain ⟨hD, hN0, hN1⟩ := cube_denom_pos hc
  have hX0 : 0 ≤ c 0 := hc.1.1 0
  have hX1 : c 0 ≤ 1 := hc.1.2 0
  have hY0 : 0 ≤ c 1 := hc.1.1 1
  have hY1 : c 1 ≤ 1 := hc.1.2 1
  have hZ0 : 0 ≤ c 2 := hc.1.1 2
  have hZ1 : c 2 ≤ 1 := hc.1.2 2
  have h1x := one_sub_cubeRe (c := c) hD.ne'
  have hd1 := cubeGap_add_two_sub (c := c) hD.ne'
  have hx0 : 0 ≤ cubeRe c := div_nonneg (mul_nonneg hY0 hN1.le) hD.le
  have hx1 : 0 ≤ 1 - cubeRe c := by
    rw [h1x]
    exact div_nonneg (mul_nonneg (by linarith) hN0.le) hD.le
  have hd0 : 0 ≤ cubeGap c := div_nonneg (mul_nonneg hZ0 hN0.le) hD.le
  have he0 : 0 ≤ cubeGap c + 2 - 2 * cubeRe c - 2 * c 0 := by
    rw [hd1]
    exact div_nonneg (mul_nonneg (by linarith) hN1.le) hD.le
  refine ⟨hx0, by linarith, hd0, he0, ?_⟩
  have hxx : 0 ≤ cubeRe c * (1 - cubeRe c) := mul_nonneg hx0 hx1
  have hXX : 0 ≤ c 0 * (1 - c 0) := mul_nonneg hX0 (by linarith)
  rcases hX0.eq_or_lt with hX | hX
  · have he : 0 < cubeGap c + 2 - 2 * cubeRe c - 2 * c 0 := by
      rw [hd1]
      refine div_pos (mul_pos ?_ hN1) hD
      rw [← hX] at hN0
      linarith
    nlinarith
  · rcases hX1.eq_or_lt with hX' | hX'
    · have hd : 0 < cubeGap c := by
        refine div_pos (mul_pos ?_ hN0) hD
        rw [hX'] at hN1
        linarith
      nlinarith
    · have : 0 < c 0 * (1 - c 0) := mul_pos hX (by linarith)
      nlinarith

/-- The faces of the chamber in cube coordinates: `x = 0` is `Y = 0`, `x = 1` is `Z = 1`,
`d₀ = 0` is `Z = 0` and `d₁ = 0` is `Y = 1`. -/
theorem cube_forward_faces {c : Fin 3 → ℝ} (hc : c ∈ cube \ skewEdges) :
    (cubeRe c = 0 ↔ c 1 = 0) ∧ (cubeRe c = 1 ↔ c 2 = 1) ∧ (cubeGap c = 0 ↔ c 2 = 0) ∧
      (cubeGap c + 2 - 2 * cubeRe c - 2 * c 0 = 0 ↔ c 1 = 1) := by
  obtain ⟨hD, hN0, hN1⟩ := cube_denom_pos hc
  have h1x := one_sub_cubeRe (c := c) hD.ne'
  have hd1 := cubeGap_add_two_sub (c := c) hD.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cubeRe
    rw [div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact h
      · exact absurd h hN1.ne'
      · exact absurd h hD.ne'
    · exact fun h => Or.inl (Or.inl h)
  · have : cubeRe c = 1 ↔ 1 - cubeRe c = 0 := ⟨fun h => by rw [h]; ring, fun h => by linarith⟩
    rw [this, h1x, div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · linarith
      · exact absurd h hN0.ne'
      · exact absurd h hD.ne'
    · exact fun h => Or.inl (Or.inl (by rw [h]; ring))
  · unfold cubeGap
    rw [div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact h
      · exact absurd h hN0.ne'
      · exact absurd h hD.ne'
    · exact fun h => Or.inl (Or.inl h)
  · rw [hd1, div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · linarith
      · exact absurd h hN1.ne'
      · exact absurd h hD.ne'
    · exact fun h => Or.inl (Or.inl (by rw [h]; ring))

/-- The cube coordinates are recovered from the point: `Y = x / (x + d₁)` and
`Z = d₀ / (d₀ + 1 - x)`. -/
theorem cube_forward_inverse {c : Fin 3 → ℝ} (hc : c ∈ cube \ skewEdges) :
    cubeRe c / (cubeRe c + (cubeGap c + 2 - 2 * cubeRe c - 2 * c 0)) = c 1 ∧
      cubeGap c / (cubeGap c + 1 - cubeRe c) = c 2 := by
  obtain ⟨hD, hN0, hN1⟩ := cube_denom_pos hc
  have h1x := one_sub_cubeRe (c := c) hD.ne'
  have hd1 := cubeGap_add_two_sub (c := c) hD.ne'
  have ha : cubeRe c + (cubeGap c + 2 - 2 * cubeRe c - 2 * c 0) =
      (2 * (1 - c 0) * (1 - c 2) + c 2) / (1 + c 1 - c 2) := by
    rw [hd1]
    unfold cubeRe
    field_simp
    ring
  have hb : cubeGap c + 1 - cubeRe c = (1 - c 1 + 2 * c 0 * c 1) / (1 + c 1 - c 2) := by
    have : cubeGap c + 1 - cubeRe c = cubeGap c + (1 - cubeRe c) := by ring
    rw [this, h1x]
    unfold cubeGap
    field_simp
    ring
  constructor
  · rw [ha]
    unfold cubeRe
    rw [div_div_div_cancel_right₀ hD.ne']
    exact mul_div_cancel_right₀ _ hN1.ne'
  · rw [hb]
    unfold cubeGap
    rw [div_div_div_cancel_right₀ hD.ne']
    exact mul_div_cancel_right₀ _ hN0.ne'

/-! ### From the chamber to the cube -/

/-- The cube coordinates `(y, x / (x + d₁), d₀ / (d₀ + 1 - x))` of a point `(x + i y, t)` of the
upper half-space, where `d₀ = |z|² + t² - 1` and `d₁ = |z - (1 + i)|² + t² - 1`. -/
def cubeCoord (p : UpperHalfSpace) : Fin 3 → ℝ :=
  ![p.z.im, p.z.re / (p.z.re + (normSq (p.z - (1 + I)) + p.t ^ 2 - 1)),
    (normSq p.z + p.t ^ 2 - 1) / (normSq p.z + p.t ^ 2 - p.z.re)]

/-- On the chamber the two denominators `x + d₁` and `d₀ + 1 - x` of the cube coordinates are
positive. -/
theorem chamber_denom_pos {p : UpperHalfSpace} (hp : p ∈ chamber) :
    0 < p.z.re + (normSq (p.z - (1 + I)) + p.t ^ 2 - 1) ∧
      0 < normSq p.z + p.t ^ 2 - p.z.re := by
  obtain ⟨hx0, hx1, hy0, hy1, hd, he⟩ := hp
  have ht := pow_pos p.t_pos 2
  rw [normSq_z_add_sq] at hd ⊢
  rw [normSq_z_sub_add_sq] at he ⊢
  constructor
  · rcases hx0.eq_or_lt with hx | hx
    · rw [← hx]
      nlinarith [sq_nonneg (p.z.im - 1)]
    · linarith
  · rcases hx1.eq_or_lt with hx | hx
    · rw [hx]
      nlinarith [sq_nonneg p.z.im]
    · linarith

/-- The cube coordinates of a point of the chamber lie in the cube, off the three skew edges. -/
theorem cubeCoord_mem {p : UpperHalfSpace} (hp : p ∈ chamber) :
    cubeCoord p ∈ cube \ skewEdges := by
  obtain ⟨ha, hb⟩ := chamber_denom_pos hp
  obtain ⟨hx0, hx1, hy0, hy1, hd, he⟩ := hp
  have ht := pow_pos p.t_pos 2
  have h0 : cubeCoord p 0 = p.z.im := rfl
  have h1 : cubeCoord p 1 =
      p.z.re / (p.z.re + (normSq (p.z - (1 + I)) + p.t ^ 2 - 1)) := rfl
  have h2 : cubeCoord p 2 = (normSq p.z + p.t ^ 2 - 1) / (normSq p.z + p.t ^ 2 - p.z.re) := rfl
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · fin_cases i
    · exact hy0
    · exact div_nonneg hx0 ha.le
    · exact div_nonneg (by linarith) hb.le
  · fin_cases i
    · exact hy1
    · exact (div_le_one ha).2 (by linarith)
    · exact (div_le_one hb).2 (by linarith)
  · rintro ⟨i, hi1, hi2⟩
    fin_cases i
    · have hi1' : cubeCoord p 2 = 0 := hi1
      have hi2' : cubeCoord p 0 = 1 := hi2
      rw [h2, div_eq_zero_iff] at hi1'
      rw [h0] at hi2'
      rcases hi1' with h | h
      · rw [normSq_z_add_sq, hi2'] at h
        nlinarith [sq_nonneg p.z.re]
      · exact hb.ne' h
    · have hi1' : cubeCoord p 0 = 0 := hi1
      have hi2' : cubeCoord p 1 = 1 := hi2
      rw [h1, div_eq_one_iff_eq ha.ne'] at hi2'
      rw [h0] at hi1'
      rw [normSq_z_sub_add_sq, hi1'] at hi2'
      nlinarith [sq_nonneg (p.z.re - 1)]
    · have hi1' : cubeCoord p 1 = 0 := hi1
      have hi2' : cubeCoord p 2 = 1 := hi2
      rw [h1, div_eq_zero_iff] at hi1'
      rw [h2, div_eq_one_iff_eq hb.ne'] at hi2'
      rcases hi1' with h | h
      · rw [h] at hi2'
        linarith
      · exact ha.ne' h

/-- The algebra behind the inverse law: with `d = x² + y² + t² - 1`, `a = d + 2 - x - 2 y` and
`b = d + 1 - x`, the formulas of the parametrisation at `(X, Y, Z) = (y, x / a, d / b)` give
back `x` and `d`. -/
theorem cube_param_of_chamber_aux {x y t a b d : ℝ} (hd : d = x ^ 2 + y ^ 2 + t ^ 2 - 1)
    (ha : a = d + 2 - x - 2 * y) (hb : b = d + 1 - x) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ht : 0 < t) :
    x / a * (2 * (1 - y) * (1 - d / b) + d / b) / (1 + x / a - d / b) = x ∧
      d / b * (1 - x / a + 2 * y * (x / a)) / (1 + x / a - d / b) = d := by
  have hE : t ^ 2 + (x + y - 1) ^ 2 ≠ 0 := by positivity
  have hD : 1 + x / a - d / b = (t ^ 2 + (x + y - 1) ^ 2) / (a * b) := by
    field_simp
    rw [ha, hb, hd]
    ring
  have h1 : 2 * (1 - y) * (1 - d / b) + d / b = (t ^ 2 + (x + y - 1) ^ 2) / b := by
    field_simp
    rw [hb, hd]
    ring
  have h0 : 1 - x / a + 2 * y * (x / a) = (t ^ 2 + (x + y - 1) ^ 2) / a := by
    field_simp
    rw [ha, hd]
    ring
  rw [hD, h1, h0]
  constructor
  · field_simp
  · field_simp

/-- The point with the cube coordinates of a point `p` of the chamber has the real part and the
excess `d₀` of `p`. -/
theorem cubeRe_cubeCoord {p : UpperHalfSpace} (hp : p ∈ chamber) :
    cubeRe (cubeCoord p) = p.z.re ∧ cubeGap (cubeCoord p) = normSq p.z + p.t ^ 2 - 1 := by
  obtain ⟨ha, hb⟩ := chamber_denom_pos hp
  have hd : normSq p.z + p.t ^ 2 - 1 = p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - 1 := by
    rw [normSq_z_add_sq]
  have ha' : p.z.re + (normSq (p.z - (1 + I)) + p.t ^ 2 - 1) =
      normSq p.z + p.t ^ 2 - 1 + 2 - p.z.re - 2 * p.z.im := by
    rw [normSq_z_sub_add_sq, normSq_z_add_sq]
    ring
  have hb' : normSq p.z + p.t ^ 2 - p.z.re = normSq p.z + p.t ^ 2 - 1 + 1 - p.z.re := by ring
  exact cube_param_of_chamber_aux hd ha' hb' ha.ne' hb.ne' p.t_pos

/-- The point of the upper half-space with given cube coordinates `c`, off the skew edges, lies
in the chamber; it is on a wall of colour `i` exactly when `c (i + 2) = 0` or `c i = 1`; and its
cube coordinates are `c`. -/
theorem mem_chamber_of_cube {c : Fin 3 → ℝ} (hc : c ∈ cube \ skewEdges) {p : UpperHalfSpace}
    (hre : p.z.re = cubeRe c) (him : p.z.im = c 0)
    (ht : p.t ^ 2 = cubeGap c + 1 - cubeRe c ^ 2 - c 0 ^ 2) :
    p ∈ chamber ∧ (∀ i : Fin 3, p ∈ wall i ↔ (c (i + 2) = 0 ∨ c i = 1)) ∧ cubeCoord p = c := by
  obtain ⟨hx0, hx1, hd0, he0, -⟩ := cube_forward_bounds hc
  obtain ⟨f1, f2, f3, f4⟩ := cube_forward_faces hc
  obtain ⟨i1, i2⟩ := cube_forward_inverse hc
  have hn0 : normSq p.z + p.t ^ 2 = cubeGap c + 1 := by
    rw [normSq_z_add_sq, hre, him, ht]
    ring
  have hn1 : normSq (p.z - (1 + I)) + p.t ^ 2 =
      cubeGap c + 2 - 2 * cubeRe c - 2 * c 0 + 1 := by
    rw [normSq_z_sub_add_sq, hre, him, ht]
    ring
  refine ⟨⟨by rw [hre]; exact hx0, by rw [hre]; exact hx1, by rw [him]; exact hc.1.1 0,
    by rw [him]; exact hc.1.2 0, by rw [hn0]; linarith, by rw [hn1]; linarith⟩, fun i => ?_, ?_⟩
  · fin_cases i
    · show p ∈ wall 0 ↔ c 2 = 0 ∨ c 0 = 1
      rw [mem_wall_zero_iff, him, hn0, ← f3]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by rw [h, zero_add])
        · exact Or.inl h
    · show p ∈ wall 1 ↔ c 0 = 0 ∨ c 1 = 1
      rw [mem_wall_one_iff, him, hn1, ← f4]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by rw [h, zero_add])
    · show p ∈ wall 2 ↔ c 1 = 0 ∨ c 2 = 1
      rw [mem_wall_two_iff, hre, f1, f2]
  · funext i
    fin_cases i
    · exact him
    · show p.z.re / (p.z.re + (normSq (p.z - (1 + I)) + p.t ^ 2 - 1)) = c 1
      rw [hn1, hre, add_sub_cancel_right]
      exact i1
    · show (normSq p.z + p.t ^ 2 - 1) / (normSq p.z + p.t ^ 2 - p.z.re) = c 2
      rw [hn0, hre, add_sub_cancel_right]
      exact i2

/-! ### The homeomorphism -/

/-- **The chamber is a cube without three skew edges.**  There is a homeomorphism from the unit
cube without the three skew edges onto the chamber under which a point lies on a wall of colour
`i` exactly when its cube coordinates satisfy `c (i + 2) = 0` or `c i = 1`. -/
theorem exists_homeomorph_cube_chamber :
    ∃ Ψ : ↥(cube \ skewEdges) ≃ₜ ↥chamber,
      ∀ (c : ↥(cube \ skewEdges)) (i : Fin 3),
        ((Ψ c : UpperHalfSpace) ∈ wall i ↔
          ((c : Fin 3 → ℝ) (i + 2) = 0 ∨ (c : Fin 3 → ℝ) i = 1)) := by
  have hpos : ∀ c : ↥(cube \ skewEdges),
      0 < cubeGap c.1 + 1 - cubeRe c.1 ^ 2 - c.1 0 ^ 2 := fun c =>
    (cube_forward_bounds c.2).2.2.2.2
  set P : ↥(cube \ skewEdges) → UpperHalfSpace := fun c =>
    UpperHalfSpace.mk ⟨cubeRe c.1, c.1 0⟩ (√(cubeGap c.1 + 1 - cubeRe c.1 ^ 2 - c.1 0 ^ 2))
      (Real.sqrt_pos.2 (hpos c))
  have hfacts : ∀ c : ↥(cube \ skewEdges), P c ∈ chamber ∧
      (∀ i : Fin 3, P c ∈ wall i ↔ (c.1 (i + 2) = 0 ∨ c.1 i = 1)) ∧ cubeCoord (P c) = c.1 :=
    fun c => mem_chamber_of_cube c.2 rfl rfl (Real.sq_sqrt (hpos c).le)
  refine ⟨{ toFun := fun c => ⟨P c, (hfacts c).1⟩
            invFun := fun p => ⟨cubeCoord p.1, cubeCoord_mem p.2⟩
            left_inv := fun c => Subtype.ext (hfacts c).2.2
            right_inv := fun p => Subtype.ext (UpperHalfSpace.ext (Complex.ext ?_ ?_) ?_)
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun c i => (hfacts c).2.1 i⟩
  · exact (cubeRe_cubeCoord p.2).1
  · rfl
  · show √(cubeGap (cubeCoord p.1) + 1 - cubeRe (cubeCoord p.1) ^ 2 - cubeCoord p.1 0 ^ 2) =
      p.1.t
    have h0 : cubeCoord p.1 0 = p.1.z.im := rfl
    rw [(cubeRe_cubeCoord p.2).1, (cubeRe_cubeCoord p.2).2, h0, normSq_z_add_sq]
    have : p.1.z.re ^ 2 + p.1.z.im ^ 2 + p.1.t ^ 2 - 1 + 1 - p.1.z.re ^ 2 - p.1.z.im ^ 2 =
        p.1.t ^ 2 := by ring
    rw [this]
    exact Real.sqrt_sq p.1.t_pos.le
  · have hc : ∀ i : Fin 3, Continuous fun c : ↥(cube \ skewEdges) => c.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have hden : Continuous fun c : ↥(cube \ skewEdges) => 1 + c.1 1 - c.1 2 :=
      (continuous_const.add (hc 1)).sub (hc 2)
    have hre : Continuous fun c : ↥(cube \ skewEdges) => cubeRe c.1 :=
      ((hc 1).mul (((continuous_const.mul (continuous_const.sub (hc 0))).mul
        (continuous_const.sub (hc 2))).add (hc 2))).div hden fun c => (cube_denom_pos c.2).1.ne'
    have hgap : Continuous fun c : ↥(cube \ skewEdges) => cubeGap c.1 :=
      ((hc 2).mul ((continuous_const.sub (hc 1)).add
        ((continuous_const.mul (hc 0)).mul (hc 1)))).div hden fun c => (cube_denom_pos c.2).1.ne'
    have him : Continuous fun c : ↥(cube \ skewEdges) => c.1 0 := hc 0
    have hz : Continuous fun c : ↥(cube \ skewEdges) => (⟨cubeRe c.1, c.1 0⟩ : ℂ) :=
      ((continuous_ofReal.comp hre).add ((continuous_ofReal.comp him).mul
        continuous_const)).congr fun c => (mk_eq_add_mul_I _ _).symm
    have ht : Continuous fun c : ↥(cube \ skewEdges) =>
        √(cubeGap c.1 + 1 - cubeRe c.1 ^ 2 - c.1 0 ^ 2) :=
      Real.continuous_sqrt.comp (((hgap.add continuous_const).sub (hre.pow 2)).sub (him.pow 2))
    exact (UpperHalfSpace.homeomorphSubtype.symm.continuous.comp
      ((hz.prodMk ht).subtype_mk fun c => Real.sqrt_pos.2 (hpos c))).subtype_mk _
  · have hz : Continuous fun p : ↥chamber => p.1.z :=
      (continuous_fst.comp continuous_coords).comp continuous_subtype_val
    have ht : Continuous fun p : ↥chamber => p.1.t :=
      (continuous_snd.comp continuous_coords).comp continuous_subtype_val
    have hre : Continuous fun p : ↥chamber => p.1.z.re := continuous_re.comp hz
    have hn0 : Continuous fun p : ↥chamber => normSq p.1.z + p.1.t ^ 2 :=
      (continuous_normSq.comp hz).add (ht.pow 2)
    have hn1 : Continuous fun p : ↥chamber => normSq (p.1.z - (1 + I)) + p.1.t ^ 2 :=
      (continuous_normSq.comp (hz.sub continuous_const)).add (ht.pow 2)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_im.comp hz
    · exact hre.div (hre.add (hn1.sub continuous_const)) fun p => (chamber_denom_pos p.2).1.ne'
    · exact (hn0.sub continuous_const).div (hn0.sub hre) fun p => (chamber_denom_pos p.2).2.ne'

end Borromean

end Hyperbolic
