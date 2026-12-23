/-
A truncated tetrahedron with small angles is a ball with six short radial ends.
-/
import Canon.Lemmas.Hyperbolic.Turnover.EndDistance
import Canon.Lemmas.Hyperbolic.Turnover.NormalPair
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.BlowUp

/-!
# The centre and the ends of a truncated tetrahedron

For a truncated tetrahedron near the regular ideal octahedron the point with four equal face
coordinates is moved little by the rotations about the six edges.  Any point of the tetrahedron is
at bounded distance from it, or lies near one edge, and then the radial segment from the edge, or
its horoball, through the point reaches displacement level `1/20` at bounded distance from the
centre.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_centre`.
* `UpperHalfSpace.TruncatedTetrahedron.cosh_dist_le_or_exists_pairLevel_lt`: the dichotomy.
* `UpperHalfSpace.TruncatedTetrahedron.exists_radial_of_mem_body`: the radial segments.
-/

open Matrix Real Metric Finset
open scoped MatrixGroups

noncomputable section

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

variable (T : TruncatedTetrahedron) (hV : IsNearRegular T.vertexGram)

/-- The unit normals have square minus one. -/
theorem minkowskiPairing_unitNormal_self (i : Fin 4) :
    minkowskiPairing (T.unitNormal i) (T.unitNormal i) = -1 := by
  rw [T.minkowskiPairing_unitNormal]
  simp [gramMatrix]

/-- The displacement of the rotation about an edge in face coordinates. -/
theorem sinh_half_dist_normalRotation (i j : Fin 4) (X : Hyperbolic.UpperHalfSpace) :
    sinh (dist X (normalRotation T.unitNormal T.minkowskiPairing_unitNormal_self i j • X) / 2) =
      √(pairLevel (T.unitNormal (faceThird i j)) (T.unitNormal (faceFourth i j))
        (sheetVector X)) := by
  rw [← sqrt_sq (sinh_nonneg_iff.2 (by positivity : 0 ≤ dist X
    (normalRotation T.unitNormal T.minkowskiPairing_unitNormal_self i j • X) / 2)),
    sinh_half_dist_normalRotation_sq, pairLevel, normalCos]
  ring_nf

/-- The pairing of a point with the centre. -/
theorem cosh_dist_eq_sum {o : Hyperbolic.UpperHalfSpace} {s : ℝ}
    (ho : ∀ i, T.faceCoord o i = s) (X : Hyperbolic.UpperHalfSpace) :
    cosh (dist o X) = ∑ i, T.faceCoord X i * (s * ∑ j, T.vertexGram i j) := by
  rw [dist_comm, cosh_dist_eq_pairing, T.minkowskiPairing_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [minkowskiPairing_comm (T.dualVertex i), ← T.vertexGram_mulVec_faceCoord, mul_sum, mulVec,
    dotProduct]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [ho, mul_comm])

/-- Two coordinates along an edge are bounded when the two others are small but not both zero. -/
theorem le_of_corner_forms {x y p r E F Q Va Vb H : ℝ} (hVa : Va ≤ -(24 / 100))
    (hVb : Vb ≤ -(24 / 100)) (hH : 0 ≤ H) (hp0 : 0 ≤ p) (hr0 : 0 ≤ r)
    (hlow : 12 / 1000 ≤ E ∧ 12 / 1000 ≤ F) (hup : E ≤ 3 / 100 ∧ F ≤ 3 / 100) (hQ : -1 ≤ Q)
    (hp : p = Va * x + H * y + E) (hr : r = H * x + Vb * y + F)
    (hbal : x * (p + E) + y * (r + F) + Q = 1) : x ≤ 200 ∧ y ≤ 200 := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · have := mul_nonneg hx hp0
    have := mul_nonneg hy hr0
    have := mul_le_mul_of_nonneg_left hlow.1 hx
    have := mul_le_mul_of_nonneg_left hlow.2 hy
    constructor <;> linarith
  · have := mul_nonpos_of_nonneg_of_nonpos hH hy.le
    have := mul_le_mul_of_nonneg_right hVa hx
    constructor <;> linarith
  · have := mul_nonpos_of_nonneg_of_nonpos hH hx.le
    have := mul_le_mul_of_nonneg_right hVb hy
    constructor <;> linarith
  · constructor <;> linarith

include hV

/-- The sums of the rows of the pairings of the dual vertices. -/
theorem row_sum_bounds (i : Fin 4) :
    46 / 100 ≤ ∑ j, T.vertexGram i j ∧ ∑ j, T.vertexGram i j ≤ 54 / 100 := by
  have hd := hV.diag i
  have h : ∀ j ∈ Finset.univ.erase i, 24 / 100 ≤ T.vertexGram i j ∧ T.vertexGram i j ≤ 26 / 100 :=
    fun j hj => hV.off (ne_of_mem_erase hj).symm
  rw [← add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 := card_nsmul_le_sum _ _ _ fun j hj => (h j hj).1
  have h2 := sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2
  rw [card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

/-- **The centre**: a point of the tetrahedron that all six rotations move boundedly. -/
theorem exists_centre :
    ∃ (o : Hyperbolic.UpperHalfSpace) (s : ℝ), 0 < s ∧ s ≤ 3 / 4 ∧ o ∈ T.body ∧
      (∀ i, T.faceCoord o i = s) ∧ ∀ k l, k ≠ l →
        |minkowskiPairing (T.unitNormal k) (T.unitNormal l)| ≤ 1 ∧
        √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector o)) ≤ 2 := by
  set S := ∑ i, ∑ j, T.vertexGram i j with hS
  have hS1 : 46 / 25 ≤ S := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (T.row_sum_bounds hV i).1
    simp at this
    linarith
  have hS0 : 0 < √S := sqrt_pos.2 (by linarith)
  set s := (√S)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hS0
  have hs1 : s ≤ 3 / 4 := by
    rw [hs, inv_le_iff_one_le_mul₀ hS0]
    have : 4 / 3 ≤ √S := le_sqrt_of_sq_le (by linarith)
    linarith
  have hq : (fun _ : Fin 4 => s) ⬝ᵥ (T.vertexGram *ᵥ fun _ => s) = 1 := by
    simp only [dotProduct, mulVec, ← sum_mul, ← mul_sum]
    rw [← hS, hs]
    field_simp
    rw [sq_sqrt (by linarith)]
  obtain ⟨o, ho⟩ := T.exists_faceCoord_eq (fun _ => hs0.le) hq
  refine ⟨o, s, hs0, hs1, fun i => ?_, congrFun ho, fun k l hkl => ?_⟩
  · rw [ho]
    refine ⟨hs0.le, ?_⟩
    rw [mulVec, dotProduct, ← sum_mul]
    exact mul_nonneg (by linarith [(T.row_sum_bounds hV i).1]) hs0.le
  · have hc := T.abs_normalGram_le_one hkl
    simp only [normalGram, of_apply, abs_neg] at hc
    refine ⟨hc, sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩
    have e : ∀ i, minkowskiPairing (sheetVector o) (T.unitNormal i) = s := congrFun ho
    rw [pairLevel, e, e]
    have := abs_le.1 hc
    nlinarith

/-- **The dichotomy**: bounded distance from the centre, or near an edge. -/
theorem cosh_dist_le_or_exists_pairLevel_lt {o : Hyperbolic.UpperHalfSpace} {s : ℝ}
    (hs0 : 0 < s) (hs : s ≤ 3 / 4) (ho : ∀ i, T.faceCoord o i = s)
    {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ T.body) :
    cosh (dist o X) ≤ 1000 ∨ ∃ k l, k ≠ l ∧
      √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector X)) < 1 / 20 := by
  set u := T.faceCoord X with hu
  set S := ∑ i, u i with hS
  rcases le_or_gt S 2000 with hle | hlt
  · left
    rw [T.cosh_dist_eq_sum ho]
    have h : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        u i * (s * ∑ j, T.vertexGram i j) ≤ u i * (3 / 4 * (54 / 100)) := fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul hs (T.row_sum_bounds hV i).2
        (by linarith [(T.row_sum_bounds hV i).1]) (by norm_num)) (hX i).1
    have := Finset.sum_le_sum h
    rw [← sum_mul, ← hS] at this
    linarith
  · right
    have hp : ∀ i, u i * (24 / 100 * S - 1 / 2 * u i) ≤ 1 := by
      intro i
      have h1 : 24 / 100 * S - 1 / 2 * u i ≤ (T.vertexGram *ᵥ u) i := by
        rw [mulVec, dotProduct, ← add_sum_erase _ _ (Finset.mem_univ i), hS,
          ← add_sum_erase _ u (Finset.mem_univ i)]
        have h2 : ∑ j ∈ Finset.univ.erase i, 24 / 100 * u j ≤
            ∑ j ∈ Finset.univ.erase i, T.vertexGram i j * u j :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (hV.off (ne_of_mem_erase hj).symm).1 (hX j).1
        rw [← mul_sum] at h2
        nlinarith [mul_le_mul_of_nonneg_right (hV.diag i).1 (hX i).1]
      refine le_trans (mul_le_mul_of_nonneg_left h1 (hX i).1) ?_
      rw [← T.faceCoord_quadratic X, dotProduct]
      exact Finset.single_le_sum (f := fun j => u j * (T.vertexGram *ᵥ u) j)
        (fun j _ => mul_nonneg (hX j).1 (hX j).2) (Finset.mem_univ i)
    have hsmall : ∀ i, 2 / 5 * S ≤ u i ∨ u i ≤ 1 / 80 := fun i => by
      refine or_iff_not_imp_left.2 fun h => ?_
      have h3 : 80 * u i ≤ (24 / 100 * S - 1 / 2 * u i) * u i :=
        mul_le_mul_of_nonneg_right (by linarith) (hX i).1
      linarith [hp i]
    obtain ⟨k, l, hkl, hk, hl⟩ : ∃ k l, k ≠ l ∧ u k ≤ 1 / 80 ∧ u l ≤ 1 / 80 := by
      have hS4 : u 0 + u 1 + u 2 + u 3 = S := by rw [hS, Fin.sum_univ_four]
      have := hX
      rcases hsmall 0 with a | a <;> rcases hsmall 1 with b | b <;>
        rcases hsmall 2 with c | c <;> rcases hsmall 3 with d | d <;>
        first
          | exact ⟨0, 1, by decide, a, b⟩ | exact ⟨0, 2, by decide, a, c⟩
          | exact ⟨0, 3, by decide, a, d⟩ | exact ⟨1, 2, by decide, b, c⟩
          | exact ⟨1, 3, by decide, b, d⟩ | exact ⟨2, 3, by decide, c, d⟩
          | linarith [(this 0).1, (this 1).1, (this 2).1, (this 3).1]
    refine ⟨k, l, hkl, ?_⟩
    have hc := T.abs_normalGram_le_one hkl
    simp only [normalGram, of_apply, abs_neg] at hc
    refine (sqrt_lt' (by norm_num)).2 ?_
    rw [pairLevel]
    change u k ^ 2 + u l ^ 2 + _ * u k * u l < _
    have hk0 : 0 ≤ u k := (hX k).1
    have hl0 : 0 ≤ u l := (hX l).1
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.1 hc).2 (mul_nonneg hk0 hl0),
      mul_le_mul hk hk hk0 (by norm_num), mul_le_mul hl hl hl0 (by norm_num),
      mul_le_mul hk hl hl0 (by norm_num)]

/-- **The reached level**: a vector of level `1/20` on the side of an edge is near the centre. -/
theorem cosh_dist_le_of_level_eq {o : Hyperbolic.UpperHalfSpace} {s : ℝ}
    (hs0 : 0 < s) (hs : s ≤ 3 / 4) (ho : ∀ i, T.faceCoord o i = s) {k l : Fin 4} (hkl : k ≠ l)
    (hc0 : 0 ≤ minkowskiPairing (T.unitNormal k) (T.unitNormal l))
    {W : Hyperbolic.UpperHalfSpace}
    (hlevel : √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector W)) = 1 / 20)
    (hk : 0 ≤ T.faceCoord W k) (hl : 0 ≤ T.faceCoord W l)
    (hside : ∀ a, a ≠ k → a ≠ l → 0 ≤ (T.vertexGram *ᵥ T.faceCoord W) a) :
    cosh (dist o W) ≤ 1000 := by
  obtain ⟨e, rfl, rfl⟩ := exists_perm_apply_two_three hkl
  set u := T.faceCoord W with hu
  set c := minkowskiPairing (T.unitNormal (e 2)) (T.unitNormal (e 3)) with hcdef
  have hc1 : c ≤ 1 := by
    have hc := T.abs_normalGram_le_one hkl
    simp only [normalGram, of_apply, abs_neg] at hc
    exact (abs_le.1 hc).2
  have hq : u (e 2) ^ 2 + u (e 3) ^ 2 + 2 * c * u (e 2) * u (e 3) = (1 / 20) ^ 2 := by
    rw [← hlevel, sq_sqrt, pairLevel]
    · rfl
    · by_contra hn
      rw [sqrt_eq_zero'.2 (not_le.1 hn).le] at hlevel
      norm_num at hlevel
  have hkl0 := mul_nonneg (mul_nonneg hc0 hk) hl
  have hub : u (e 2) ≤ 1 / 20 ∧ u (e 3) ≤ 1 / 20 := ⟨by nlinarith, by nlinarith⟩
  have hlow : 1 / 20 ≤ u (e 2) + u (e 3) := by
    nlinarith [mul_le_mul_of_nonneg_right hc1 (mul_nonneg hk hl)]
  have hsum : ∀ f : Fin 4 → ℝ, ∑ i, f i = f (e 0) + f (e 1) + f (e 2) + f (e 3) := fun f => by
    rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  have ne : ∀ a b : Fin 4, a ≠ b → e a ≠ e b := fun a b h => e.injective.ne h
  have hmul : ∀ i, (T.vertexGram *ᵥ u) i = T.vertexGram i (e 0) * u (e 0) +
      T.vertexGram i (e 1) * u (e 1) + T.vertexGram i (e 2) * u (e 2) +
        T.vertexGram i (e 3) * u (e 3) := fun i => hsum fun j => T.vertexGram i j * u j
  set x := u (e 0)
  set y := u (e 1)
  set p := (T.vertexGram *ᵥ u) (e 0) with hp
  set r := (T.vertexGram *ᵥ u) (e 1) with hr
  have hp0 : 0 ≤ p := hside _ (ne 0 2 (by decide)) (ne 0 3 (by decide))
  have hr0 : 0 ≤ r := hside _ (ne 1 2 (by decide)) (ne 1 3 (by decide))
  have hquad := T.faceCoord_quadratic W
  rw [dotProduct, hsum, ← hu] at hquad
  simp only [← hp, ← hr] at hquad
  rw [hmul (e 2), hmul (e 3)] at hquad
  rw [hmul] at hp hr
  have sym : ∀ a b, T.vertexGram (e a) (e b) = T.vertexGram (e b) (e a) := fun a b =>
    hV.symm.apply _ _
  rw [sym 2 0, sym 2 1, sym 3 0, sym 3 1, sym 3 2] at hquad
  obtain ⟨f02, g02⟩ := hV.off (ne 0 2 (by decide))
  obtain ⟨f03, g03⟩ := hV.off (ne 0 3 (by decide))
  obtain ⟨f12, g12⟩ := hV.off (ne 1 2 (by decide))
  obtain ⟨f13, g13⟩ := hV.off (ne 1 3 (by decide))
  obtain ⟨f23, g23⟩ := hV.off (ne 2 3 (by decide))
  obtain ⟨f01, g01⟩ := hV.off (ne 0 1 (by decide))
  set E := T.vertexGram (e 0) (e 2) * u (e 2) + T.vertexGram (e 0) (e 3) * u (e 3) with hE
  set F := T.vertexGram (e 1) (e 2) * u (e 2) + T.vertexGram (e 1) (e 3) * u (e 3) with hF
  set Q := u (e 2) * (T.vertexGram (e 2) (e 2) * u (e 2) + T.vertexGram (e 2) (e 3) * u (e 3)) +
    u (e 3) * (T.vertexGram (e 2) (e 3) * u (e 2) + T.vertexGram (e 3) (e 3) * u (e 3)) with hQ
  have hbal : x * (p + E) + y * (r + F) + Q = 1 := by
    rw [hE, hF, hQ]
    linear_combination hquad
  clear_value E F Q p r
  have hQ0 : -1 ≤ Q := by
    rw [hQ]
    linarith [mul_le_mul_of_nonneg_right (hV.diag (e 2)).1 (mul_self_nonneg (u (e 2))),
      mul_le_mul_of_nonneg_right (hV.diag (e 3)).1 (mul_self_nonneg (u (e 3))),
      mul_le_mul hub.1 hub.1 hk (by norm_num), mul_le_mul hub.2 hub.2 hl (by norm_num),
      mul_nonneg (by linarith : 0 ≤ T.vertexGram (e 2) (e 3)) (mul_nonneg hk hl)]
  have hElow : 12 / 1000 ≤ E ∧ 12 / 1000 ≤ F := by
    rw [hE, hF]
    constructor <;> linarith [mul_le_mul_of_nonneg_right f02 hk, mul_le_mul_of_nonneg_right f03 hl,
      mul_le_mul_of_nonneg_right f12 hk, mul_le_mul_of_nonneg_right f13 hl]
  have hEup : E ≤ 3 / 100 ∧ F ≤ 3 / 100 := by
    rw [hE, hF]
    constructor <;> linarith [mul_le_mul_of_nonneg_right g02 hk, mul_le_mul_of_nonneg_right g03 hl,
      mul_le_mul_of_nonneg_right g12 hk, mul_le_mul_of_nonneg_right g13 hl]
  obtain ⟨hx, hy⟩ := le_of_corner_forms (hV.diag (e 0)).2 (hV.diag (e 1)).2
    (by linarith : 0 ≤ T.vertexGram (e 0) (e 1)) hp0 hr0 hElow hEup hQ0
    (x := x) (y := y) (by rw [hp, hE]; ring) (by rw [hr, hF, sym 1 0]; ring) hbal
  rw [T.cosh_dist_eq_sum ho, hsum]
  have hrow : ∀ i, 0 ≤ s * ∑ j, T.vertexGram i j ∧ s * ∑ j, T.vertexGram i j ≤ 1 := fun i => by
    obtain ⟨h1, h2⟩ := T.row_sum_bounds hV i
    exact ⟨mul_nonneg hs0.le (by linarith), by nlinarith⟩
  have hb : ∀ i z, u i ≤ z → 0 ≤ z → u i * (s * ∑ j, T.vertexGram i j) ≤ z := fun i z h1 h2 =>
    (mul_le_mul_of_nonneg_right h1 (hrow i).1).trans (mul_le_of_le_one_right h2 (hrow i).2)
  linarith [hb (e 0) 200 hx (by norm_num), hb (e 1) 200 hy (by norm_num),
    hb (e 2) 1 (by linarith [hub.1]) zero_le_one, hb (e 3) 1 (by linarith [hub.2]) zero_le_one]

/-- **Radial segments from the edges.**  A point of the tetrahedron is near the centre, or is
moved less than `1/20` by the rotation about an edge; in the second case it is in the set of the
edge, or the radial segment from that set through it reaches level `1/20` near the centre. -/
theorem exists_radial_of_mem_body {o : Hyperbolic.UpperHalfSpace} {s : ℝ}
    (hs0 : 0 < s) (hs : s ≤ 3 / 4) (ho : ∀ i, T.faceCoord o i = s) {A B : Fin 4 → Fin 4 → ℝ}
    (hdata : ∀ k l, k ≠ l → 0 < A k l ∧ 0 ≤ B k l ∧ B k l ≤ A k l ∧
      0 ≤ minkowskiPairing (T.unitNormal k) (T.unitNormal l) ∧
      4 * A k l * B k l = 1 - minkowskiPairing (T.unitNormal k) (T.unitNormal l) ^ 2)
    {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ T.body) :
    cosh (dist o X) ≤ 1000 ∨ ∃ k l, k ≠ l ∧
      √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector X)) < 1 / 20 ∧
      (√(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector X)) ≤ A k l - B k l ∨
        ∃ z w, √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector z)) = A k l - B k l ∧
          √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector w)) = 1 / 20 ∧
          infDist X {Y | √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector Y)) ≤
            A k l - B k l} = dist z X ∧
          infDist w {Y | √(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector Y)) ≤
            A k l - B k l} = dist z w ∧
          dist z X + dist X w = dist z w ∧ cosh (dist o w) ≤ 1000) := by
  rcases T.cosh_dist_le_or_exists_pairLevel_lt hV hs0 hs ho hX with h | ⟨k, l, hkl, hlt⟩
  · exact Or.inl h
  refine Or.inr ⟨k, l, hkl, hlt, ?_⟩
  obtain ⟨hA, hB, hBA, hc0, hAB⟩ := hdata k l hkl
  rcases le_or_gt (√(pairLevel (T.unitNormal k) (T.unitNormal l) (sheetVector X)))
    (A k l - B k l) with h | h
  · exact Or.inl h
  refine Or.inr ?_
  have hk := T.minkowskiPairing_unitNormal_self k
  have hl := T.minkowskiPairing_unitNormal_self l
  have hc := T.abs_normalGram_le_one hkl
  simp only [normalGram, of_apply, abs_neg] at hc
  have hne : T.unitNormal k + T.unitNormal l ≠ 0 := fun h0 => by
    have := congrArg (minkowskiPairing (T.dualVertex k)) h0
    rw [minkowskiPairing_add_right, T.minkowskiPairing_dualVertex_unitNormal,
      T.minkowskiPairing_dualVertex_unitNormal, if_pos rfl, if_neg hkl] at this
    simp [minkowskiPairing] at this
  obtain ⟨x, hx0, hx, hinf, z, hz, hzX, hw⟩ :=
    exists_radial_pair hk hl hc hA hB hAB hBA hne (by linarith) h
  obtain ⟨y, hy⟩ := exists_profile_eq hA hB (Or.inl (by norm_num : (0 : ℝ) < 1 / 20))
  have hxy : x ≤ y := not_lt.1 fun hyx => by
    have := profile_lt_profile hA hB hyx
    linarith
  obtain ⟨w, hwl, hwinf, hzw, hXw, lam, μ, hlam, hμ, hwk, hwl', hwv⟩ := hw y hxy
  refine ⟨z, w, hz, hwl.trans hy, by rw [hinf, dist_comm, hzX], by rw [hwinf, hzw],
    by rw [hzw, dist_comm z X, hzX, hXw]; ring, ?_⟩
  refine T.cosh_dist_le_of_level_eq hV hs0 hs ho hkl hc0 (hwl.trans hy)
    (show 0 ≤ minkowskiPairing _ _ from hwk ▸ mul_nonneg hlam (hX k).1)
    (show 0 ≤ minkowskiPairing _ _ from hwl' ▸ mul_nonneg hlam (hX l).1) fun a hak hal => ?_
  rw [T.vertexGram_mulVec_faceCoord, hwv _
    (by rw [minkowskiPairing_comm, T.minkowskiPairing_dualVertex_unitNormal, if_neg hak])
    (by rw [minkowskiPairing_comm, T.minkowskiPairing_dualVertex_unitNormal, if_neg hal]),
    ← T.vertexGram_mulVec_faceCoord]
  exact mul_nonneg hμ.le (hX a).2

end UpperHalfSpace.TruncatedTetrahedron
