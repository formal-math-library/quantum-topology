/-
Six numbers of hyperbolic type and the truncated tetrahedra that they determine.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Edges
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Realisation

/-!
# Hyperbolic type and truncated tetrahedra

The inequalities of hyperbolic type say that the numbers `2π|θᵢ - 1/2|` have sums below `π` at
the four vertices, which is the condition for a truncated tetrahedron with these angles to exist.
The hyperideal ones among them are those with no entry `1/2`.

## Main results

* `UpperHalfSpace.isHyperbolicAngleTuple_iff_exists`: hyperbolic type is the existence of the
  tetrahedron.
* `UpperHalfSpace.exists_isHyperideal_iff`: the hyperideal ones.
-/

noncomputable section

open Real

namespace UpperHalfSpace

/-- The six inequalities of hyperbolic type on three numbers say that their distances to `1/2`
have sum below `1/2`. -/
theorem isHyperbolicAngleTriple_iff {a b c : ℝ} :
    IsHyperbolicAngleTriple a b c ↔ |a - 1 / 2| + |b - 1 / 2| + |c - 1 / 2| < 1 / 2 := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7, h8⟩
    rcases abs_choice (a - 1 / 2) with e1 | e1 <;> rcases abs_choice (b - 1 / 2) with e2 | e2 <;>
      rcases abs_choice (c - 1 / 2) with e3 | e3 <;> rw [e1, e2, e3] <;> linarith
  · intro h
    have := le_abs_self (a - 1 / 2); have := neg_abs_le (a - 1 / 2)
    have := le_abs_self (b - 1 / 2); have := neg_abs_le (b - 1 / 2)
    have := le_abs_self (c - 1 / 2); have := neg_abs_le (c - 1 / 2)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The entries of a tuple of hyperbolic type lie strictly between `0` and `1`. -/
theorem IsHyperbolicAngleTuple.mem_Ioo {θ : Fin 6 → ℝ} (hθ : IsHyperbolicAngleTuple θ) (i : Fin 6) :
    0 < θ i ∧ θ i < 1 := by
  obtain ⟨-, ⟨⟨a1, a2, a3⟩, -, a4, a5, a6⟩, ⟨⟨b1, b2, b3⟩, -, b4, b5, b6⟩,
    ⟨⟨c1, c2, c3⟩, -, c4, c5, c6⟩, ⟨⟨d1, d2, d3⟩, -, d4, d5, d6⟩⟩ := hθ
  fin_cases i <;> constructor <;> simp <;> linarith

open TruncatedTetrahedron in
/-- Hyperbolic type in terms of the signed angles. -/
theorem isHyperbolicAngleTuple_iff_isHyperidealAngles {θ : Fin 6 → ℝ} :
    IsHyperbolicAngleTuple θ ↔
      (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧ IsHyperidealAngles fun i => 2 * π * (θ i - 1 / 2) := by
  have key : ∀ i j k, IsHyperbolicAngleTriple (θ i) (θ j) (θ k) ↔
      |2 * π * (θ i - 1 / 2)| + |2 * π * (θ j - 1 / 2)| + |2 * π * (θ k - 1 / 2)| < π := by
    intro i j k
    rw [isHyperbolicAngleTriple_iff]
    simp only [abs_mul, abs_two, abs_of_pos pi_pos]
    constructor <;> intro h <;> nlinarith [pi_pos]
  simp only [IsHyperbolicAngleTuple, key, isHyperidealAngles_iff]
  constructor <;> rintro ⟨h0, h1, h2, h3, h4⟩ <;> refine ⟨h0, h1, h2, ?_, ?_⟩ <;> linarith

open TruncatedTetrahedron in
/-- A truncated tetrahedron with the angles `|2π(θᵢ - 1/2)|` exists for the positive `θ` of
hyperbolic type and for no others. -/
theorem isHyperbolicAngleTuple_iff_exists {θ : Fin 6 → ℝ} :
    IsHyperbolicAngleTuple θ ↔ (∀ i, 0 < θ i) ∧
      ∃ T : TruncatedTetrahedron, T.HasDihedralAngles fun i => |2 * π * (θ i - 1 / 2)| := by
  rw [isHyperbolicAngleTuple_iff_isHyperidealAngles]
  constructor
  · rintro ⟨h0, h⟩
    have hθ := isHyperbolicAngleTuple_iff_isHyperidealAngles.2 ⟨h0, h⟩
    obtain ⟨T, hT⟩ := exists_angles_eq (α := fun i => |2 * π * (θ i - 1 / 2)|)
      (fun i j k hij hik hjk => by simpa only [abs_abs] using h i j k hij hik hjk) fun k =>
        ⟨abs_nonneg _, abs_le.2 ⟨by nlinarith [(h0 k).1, pi_pos], by nlinarith [(h0 k).2, pi_pos]⟩⟩
    exact ⟨fun i => (hθ.mem_Ioo i).1, T, hT⟩
  · rintro ⟨hpos, T, hT⟩
    have ha := T.isHyperidealAngles_angles
    rw [show T.angles = _ from hT] at ha
    refine ⟨fun k => ?_, fun i j l hij hil hjl => by
      simpa only [abs_abs] using ha i j l hij hil hjl⟩
    obtain ⟨h1, h2, h3, h4⟩ := isHyperidealAngles_iff.1 ha
    simp only [abs_abs, abs_mul, abs_two, abs_of_pos pi_pos] at h1 h2 h3 h4
    have hk : 2 * π * |θ k - 1 / 2| < π := by
      have h0 : ∀ i, 0 ≤ 2 * π * |θ i - 1 / 2| := fun i => by positivity
      have := h0 0; have := h0 1; have := h0 2; have := h0 3; have := h0 4; have := h0 5
      fin_cases k <;> simp <;> linarith
    have hk2 : |θ k - 1 / 2| < 1 / 2 := by nlinarith [pi_pos]
    exact ⟨(hpos k).le, by linarith [(abs_lt.1 hk2).2]⟩

/-- The `θ` for which some truncated tetrahedron with the angles `|2π(θᵢ - 1/2)|` has all its
edges in hyperbolic space are those of hyperbolic type with no entry `1/2`. -/
theorem exists_isHyperideal_iff {θ : Fin 6 → ℝ} :
    ((∀ i, 0 < θ i) ∧ ∃ T : TruncatedTetrahedron,
      T.HasDihedralAngles (fun i => |2 * π * (θ i - 1 / 2)|) ∧ T.IsHyperideal) ↔
      IsHyperbolicAngleTuple θ ∧ ∀ i, θ i ≠ 1 / 2 := by
  rw [isHyperbolicAngleTuple_iff_exists]
  constructor
  · rintro ⟨h0, T, hT, hne⟩
    refine ⟨⟨h0, T, hT⟩, fun k hk => ?_⟩
    obtain ⟨p, q, hpq, rfl⟩ : ∃ p q : Fin 4, p ≠ q ∧ TruncatedTetrahedron.edgeIndex p q = k := by
      clear hk
      revert k
      decide
    exact (T.edge_nonempty_iff hpq).1 (hne p q hpq) (by rw [show T.angles = _ from hT]; simp [hk])
  · rintro ⟨⟨h0, T, hT⟩, hhalf⟩
    refine ⟨h0, T, hT, fun p q hpq => (T.edge_nonempty_iff hpq).2 ?_⟩
    rw [show T.angles = _ from hT]
    simpa [pi_ne_zero, sub_eq_zero] using hhalf _

end UpperHalfSpace
