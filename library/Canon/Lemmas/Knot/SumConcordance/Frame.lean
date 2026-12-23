/-
A frame transverse to a path of planes in four-space.
-/
import Canon.Lemmas.Analysis.ThinTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A frame transverse to a path of planes in `ℝ³ × ℝ`

Let `a u`, `b u` be a smooth path of pairs of linearly independent vectors of `ℝ³ × ℝ` which is
the constant pair `((0, 1, 0), 0)`, `(0, 1)` near both ends of the interval `[0, 1]`.  Then there
is a smooth path of pairs `N₁ u`, `N₂ u` completing `a u`, `b u` to a basis of `ℝ³ × ℝ` which is
the constant pair `((1, 0, 0), 0)`, `((0, 0, 1), 0)` near both ends
(`Knot.SumConcordance.exists_frame`).

The first vector is a constant generic vector `(w, 1)` in the middle, joined linearly to
`((1, 0, 0), 0)` near the ends; the second is the horizontal part
`a₄ (b × N₁) + b₄ (N₁ × a) + N₁₄ (a × b)` of the triple product of `a`, `b` and `N₁`.
-/

open scoped ContDiff

namespace Knot

namespace SumConcordance

/-- Two vectors of `ℝ³ × ℝ` are equal exactly when their four coordinates are. -/
theorem frame_ext_iff (v v' : EuclideanSpace ℝ (Fin 3) × ℝ) :
    v = v' ↔ v.1 0 = v'.1 0 ∧ v.1 1 = v'.1 1 ∧ v.1 2 = v'.1 2 ∧ v.2 = v'.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine Prod.ext ?_ h3
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Three real numbers whose squares add up to zero vanish. -/
theorem frame_eq_zero_of_sq_add_sq_add_sq {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

/-- The middle of the frame, in coordinates.  Let `A = a - a₃ w` and `B = b - b₃ w` be linearly
independent vectors of `ℝ³`, and let `T = a₃ (b × w) + b₃ (w × a) + a × b`, which is `A × B`.
Then `(a, a₃)`, `(b, b₃)`, `(w, 1)` and `(T, 0)` are linearly independent in `ℝ³ × ℝ`. -/
theorem frame_eq_zero_of_generic {a0 a1 a2 a3 b0 b1 b2 b3 w0 w1 w2 : ℝ}
    (H : ∀ p q : ℝ, p * (a0 - a3 * w0) + q * (b0 - b3 * w0) = 0 →
      p * (a1 - a3 * w1) + q * (b1 - b3 * w1) = 0 →
      p * (a2 - a3 * w2) + q * (b2 - b3 * w2) = 0 → p = 0 ∧ q = 0)
    {x₁ x₂ x₃ x₄ : ℝ}
    (h0 : x₁ * a0 + x₂ * b0 + x₃ * w0 + x₄ * (a3 * (b1 * w2 - b2 * w1) +
      b3 * (w1 * a2 - w2 * a1) + (a1 * b2 - a2 * b1)) = 0)
    (h1 : x₁ * a1 + x₂ * b1 + x₃ * w1 + x₄ * (a3 * (b2 * w0 - b0 * w2) +
      b3 * (w2 * a0 - w0 * a2) + (a2 * b0 - a0 * b2)) = 0)
    (h2 : x₁ * a2 + x₂ * b2 + x₃ * w2 + x₄ * (a3 * (b0 * w1 - b1 * w0) +
      b3 * (w0 * a1 - w1 * a0) + (a0 * b1 - a1 * b0)) = 0)
    (h3 : x₁ * a3 + x₂ * b3 + x₃ = 0) : x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  set A0 := a0 - a3 * w0 with hA0
  set A1 := a1 - a3 * w1 with hA1
  set A2 := a2 - a3 * w2 with hA2
  set B0 := b0 - b3 * w0 with hB0
  set B1 := b1 - b3 * w1 with hB1
  set B2 := b2 - b3 * w2 with hB2
  set C0 := A1 * B2 - A2 * B1 with hC0
  set C1 := A2 * B0 - A0 * B2 with hC1
  set C2 := A0 * B1 - A1 * B0 with hC2
  have e0 : x₁ * A0 + x₂ * B0 + x₄ * C0 = 0 := by
    rw [hC0, hA0, hA1, hA2, hB0, hB1, hB2]
    linear_combination h0 - w0 * h3
  have e1 : x₁ * A1 + x₂ * B1 + x₄ * C1 = 0 := by
    rw [hC1, hA0, hA1, hA2, hB0, hB1, hB2]
    linear_combination h1 - w1 * h3
  have e2 : x₁ * A2 + x₂ * B2 + x₄ * C2 = 0 := by
    rw [hC2, hA0, hA1, hA2, hB0, hB1, hB2]
    linear_combination h2 - w2 * h3
  have hC : C0 ^ 2 + C1 ^ 2 + C2 ^ 2 ≠ 0 := by
    intro hsq
    obtain ⟨c0, c1, c2⟩ := frame_eq_zero_of_sq_add_sq_add_sq hsq
    have hq := H (-(A0 * B0 + A1 * B1 + A2 * B2)) (A0 ^ 2 + A1 ^ 2 + A2 ^ 2)
      (by linear_combination A2 * c1 - A1 * c2) (by linear_combination A0 * c2 - A2 * c0)
      (by linear_combination A1 * c0 - A0 * c1)
    have hA : A0 ^ 2 + A1 ^ 2 + A2 ^ 2 = 0 := hq.2
    obtain ⟨z0, z1, z2⟩ := frame_eq_zero_of_sq_add_sq_add_sq hA
    have h10 := H 1 0 (by rw [z0]; ring) (by rw [z1]; ring) (by rw [z2]; ring)
    exact one_ne_zero h10.1
  have hx4 : x₄ = 0 := by
    have h : x₄ * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) = 0 := by
      linear_combination C0 * e0 + C1 * e1 + C2 * e2
    exact (mul_eq_zero.1 h).resolve_right hC
  subst hx4
  have h12 := H x₁ x₂ (by linear_combination e0) (by linear_combination e1)
    (by linear_combination e2)
  obtain ⟨r1, r2⟩ := h12
  subst r1 r2
  refine ⟨rfl, rfl, ?_, rfl⟩
  linear_combination h3

/-- A generic vector: some vector `(w, 1)` of `ℝ³ × ℝ` with `w 2 ≠ 0` lies in none of the planes
spanned by `a u` and `b u`, the union of these planes being the range of a map of `ℝ³`. -/
theorem exists_frame_generic {a b : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) :
    ∃ w : EuclideanSpace ℝ (Fin 3), w 2 ≠ 0 ∧
      ∀ u (x y : ℝ), x • a u + y • b u ≠ (w, (1 : ℝ)) := by
  have hg : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => p.1 • a p.2.2 + p.2.1 • b p.2.2 :=
    (contDiff_fst.smul (ha.comp (contDiff_snd.comp contDiff_snd))).add
      ((contDiff_fst.comp contDiff_snd).smul (hb.comp (contDiff_snd.comp contDiff_snd)))
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := by
    simp
  have hdense := hg.dense_compl_range_of_finrank_lt_finrank hfin
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) × ℝ | v.2 ≠ 0 ∧ v.1 2 ≠ 0} :=
    (isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨v, ⟨hv2, hv12⟩, hv⟩ := hdense.inter_open_nonempty _ hopen
    ⟨((!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)), by simp⟩
  refine ⟨v.2⁻¹ • v.1, ?_, ?_⟩
  · simpa using ⟨hv2, hv12⟩
  · intro u x y h
    apply hv
    refine ⟨(v.2 * x, v.2 * y, u), ?_⟩
    change (v.2 * x) • a u + (v.2 * y) • b u = v
    rw [mul_smul, mul_smul, ← smul_add, h]
    refine Prod.ext ?_ ?_
    · simp [smul_smul, hv2]
    · simp

/-- A smooth step for the frame: a smooth function with values in `[0, 1]` that vanishes for
`u < ε / 2` and for `1 - ε / 2 < u` and is `1` for `ε ≤ u ≤ 1 - ε`. -/
theorem exists_frame_step {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧
      (∀ u, u < ε / 2 ∨ 1 - ε / 2 < u → χ u = 0) ∧ ∀ u, ε ≤ u → u ≤ 1 - ε → χ u = 1 := by
  have hε2 : 0 < ε / 2 := half_pos hε
  refine ⟨fun u => Real.smoothTransition ((u - ε / 2) / (ε / 2)) *
    Real.smoothTransition ((1 - ε / 2 - u) / (ε / 2)), ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · intro u
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · rintro u (hu | hu)
    · have h : (u - ε / 2) / (ε / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε2.le
      simp only [Real.smoothTransition.zero_of_nonpos h, zero_mul]
    · have h : (1 - ε / 2 - u) / (ε / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hε2.le
      simp only [Real.smoothTransition.zero_of_nonpos h, mul_zero]
  · intro u h1 h2
    have h : 1 ≤ (u - ε / 2) / (ε / 2) := by
      rw [le_div_iff₀ hε2]
      linarith
    have h' : 1 ≤ (1 - ε / 2 - u) / (ε / 2) := by
      rw [le_div_iff₀ hε2]
      linarith
    simp only [Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le h',
      mul_one]

/-- **A frame transverse to a path of planes.**  A smooth path of pairs of linearly independent
vectors `a u`, `b u` of `ℝ³ × ℝ` that is the pair `((0, 1, 0), 0)`, `(0, 1)` near both ends of
`[0, 1]` is completed to a smooth path of bases by vectors `N₁ u`, `N₂ u` that are
`((1, 0, 0), 0)` and `((0, 0, 1), 0)` near both ends; the last coordinate of `N₁` is at most `1`
in absolute value and that of `N₂` vanishes. -/
theorem exists_frame {a b : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b)
    (hind : ∀ u (x y : ℝ), x • a u + y • b u = 0 → x = 0 ∧ y = 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 / 2)
    (hend : ∀ u, u < ε ∨ 1 - ε < u → a u = (!₂[0, 1, 0], 0) ∧ b u = (0, 1)) :
    ∃ N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ, ContDiff ℝ ∞ N₁ ∧ ContDiff ℝ ∞ N₂ ∧
      (∀ u, |(N₁ u).2| ≤ 1) ∧ (∀ u, (N₂ u).2 = 0) ∧
      (∃ ε' > 0, ε' < 1 / 2 ∧ ∀ u, u < ε' ∨ 1 - ε' < u →
        N₁ u = (!₂[1, 0, 0], 0) ∧ N₂ u = (!₂[0, 0, 1], 0)) ∧
      ∀ u (x₁ x₂ x₃ x₄ : ℝ), x₁ • a u + x₂ • b u + x₃ • N₁ u + x₄ • N₂ u = 0 →
        x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  obtain ⟨w, hw2, hw⟩ := exists_frame_generic (ha.of_le (by norm_cast)) (hb.of_le (by norm_cast))
  obtain ⟨χ, hχ, hχ01, hχ0, hχ1⟩ := exists_frame_step hε
  -- the coordinates of `a`, `b` and of the first vector of the frame
  have hac : ∀ i, ContDiff ℝ ∞ fun u => (a u).1 i := fun i => contDiff_euclidean.1 ha.fst i
  have hbc : ∀ i, ContDiff ℝ ∞ fun u => (b u).1 i := fun i => contDiff_euclidean.1 hb.fst i
  have ha3 : ContDiff ℝ ∞ fun u => (a u).2 := ha.snd
  have hb3 : ContDiff ℝ ∞ fun u => (b u).2 := hb.snd
  set n0 : ℝ → ℝ := fun u => 1 - χ u + χ u * w 0 with hn0
  set n1 : ℝ → ℝ := fun u => χ u * w 1 with hn1
  set n2 : ℝ → ℝ := fun u => χ u * w 2 with hn2
  have hn0c : ContDiff ℝ ∞ n0 := (contDiff_const.sub hχ).add (hχ.mul contDiff_const)
  have hn1c : ContDiff ℝ ∞ n1 := hχ.mul contDiff_const
  have hn2c : ContDiff ℝ ∞ n2 := hχ.mul contDiff_const
  set T0 : ℝ → ℝ := fun u => (a u).2 * ((b u).1 1 * n2 u - (b u).1 2 * n1 u) +
    (b u).2 * (n1 u * (a u).1 2 - n2 u * (a u).1 1) +
    χ u * ((a u).1 1 * (b u).1 2 - (a u).1 2 * (b u).1 1) with hT0
  set T1 : ℝ → ℝ := fun u => (a u).2 * ((b u).1 2 * n0 u - (b u).1 0 * n2 u) +
    (b u).2 * (n2 u * (a u).1 0 - n0 u * (a u).1 2) +
    χ u * ((a u).1 2 * (b u).1 0 - (a u).1 0 * (b u).1 2) with hT1
  set T2 : ℝ → ℝ := fun u => (a u).2 * ((b u).1 0 * n1 u - (b u).1 1 * n0 u) +
    (b u).2 * (n0 u * (a u).1 1 - n1 u * (a u).1 0) +
    χ u * ((a u).1 0 * (b u).1 1 - (a u).1 1 * (b u).1 0) with hT2
  have hT0c : ContDiff ℝ ∞ T0 :=
    ((ha3.mul (((hbc 1).mul hn2c).sub ((hbc 2).mul hn1c))).add
      (hb3.mul ((hn1c.mul (hac 2)).sub (hn2c.mul (hac 1))))).add
      (hχ.mul (((hac 1).mul (hbc 2)).sub ((hac 2).mul (hbc 1))))
  have hT1c : ContDiff ℝ ∞ T1 :=
    ((ha3.mul (((hbc 2).mul hn0c).sub ((hbc 0).mul hn2c))).add
      (hb3.mul ((hn2c.mul (hac 0)).sub (hn0c.mul (hac 2))))).add
      (hχ.mul (((hac 2).mul (hbc 0)).sub ((hac 0).mul (hbc 2))))
  have hT2c : ContDiff ℝ ∞ T2 :=
    ((ha3.mul (((hbc 0).mul hn1c).sub ((hbc 1).mul hn0c))).add
      (hb3.mul ((hn0c.mul (hac 1)).sub (hn1c.mul (hac 0))))).add
      (hχ.mul (((hac 0).mul (hbc 1)).sub ((hac 1).mul (hbc 0))))
  refine ⟨fun u => ((!₂[n0 u, n1 u, n2 u] : EuclideanSpace ℝ (Fin 3)), χ u),
    fun u => ((!₂[T0 u, T1 u, T2 u] : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) hχ
    fin_cases i
    · simpa using hn0c
    · simpa using hn1c
    · simpa using hn2c
  · refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) contDiff_const
    fin_cases i
    · simpa using hT0c
    · simpa using hT1c
    · simpa using hT2c
  · intro u
    exact abs_le.2 ⟨by linarith [(hχ01 u).1], (hχ01 u).2⟩
  · intro u
    rfl
  · refine ⟨ε / 2, half_pos hε, by linarith, fun u hu => ?_⟩
    have hχu : χ u = 0 := hχ0 u hu
    obtain ⟨hau, hbu⟩ := hend u (by rcases hu with hu | hu <;> [left; right] <;> linarith)
    constructor
    · rw [frame_ext_iff]
      simp [hn0, hn1, hn2, hχu]
    · rw [frame_ext_iff]
      simp [hT0, hT1, hT2, hn0, hn1, hn2, hχu, hau, hbu]
  · intro u x₁ x₂ x₃ x₄ h
    rw [frame_ext_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have e0 : x₁ * (a u).1 0 + x₂ * (b u).1 0 + x₃ * n0 u + x₄ * T0 u = 0 := by simpa using h0
    have e1 : x₁ * (a u).1 1 + x₂ * (b u).1 1 + x₃ * n1 u + x₄ * T1 u = 0 := by simpa using h1
    have e2 : x₁ * (a u).1 2 + x₂ * (b u).1 2 + x₃ * n2 u + x₄ * T2 u = 0 := by simpa using h2
    have e3 : x₁ * (a u).2 + x₂ * (b u).2 + x₃ * χ u = 0 := by simpa using h3
    by_cases hu : u < ε ∨ 1 - ε < u
    · -- near the ends the pair is standard
      obtain ⟨hau, hbu⟩ := hend u hu
      simp only [hT0, hT1, hT2, hau, hbu] at e0 e1 e2 e3
      simp at e0 e1 e2 e3
      have hpos : n0 u ^ 2 + n2 u ^ 2 ≠ 0 := by
        by_cases hχu : χ u = 0
        · simp [hn0, hn2, hχu]
        · have hne : n2 u ≠ 0 := mul_ne_zero hχu hw2
          have := sq_nonneg (n0 u)
          have := pow_pos (abs_pos.2 hne) 2
          rw [sq_abs] at this
          linarith
      have hx3 : x₃ = 0 := by
        have h : x₃ * (n0 u ^ 2 + n2 u ^ 2) = 0 := by linear_combination n0 u * e0 + n2 u * e2
        exact (mul_eq_zero.1 h).resolve_right hpos
      have hx4 : x₄ = 0 := by
        have h : x₄ * (n0 u ^ 2 + n2 u ^ 2) = 0 := by linear_combination n0 u * e2 - n2 u * e0
        exact (mul_eq_zero.1 h).resolve_right hpos
      subst hx3 hx4
      refine ⟨by linear_combination e1, by linear_combination e3, rfl, rfl⟩
    · -- in the middle the first vector of the frame is the generic one
      have hχu : χ u = 1 := hχ1 u (by by_contra hc; exact hu (Or.inl (lt_of_not_ge hc)))
        (by by_contra hc; exact hu (Or.inr (lt_of_not_ge hc)))
      have H : ∀ p q : ℝ, p * ((a u).1 0 - (a u).2 * w 0) + q * ((b u).1 0 - (b u).2 * w 0) = 0 →
          p * ((a u).1 1 - (a u).2 * w 1) + q * ((b u).1 1 - (b u).2 * w 1) = 0 →
          p * ((a u).1 2 - (a u).2 * w 2) + q * ((b u).1 2 - (b u).2 * w 2) = 0 →
          p = 0 ∧ q = 0 := by
        intro p q g0 g1 g2
        have hs : p • a u + q • b u = (p * (a u).2 + q * (b u).2) • (w, (1 : ℝ)) := by
          rw [frame_ext_iff]
          simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, mul_one]
          exact ⟨by linear_combination g0, by linear_combination g1, by linear_combination g2,
            trivial⟩
        by_cases hs0 : p * (a u).2 + q * (b u).2 = 0
        · rw [hs0, zero_smul] at hs
          exact hind u p q hs
        · exfalso
          apply hw u ((p * (a u).2 + q * (b u).2)⁻¹ * p) ((p * (a u).2 + q * (b u).2)⁻¹ * q)
          rw [mul_smul, mul_smul, ← smul_add, hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      simp only [hT0, hT1, hT2, hn0, hn1, hn2, hχu] at e0 e1 e2 e3
      exact frame_eq_zero_of_generic H (by linear_combination e0) (by linear_combination e1)
        (by linear_combination e2) (by linear_combination e3)

end SumConcordance

end Knot
