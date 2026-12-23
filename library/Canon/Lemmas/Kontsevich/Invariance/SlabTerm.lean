/-
The alternating sum over the corners of a frame of slabs of the parts of degree `k` of the
Kontsevich integrals of knots presented by its pictures.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabIntegral
import Canon.Lemmas.Kontsevich.Integrand
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# The alternating sum of the terms of degree `k` over a frame of `k` slabs

The pictures at the corners of an admissible frame of `k` slabs differ in the slabs only. Let
knots `L ε` be given, one for each corner, with the same decreasing sequences of regular levels,
whose integrands are the sums over the words of the signed integrands of the pictures. Then the
alternating sum over the corners of the parts of degree `k` of the Kontsevich integrals of the
knots is the class of the chord diagram of the word of the crossings of the slabs: in the
alternating sum of the iterated integrals only that word survives, with the coefficient
`(2πi) ^ k` times its sign.

## Main results

* `Kontsevich.Invariance.SlabFrame.IsAdmissible.sum_coefficient`: the alternating sum of the
  coefficients of a chord diagram.
* `Kontsevich.Invariance.SlabFrame.IsAdmissible.sum_integral_term`: the alternating sum of the
  parts of degree `k`.
-/

open scoped ContDiff Manifold
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The square of the sign of a word is one. -/
theorem wordSign_mul_self {c m : ℕ} (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) :
    wordSign up w * wordSign up w = 1 := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  cases up (w j).1 <;> cases up (w j).2 <;> simp

namespace SlabFrame

variable {k : ℕ} {F : SlabFrame k}

/-- The letters of the word of the crossings of an admissible frame are pairs of edges in
increasing order. -/
theorem IsAdmissible.word_lt (hF : F.IsAdmissible) (j : Fin k) :
    (F.word j).1 < (F.word j).2 :=
  min_lt_max.2 (hF.fst_ne_snd (F.ord j))

/-- **The alternating sum of the coefficients of a chord diagram.**  Let `L ε` be knots, one for
each corner of an admissible frame of `k` slabs, whose decreasing sequences of `k` regular
levels form one set that contains the box of the slabs, and on it let the integrand of the
chord diagram `D` for `L ε` be integrable and equal to the sum, over the words with the diagram
`D`, of the signed integrands of the picture of the corner. Then the alternating sum over the
corners of the coefficients of `D` in the Kontsevich integrals is `1` if `D` is the diagram of
the word of the crossings of the slabs, and `0` otherwise. -/
theorem IsAdmissible.sum_coefficient (hF : F.IsAdmissible)
    {L : (Fin k → Bool) →
      Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {Λ : Set (Fin k → ℝ)} (hΛm : MeasurableSet Λ) (hΛ : Λ ⊆ {τ | StrictAnti τ})
    (hbox : {τ : Fin k → ℝ | ∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j))} ⊆ Λ)
    (hlev : ∀ ε, integral.levels (L ε) k = Λ) {D : OnCircles 1}
    (hint : ∀ ε, IntegrableOn (integral.integrand (L ε) k D) Λ)
    (hsum : ∀ ε, ∀ τ ∈ Λ, integral.integrand (L ε) k D τ =
      ∑ w : Fin k → Fin F.c × Fin F.c,
        if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D then
          (wordSign F.up w : ℂ) * (F.pic ε).wordIntegrand w τ
        else 0) :
    ∑ ε : Fin k → Bool, (-1 : ℂ) ^ Cube.numFalse ε * integral.coefficient (L ε) k D =
      if wordDiagram F.up F.word = D then 1 else 0 := by
  classical
  set c : ℂ := ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ k with hc
  set G : (Fin k → Fin F.c × Fin F.c) → (Fin k → ℝ) → ℂ := fun w τ =>
    ∑ ε : Fin k → Bool, (-1 : ℂ) ^ Cube.numFalse ε * (F.pic ε).wordIntegrand w τ with hG
  have h1 : ∀ ε : Fin k → Bool, (-1 : ℂ) ^ Cube.numFalse ε * integral.coefficient (L ε) k D =
      c * ∫ τ in Λ, (-1 : ℂ) ^ Cube.numFalse ε * integral.integrand (L ε) k D τ := by
    intro ε
    rw [integral.coefficient_eq, hlev ε, integral_const_mul]
    ring
  have h2 : ∀ τ ∈ Λ, (∑ ε : Fin k → Bool,
      (-1 : ℂ) ^ Cube.numFalse ε * integral.integrand (L ε) k D τ) =
      ∑ w : Fin k → Fin F.c × Fin F.c,
        if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D then
          (wordSign F.up w : ℂ) * G w τ
        else 0 := by
    intro τ hτ
    simp only [hsum _ τ hτ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D
    · simp only [if_pos hw, hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ε _ => by ring
    · simp only [if_neg hw, mul_zero, Finset.sum_const_zero]
  have h3 : ∀ w : Fin k → Fin F.c × Fin F.c, IntegrableOn (fun τ =>
      if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D then
        (wordSign F.up w : ℂ) * G w τ
      else 0) Λ := by
    intro w
    by_cases hw : (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D
    · simp only [if_pos hw]
      exact (hF.integrableOn_sum_wordIntegrand w hΛm hΛ).const_mul _
    · simp only [if_neg hw]
      exact integrable_zero _ _ _
  have h4 : ∀ w : Fin k → Fin F.c × Fin F.c, (∫ τ in Λ,
      if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D then
        (wordSign F.up w : ℂ) * G w τ
      else 0) =
      if w = F.word then
        if wordDiagram F.up F.word = D then (2 * Real.pi * Complex.I) ^ k else 0
      else 0 := by
    intro w
    by_cases hw : (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D
    · simp only [if_pos hw]
      rw [integral_const_mul, hF.integral_sum_wordIntegrand hw.1 hΛm hΛ hbox]
      by_cases hww : w = F.word
      · rw [if_pos hww, if_pos hww, ← hww, if_pos hw.2, mul_comm, mul_assoc, ← Int.cast_mul,
          wordSign_mul_self, Int.cast_one, mul_one]
      · rw [if_neg hww, if_neg hww, mul_zero]
    · simp only [if_neg hw, integral_zero]
      by_cases hww : w = F.word
      · rw [if_pos hww, if_neg]
        intro hD
        exact hw ⟨fun j => hww ▸ hF.word_lt j, hww ▸ hD⟩
      · rw [if_neg hww]
  simp only [h1]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun ε _ => (hint ε).const_mul _,
    setIntegral_congr_fun hΛm h2, integral_finsetSum _ fun w _ => h3 w,
    Finset.sum_congr rfl fun w _ => h4 w, Finset.sum_ite_eq' Finset.univ F.word,
    if_pos (Finset.mem_univ _)]
  split_ifs
  · rw [hc, ← mul_pow, inv_mul_cancel₀ (by
      simp [Real.pi_ne_zero, Complex.I_ne_zero] :
        (2 * (Real.pi : ℂ) * Complex.I) ≠ 0), one_pow]
  · rw [mul_zero]

/-- **The alternating sum of the parts of degree `k`.**  Let `L ε` be knots, one for each corner
of an admissible frame of `k` slabs, with convergent Kontsevich integrals, whose decreasing
sequences of `k` regular levels form one set that contains the box of the slabs, and on it let
the integrand of every chord diagram for `L ε` be the sum, over the words with that diagram, of
the signed integrands of the picture of the corner. Then the alternating sum over the corners of
the parts of degree `k` of the Kontsevich integrals of the knots is the class of the chord
diagram of the word of the crossings of the slabs. -/
theorem IsAdmissible.sum_integral_term (hF : F.IsAdmissible)
    {L : (Fin k → Bool) →
      Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {Λ : Set (Fin k → ℝ)} (hΛm : MeasurableSet Λ) (hΛ : Λ ⊆ {τ | StrictAnti τ})
    (hbox : {τ : Fin k → ℝ | ∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j))} ⊆ Λ)
    (hlev : ∀ ε, integral.levels (L ε) k = Λ) (hconv : ∀ ε, integral.IsConvergent (L ε))
    (hsum : ∀ (ε : Fin k → Bool) (D : OnCircles 1), ∀ τ ∈ Λ, integral.integrand (L ε) k D τ =
      ∑ w : Fin k → Fin F.c × Fin F.c,
        if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram F.up w = D then
          (wordSign F.up w : ℂ) * (F.pic ε).wordIntegrand w τ
        else 0) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse ε • integral.term (L ε) k =
      ReducedSpace.of ℂ (wordDiagram F.up F.word) := by
  classical
  have hterm : ∀ ε, integral.term (L ε) k = ∑ D ∈ (OnCircles.finite_order 1 k).toFinset,
      integral.coefficient (L ε) k D • ReducedSpace.of ℂ D := fun ε =>
    finsum_mem_eq_finite_toFinset_sum _ _
  have hmem : wordDiagram F.up F.word ∈ (OnCircles.finite_order 1 k).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact order_ofEndpoints _
  have key : ∀ D : OnCircles 1, (∑ ε : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse ε •
      integral.coefficient (L ε) k D • ReducedSpace.of ℂ D) =
      if wordDiagram F.up F.word = D then ReducedSpace.of ℂ D else 0 := by
    intro D
    by_cases hD : D.HasIsolatedChord
    · simp [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD]
    · have h2 : ∀ ε : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse ε •
          integral.coefficient (L ε) k D • ReducedSpace.of ℂ D =
            ((-1 : ℂ) ^ Cube.numFalse ε * integral.coefficient (L ε) k D) •
              ReducedSpace.of ℂ D := by
        intro ε
        rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
        push_cast
        rfl
      simp only [h2]
      rw [← Finset.sum_smul, hF.sum_coefficient hΛm hΛ hbox hlev
        (fun ε => hlev ε ▸ hconv ε k D hD) fun ε => hsum ε D]
      split_ifs
      · rw [one_smul]
      · rw [zero_smul]
  simp only [hterm, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun D _ => key D,
    Finset.sum_ite_eq (OnCircles.finite_order 1 k).toFinset (wordDiagram F.up F.word),
    if_pos hmem]

end SlabFrame

end Invariance

end Kontsevich

end
