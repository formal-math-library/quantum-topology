/-
Braid words of the connected sums of figure-eight knots.
-/
import Canon.Lemmas.Braid.BlockSumCycles
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.ColoredJones.BlockSum
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# Connected sums of figure-eight knots as closed braids

The connected sum of `p` figure-eight knots is the closure of a braid word on `2 p + 1` strands,
the block sum of `p` copies of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`.  Its exponent sum is `0`, so that the
knot has the framing `0`.

## Main definitions

* `FurtherProofs.FigureEight.sumWord`: the word.

## Main results

* `FurtherProofs.FigureEight.subsingleton_component_sumWord`: its closure is a knot.
* `FurtherProofs.FigureEight.linkingMatrix_sumWord`: the framing is `0`.
* `FurtherProofs.FigureEight.framed_sumWord`: its coloured Jones polynomials.
-/

namespace FurtherProofs.FigureEight

open ColoredJones ReshetikhinTuraev LaurentPolynomial

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, whose closure is the figure-eight knot. -/
def knotWord : List (Fin (3 - 1) × Bool) := [(0, true), (1, false), (0, true), (1, false)]

/-- A braid word on `2 p + 1` strands whose closure is the connected sum of `p` figure-eight
knots. -/
def sumWord : (p : ℕ) → List (Fin (2 * p + 1 - 1) × Bool)
  | 0 => []
  | p + 1 => Braid.blockSum (m := 2 * p) (n := 2) (sumWord p) knotWord

theorem sumWord_succ (p : ℕ) :
    sumWord (p + 1) = Braid.blockSum (m := 2 * p) (n := 2) (sumWord p) knotWord :=
  rfl

/-- The exponent sum of the word is `0`. -/
theorem wordExponent_sumWord (p : ℕ) : wordExponent (sumWord p) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [sumWord_succ]
    refine (wordExponent_blockSum (m := 2 * p) (n := 2) _ _).trans ?_
    rw [ih]
    decide

/-- The permutation of the word has one cycle. -/
theorem numCycles_sumWord (p : ℕ) :
    Braid.ClosedBraid.numCycles (Braid.strandPerm (sumWord p)) = 1 := by
  induction p with
  | zero => decide
  | succ p ih =>
    have h := Braid.numCycles_strandPerm_blockSum (m := 2 * p) (n := 2) (sumWord p) knotWord
    have h1 : Braid.ClosedBraid.numCycles (Braid.strandPerm knotWord) = 1 := by decide
    rw [ih] at h
    have h2 := h.trans (congrArg (1 + ·) h1)
    exact Nat.succ_injective h2

/-- The closure of the word is a knot. -/
theorem subsingleton_component_sumWord (p : ℕ) : Subsingleton (Component (sumWord p)) := by
  have h := Braid.ClosedBraid.card_quotient_sameCycle_eq
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin (Braid.strandPerm (sumWord p)))
  rw [numCycles_sumWord] at h
  exact (Nat.card_eq_one_iff_unique.1 h).1

/-- The signed number of all crossings of a word, each counted for both orders of its strands, is
twice the exponent sum. -/
theorem sum_crossing {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∑ a, ∑ b, crossing w a b = 2 * wordExponent w := by
  suffices H : ∀ (w : List (Fin (n - 1) × Bool)) (σ : Equiv.Perm (Fin n)),
      ∑ a, ∑ b, crossingAux w σ a b = 2 * wordExponent w from H w 1
  intro w
  induction w with
  | nil => intro σ; simp [crossingAux, wordExponent]
  | cons l w ih =>
    intro σ
    have h0 : σ ⟨l.1.val, by omega⟩ ≠ σ ⟨l.1.val + 1, by omega⟩ := fun h => by
      simpa [Fin.ext_iff] using σ.injective h
    have h1 : ∀ e : ℤ, ∑ a, ∑ b, (if (a = σ ⟨l.1.val, by omega⟩ ∧ b = σ ⟨l.1.val + 1, by omega⟩) ∨
        (a = σ ⟨l.1.val + 1, by omega⟩ ∧ b = σ ⟨l.1.val, by omega⟩) then e else 0) = 2 * e := by
      intro e
      generalize σ ⟨l.1.val, by omega⟩ = x at *
      generalize σ ⟨l.1.val + 1, by omega⟩ = y at *
      have h2 : ∀ a b : Fin n, (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then e else 0) =
          (if a = x then if b = y then e else 0 else 0) +
            if a = y then if b = x then e else 0 else 0 := by
        intro a b
        by_cases ha : a = x
        · subst ha
          simp [h0]
        · simp [ha, ite_and]
      simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    simp only [crossingAux, Finset.sum_add_distrib]
    rw [h1, ih]
    obtain ⟨i, e⟩ := l
    cases e <;> simp [wordExponent] <;> ring

/-- The framing of the closure is `0`. -/
theorem linkingMatrix_sumWord (p : ℕ) : linkingMatrix (sumWord p) = 0 := by
  have := subsingleton_component_sumWord p
  ext c d
  unfold linkingMatrix
  simp only [Subsingleton.elim _ c, and_self, if_true]
  rw [sum_crossing, wordExponent_sumWord]
  rfl

/-- The linking matrix of the closure has no positive and no negative eigenvalue. -/
theorem inertia_sumWord (p : ℕ) :
    ((linkingMatrix (sumWord p)).map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      ((linkingMatrix (sumWord p)).map (Int.cast : ℤ → ℝ)).negInertia = 0 := by
  have h : (linkingMatrix (sumWord p)).map (Int.cast : ℤ → ℝ) = 0 := by
    rw [linkingMatrix_sumWord]
    ext
    simp
  rw [h, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly_zero]
  simp [Multiset.filter_eq_nil]

/-- The coloured Jones polynomials of the connected sum, with the framing `0`. -/
theorem framed_sumWord (N p : ℕ) :
    framed N (2 * p + 1) (sumWord p) = QuantumGroup.qInt v N * normalized N 3 knotWord ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [framed_eq_T_mul_unnormalized, unnormalized_zero]
    simp [QuantumGroup.qInt]
  have h : ∀ p, normalized N (2 * p + 1) (sumWord p) = normalized N 3 knotWord ^ p := by
    intro p
    induction p with
    | zero => rw [pow_zero]; exact normalized_one_nil N hN
    | succ p ih =>
      rw [sumWord_succ, pow_succ, ← ih]
      exact normalized_blockSum (m := 2 * p) (n := 2) N _ _
  rw [framed_eq_T_mul_unnormalized, wordExponent_sumWord, mul_zero, neg_zero, T_zero, one_mul,
    unnormalized_succ, h]

end FurtherProofs.FigureEight
