/-
An algebraically slice knot with nonzero Rasmussen invariant.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Burau.ListDeterminant
import Canon.Lemmas.Knot.AlgebraicallySlice.Metabolic
import Canon.Lemmas.Lee.SliceBennequin

/-!
# An algebraically slice knot with nonzero Rasmussen invariant

The closed braid of the word
`σ₂ σ₃ σ₄ σ₃⁻¹ σ₄ σ₀ σ₁ σ₂ σ₁⁻¹ σ₀⁻¹ σ₁ σ₂ σ₃ σ₂⁻¹ σ₁⁻¹ σ₀ σ₁ σ₀⁻¹ σ₁ σ₂ σ₁⁻¹` on six strands
is a knot.  The determinant of `ρ̄ - 1` of its reduced Burau matrix is
`-t (1 + t + ⋯ + t⁵)`, so `1` is an Alexander polynomial of it, and every Seifert matrix of it
has a metaboliser (`Matrix.exists_metaboliser_of_laurent_det_eq_one`).  Its exponent sum is `7`,
so its Rasmussen invariant is at least `7 - 6 + 1 = 2`.

## Main results

* `Knot.alexander_algebraicallySliceWord`: the Alexander polynomial of the braid is a power
  of `t`.
* `Knot.exists_metabolic_rasmussenS_ne_zero`: some knot has a Seifert matrix with a metaboliser
  and a diagram with nonzero Rasmussen invariant.
-/

open scoped Manifold LaurentPolynomial Matrix
open LaurentPolynomial

namespace Knot

/-- A word on six strands whose closure is a knot with Alexander polynomial `1` and exponent
sum `7`. -/
def algebraicallySliceWord : List (Fin (6 - 1) × Bool) :=
  [(2, true), (3, true), (4, true), (3, false), (4, true), (0, true), (1, true), (2, true),
    (1, false), (0, false), (1, true), (2, true), (3, true), (2, false), (1, false), (0, true),
    (1, true), (0, false), (1, true), (2, true), (1, false)]

/-- The Alexander polynomial of the braid of `Knot.algebraicallySliceWord` is a power of `t`. -/
theorem alexander_algebraicallySliceWord : ∃ j : ℤ,
    Burau.alexander (Braid.BraidGroup.mk 6 (FreeGroup.mk algebraicallySliceWord)) = T j := by
  set β := Braid.BraidGroup.mk 6 (FreeGroup.mk algebraicallySliceWord) with hβ
  have hpow := Burau.pow_smul_sub_one_eq_of (T 1 : ℤ[T;T⁻¹]) (Burau.reducedBurau 6)
    (fun i => Burau.reducedBurau_σ_val i) algebraicallySliceWord
  have hc : algebraicallySliceWord.countP (fun a => !a.2) = 7 := rfl
  rw [hc] at hpow
  have hdet := congrArg Matrix.det hpow
  rw [Matrix.det_smul, Fintype.card_fin, Burau.det_of_polyAt,
    Burau.polyAt_eq_of_polyEqv _ _ (List.replicate 36 0 ++ [-1, -1, -1, -1, -1, -1])
      (by decide +kernel)] at hdet
  have hsum : (∑ j ∈ Finset.range 6, (T (j : ℤ) : ℤ[T;T⁻¹])) * Burau.alex Burau.tUnit 1 β =
      (∑ j ∈ Finset.range 6, (T (j : ℤ) : ℤ[T;T⁻¹])) * T 1 := by
    have h := Burau.sum_range_T_mul_alex (by norm_num : 0 < 6) β
    have hs : (∑ j ∈ Finset.range 6, (T (j : ℤ) : ℤ[T;T⁻¹])) = 1 + T 1 + T 1 ^ 2 + T 1 ^ 3 +
        T 1 ^ 4 + T 1 ^ 5 := by
      simp [Finset.sum_range_succ, T_pow]
    rw [← h, hs] at hdet
    simp only [List.replicate, List.cons_append, List.nil_append, Burau.polyAt, Int.cast_zero,
      Int.cast_neg, Int.cast_one] at hdet
    refine mul_left_cancel₀ (pow_ne_zero 35 (isUnit_T (1 : ℤ) (R := ℤ)).ne_zero) ?_
    rw [hs]
    linear_combination -hdet
  refine ⟨(((6 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum 6 β)) / 2 + 1,
    ?_⟩
  rw [Burau.alexander_eq, mul_left_cancel₀ (Burau.sum_range_T_ne_zero (by norm_num)) hsum,
    ← T_add]

/-- The closure of `Knot.algebraicallySliceWord` is a knot. -/
theorem exists_isClosedBraid_algebraicallySliceWord :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid algebraicallySliceWord L := by
  have hf : ∀ k : Fin 6, ∃! c : Fin 1,
      (Braid.strandPerm algebraicallySliceWord).SameCycle ((fun _ => 0) c) k := by
    intro k
    refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
    revert k
    decide +kernel
  exact ⟨_, Braid.ClosedBraid.isClosedBraid_closedBraid algebraicallySliceWord (fun _ => 0) hf⟩

/-- Every Seifert matrix of a closed braid of `Knot.algebraicallySliceWord` has a metaboliser: in
some basis all entries with two even indices vanish. -/
theorem exists_metaboliser_of_isClosedBraid_algebraicallySliceWord
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosedBraid algebraicallySliceWord L)
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (hS : IsSeifertMatrix L S) :
    Even r ∧ ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧
      ∀ i j : Fin r, Even (i : ℕ) → Even (j : ℕ) → (Pᵀ * S * P) i j = 0 := by
  obtain ⟨j, hj⟩ := alexander_algebraicallySliceWord
  have hA : Alexander.IsAlexanderPolynomial ↥L.toSphere.complement (1 : ℤ[T;T⁻¹]) :=
    (Alexander.isAlexanderPolynomial_iff_of_isClosure (Link.IsotopicB.refl _)
      ⟨algebraicallySliceWord, L, rfl, hL, Link.IsotopicB.refl _⟩ 1).2
      ⟨-j, Or.inl (by rw [hj, ← T_add, neg_add_cancel, T_zero])⟩
  have hN : Alexander.IsConwayNormalized (1 : ℤ[T;T⁻¹]) := ⟨map_one _, map_one _⟩
  have h := (Alexander.conwayNormalized_eq_det_of_isSeifertMatrix L.toSphere L
    (Link.IsotopicB.refl _) S hS).2 1 hA hN
  refine Matrix.exists_metaboliser_of_laurent_det_eq_one S ?_
  rw [← h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The closure diagram of `Knot.algebraicallySliceWord` has Rasmussen invariant at least two. -/
theorem two_le_rasmussenS_closureDiagram_algebraicallySliceWord
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosedBraid algebraicallySliceWord L) :
    2 ≤ KhovanovB.rasmussenS (Braid.closureDiagram algebraicallySliceWord)
      (Braid.closureOrientation algebraicallySliceWord) :=
  le_trans (by decide)
    (KhovanovB.exponent_sub_add_one_le_rasmussenS_closureDiagram algebraicallySliceWord
      hL.isDiagramOf.numComponents_eq)

/-- **An algebraically slice knot with nonzero Rasmussen invariant.**  Some knot of `ℝ³` has a
Seifert matrix with a metaboliser, and its image in the 3-sphere has a diagram with nonzero
Rasmussen invariant. -/
theorem exists_metabolic_rasmussenS_ne_zero :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (g : ℕ)
      (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (D : Diagram.PD) (o : D.Orientation),
      IsSeifertMatrix L S ∧
        (∃ M N : Submodule ℤ (Fin (2 * g) → ℤ), IsCompl M N ∧ Module.finrank ℤ M = g ∧
          ∀ x ∈ M, ∀ y ∈ M, x ⬝ᵥ S *ᵥ y = 0) ∧
        D.IsDiagramOfSphere o L.toSphere ∧ KhovanovB.rasmussenS D o ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_isClosedBraid_algebraicallySliceWord
  obtain ⟨r, S, hS⟩ := hL.exists_isSeifertMatrix_of_word (by norm_num : 0 < 6)
  obtain ⟨hr, P, hP, hPS⟩ := exists_metaboliser_of_isClosedBraid_algebraicallySliceWord hL S hS
  obtain ⟨g, rfl⟩ : ∃ g, r = 2 * g := ⟨r / 2, (Nat.two_mul_div_two_of_even hr).symm⟩
  have h := two_le_rasmussenS_closureDiagram_algebraicallySliceWord hL
  exact ⟨L, g, S, _, _, hS,
    Matrix.exists_isCompl_finrank_eq_of_even_block_eq_zero S P hP hPS,
    hL.isDiagramOf.toSphere, by omega⟩

end Knot
