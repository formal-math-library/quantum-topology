import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Jacobi.OfChordClosure
import Canon.Lemmas.Jacobi.Cabling.ChordBridge
import Canon.Lemmas.Jacobi.Wheeling.WheelsCabling

/-!
# The closure of a series on one strand that satisfies the cabling identity

Let `y` be a formal sum of chord diagrams on one strand, with first term `1`, whose closure
satisfies the cabling identity of Bar-Natan, Le and Thurston for every number `n ≥ 1` of strands:
the closure along a cycle of the `n`-fold cable of `y # exp (t / 2n)` is the closure of
`y # exp (n t / 2)`, where `t` is the chord with both ends on the strand. Then the closure of `y`,
read as a series of closed Jacobi diagrams, is the symmetrization `χ (Ω)` of the wheels element.
This is the step of the proof of the Wheels formula that takes place in spaces of diagrams: the
inverse of the zigzag of an associator satisfies the identity, and the closure of the inverse of
the zigzag of the Knizhnik–Zamolodchikov associator is the Kontsevich integral of the unknot.

## Main statements

* `Jacobi.ofCompletedChordSpace_circleClosure_eq`: the closure of a series that satisfies the
  cabling identity is `χ (Ω)`.
-/

noncomputable section

namespace StrandChord

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- The terms of the product of a series with the exponential of a multiple of one chord. -/
theorem component_mul_exp_smul_ofDiagram_chord (i j : ι) (c : ℚ) (y : CompletedChordAlgebra R ι)
    (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d
        (y * GradedCompletion.exp (algebraMap ℚ R c • ofDiagram R (Diagram.chord i j))) =
      ∑ p ∈ Finset.antidiagonal d, algebraMap ℚ R (c ^ p.2 * (p.2.factorial : ℚ)⁻¹) •
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 y *
          ChordAlgebra.of R ι (Diagram.chord i j) ^ p.2) := by
  have hmem : algebraMap ℚ R c • ChordAlgebra.of R ι (Diagram.chord i j) ∈
      ChordAlgebra.degreePart R ι 1 := by
    refine Submodule.smul_mem _ _ ?_
    have h := ChordAlgebra.of_mem_degreePart R ι (Diagram.chord i j)
    rwa [Diagram.degree_chord] at h
  have hx : algebraMap ℚ R c • ofDiagram R (Diagram.chord i j) =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R ι) 1
        ⟨algebraMap ℚ R c • ChordAlgebra.of R ι (Diagram.chord i j), hmem⟩ := by
    refine GradedCompletion.ext fun e => ?_
    unfold ofDiagram
    rw [map_smul, GradedCompletion.component_ofHomogeneous,
      GradedCompletion.component_ofHomogeneous]
    simp only [Diagram.degree_chord]
    split_ifs
    · rfl
    · rw [smul_zero]
  rw [GradedCompletion.component_mul, hx]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GradedCompletion.component_exp_ofHomogeneous_one]
  change _ * (_ • (algebraMap ℚ R c • ChordAlgebra.of R ι (Diagram.chord i j)) ^ p.2) = _
  rw [smul_pow, mul_smul_comm, mul_smul_comm, smul_smul, ← map_pow, ← map_mul, mul_comm]

end CompletedChordAlgebra

end StrandChord

namespace Jacobi

open StrandChord CompletedChordAlgebra ChordDiagram TangleSpace

variable (k : Type*) [Field k] [CharZero k]

/-- The closure of a power of the chord on one strand is a power of the closed diagram with one
chord. -/
theorem ofChordSpace_closure_mul_chord_pow (a : ChordAlgebra k (Fin 1)) (s : ℕ) :
    ofChordSpace k (ChordAlgebra.closure k [0]
        (a * ChordAlgebra.of k (Fin 1) (StrandChord.Diagram.chord 0 0) ^ s)) =
      ofChordSpace k (ChordAlgebra.closure k [0] a) *
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of k _ SmallDiagram.strut) ^ s := by
  induction s with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, ofChordSpace_closure_mul, ih, ofChordSpace_closure_chord,
      pow_succ, mul_assoc]

/-- The closure of the terms of the product of a series on one strand with the exponential of a
multiple of the chord, read as closed Jacobi diagrams. -/
theorem ofChordSpace_closure_component_mul_exp (c : ℚ) (y : CompletedChordAlgebra k (Fin 1))
    (d : ℕ) :
    ofChordSpace k (ChordAlgebra.closure k [0]
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin 1)) d
          (y * GradedCompletion.exp
            (algebraMap ℚ k c • ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))))) =
      ∑ p ∈ Finset.antidiagonal d, algebraMap ℚ k (c ^ p.2 * (p.2.factorial : ℚ)⁻¹) •
        (ofChordSpace k (ChordAlgebra.closure k [0]
            (GradedCompletion.component (ChordAlgebra.degreePart k (Fin 1)) p.1 y)) *
          symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (of k _ SmallDiagram.strut) ^ p.2) := by
  rw [component_mul_exp_smul_ofDiagram_chord, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, ofChordSpace_closure_mul_chord_pow]

/-- **The closure of a series that satisfies the cabling identity.** Let `y` be a formal sum of
chord diagrams on one strand with `y₀ = 1` such that, for every `n ≥ 1` and in every degree, the
closure along a cycle of the `n`-fold cable of `y # exp (t / 2n)` is the closure of
`y # exp (n t / 2)`, where `t` is the chord with both ends on the strand. Then the closure of
`y`, read as a series of closed Jacobi diagrams, is the symmetrization of the wheels element. -/
theorem ofCompletedChordSpace_circleClosure_eq [Invertible (2 : k)]
    (y : CompletedChordAlgebra k (Fin 1))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart k (Fin 1)) 0 y = 1)
    (hy : ∀ m d : ℕ, ChordAlgebra.closurePerm k (finRotate (m + 1)) 0
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin (m + 1))) d
          (pull k (fun _ : Fin (m + 1) => some (0 : Fin 1))
            (y * GradedCompletion.exp
              (algebraMap ℚ k (2 * (m + 1 : ℚ))⁻¹ •
                ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))))) =
      ChordAlgebra.closure k [0]
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin 1)) d
          (y * GradedCompletion.exp
            (algebraMap ℚ k ((m + 1 : ℚ) / 2) •
              ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))))) :
    ofCompletedChordSpace k (circleClosure k y) = completedSymmetrization k (wheelsElement k) := by
  obtain rfl : ‹Invertible (2 : k)› = (invertibleTwo : Invertible (2 : k)) :=
    Subsingleton.elim _ _
  refine GradedCompletion.ext fun d => ?_
  have hL : GradedCompletion.component (degreePart k fun _ : Unit => SiteKind.circle) d
      (ofCompletedChordSpace k (circleClosure k y)) =
        ofChordSpace k (ChordAlgebra.closure k [0]
          (GradedCompletion.component (ChordAlgebra.degreePart k (Fin 1)) d y)) := by
    rw [← circleClosure_apply]
    change PowerSeries.coeff d (PowerSeries.mk fun d =>
      ofChordSpace k (circleClosure k y d : ChordDiagram.Space k 1)) = _
    rw [PowerSeries.coeff_mk]
  rw [hL, completedSymmetrization, GradedCompletion.component_mapL]
  refine eq_symmetrizationAt_component_wheelsElement_of_cabling k
    (fun e => ofChordSpace k (ChordAlgebra.closure k [0]
      (GradedCompletion.component (ChordAlgebra.degreePart k (Fin 1)) e y)))
    (fun e => ?_) ?_ (fun m e => ?_) d
  · refine ofChordSpace_mem_degreePart k e _ ?_
    rw [← circleClosure_apply]
    exact (circleClosure k y e).2
  · simp only [h0, ofChordSpace_closure_one]
  · have h := congrArg (ofChordSpace k) (hy m e)
    rw [ofChordSpace_closurePerm_pull, ofChordSpace_closure_component_mul_exp,
      ofChordSpace_closure_component_mul_exp] at h
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun p _ => ?_))
      (h.trans (Finset.sum_congr rfl fun p _ => ?_))
    · congr 1
      simp only [map_mul, map_pow, map_inv₀, map_add, map_natCast, map_one, map_ofNat]
    · congr 1
      simp only [map_mul, map_pow, map_inv₀, map_add, map_natCast, map_one, map_ofNat,
        map_div₀]

end Jacobi
