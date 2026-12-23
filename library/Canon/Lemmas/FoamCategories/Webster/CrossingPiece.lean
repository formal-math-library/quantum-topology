import Canon.FoamCategories.Webster.Crossing

/-!
# The degree of a crossing of red strands

The degree of a diagram with one crossing of red strands is a rational number with denominator the
determinant of the Cartan matrix. For every multiple `D` of the determinant the bimodule of the
crossing is graded by the integers, in units of `1 / D`. Here the two gradings are compared.

## Main results

* `FoamCat.Webster.crossingDegree_eq_mul`: the degree in units of `1 / D` is `D` times the degree.
* `FoamCat.Webster.crossingPiece_eq_braidingPiece_div`: the pieces of the two gradings agree.
-/

universe u v

open KLR KLR.WStendhalDiagram QuantumGroup FurtherTheory.Webster

namespace FoamCat.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  (hD : C.index ∣ D) {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1)) {ν : Multiset I}

include hD

/-- **The degree in units of `1 / D`**, for a multiple `D` of the determinant of the Cartan matrix,
is `D` times the rational degree. -/
theorem crossingDegree_eq_mul {s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν}
    {t : StendhalTriple lam ν} (x : WStendhalDiagram lam (crossingPerm i) s t) :
    (crossingDegree C D lam i x : ℚ) = D * diagramDegree C lam x := by
  have hpair (a b : Fin l) : (redPair C D lam a b : ℚ) = D * redPairing C lam a b := by
    rw [redPair, redPairing, Int.cast_div (hD.mul_right _)
      (Int.cast_ne_zero.2 fun h => NeZero.ne D (by simpa [h] using hD)), Int.cast_mul,
      Int.cast_natCast, mul_div_assoc]
  induction x using Quot.ind with
  | mk x =>
    suffices h : ∀ (y : List (Piece lam ν)) (σ : Equiv.Perm (Fin l)),
        ((stackDegree (scaledDatum C D) (redPair C D lam) σ y : ℤ) : ℚ) =
          D * stackDegree C (redPairing C lam) σ y from h x.1 1
    intro y
    induction y with
    | nil => simp [stackDegree]
    | cons p y ih =>
      intro σ
      rw [stackDegree, stackDegree, Int.cast_add, ih, mul_add]
      congr 1
      rcases p with (p | p | p | p) | p <;>
        simp [Piece.degree, hpair, CartanDatum.pairing, scaledDatum, redBlackDegree, mul_assoc] <;>
        split_ifs <;> simp

/-- **The graded pieces of the bimodule of a crossing.** For a multiple `D` of the determinant of
the Cartan matrix the piece of degree `z` in units of `1 / D` is the span of the diagrams of the
rational degree `z / D`. -/
theorem crossingPiece_eq_braidingPiece_div {k : Type v} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) (z : ℤ) :
    crossingPiece C D Q lam i ν z = braidingPiece C Q lam (crossingPerm i) ν (z / D) := by
  have h (x : WStendhalModule.Index lam (crossingPerm i) ν) :
      crossingDegree C D lam i x.2.2 = z ↔ diagramDegree C lam x.2.2 = z / D := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne D)), mul_comm, ← crossingDegree_eq_mul hD,
      Int.cast_inj]
  simp only [crossingPiece, braidingPiece, BraidingBimodule.degreePiece, h]

end FoamCat.Webster
