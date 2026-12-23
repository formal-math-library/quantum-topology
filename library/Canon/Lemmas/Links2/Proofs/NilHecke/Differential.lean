import Canon.Lemmas.NilHecke.SmallPlus.Data
import Canon.Published2.NilHecke.PDGAlgebra
import Canon.Published2.NilHecke.PolynomialDifferential

/-!
# The differentials of the nilHecke algebra and of the polynomials: the two versions

The proofs know the differential `NilHecke.dotSquareD` of the nilHecke algebra as the only one with
its values on dots and crossings; it is the member `∂_1` of the official family `∂_a`.  On the
polynomials both sides write down the same formulas.

## Main results

* `dotSquareD_eq_differential`: the differential of the proofs is `∂_1`.
* `dotSquareAlg_eq_pdgAlgebra`: so the p-DG algebra of the proofs is the official one for `a = 1`.
* `strandAlg_eq_pdgAlgebra_iff`: the nilHecke algebra with any differential is the official p-DG
  algebra for `a` exactly if this differential is `∂_a`.
* `strandAlg_eq_pdgAlgebra`: under the assumptions of the proofs on dots and crossings, `a = 1`.
* `squareDerivation_eq_squareDerivation`, `balancedD_eq_balancedDifferential`,
  `balancedGrading_eq_balancedGrading`: the differentials and the degrees of the polynomials agree.
-/

open MvPolynomial NilHecke

namespace Published2.Links.NilHecke

universe u

variable (k : Type u) [Field k]

section Algebra

variable (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)

/-- The proofs' derivation of the nilHecke algebra that squares the dots is the official `∂_1`. -/
theorem dotSquareD_eq_differential :
    dotSquareD k p n = Published2.NilHecke.differential (1 : k) := by
  refine Published2.NilHecke.eq_differential 1 (dotSquareAlg k p n).isPDGAlgebra.leibniz
    dotSquareD_dot fun j => ?_
  rw [dotSquareD_crossing', map_one, sub_self, zero_smul, add_zero, one_add_one_eq_two,
    ← Nat.cast_ofNat (R := k), Nat.cast_smul_eq_nsmul]

/-- The proofs' p-DG algebra on `n` strands is the official one for the residue `1`. -/
theorem dotSquareAlg_eq_pdgAlgebra : dotSquareAlg k p n = Published2.NilHecke.pdgAlgebra k n 1 := by
  have h : dotSquareD k p n = Published2.NilHecke.differential ((1 : ZMod p).cast : k) := by
    rw [ZMod.cast_one', dotSquareD_eq_differential]
  simp only [Published2.NilHecke.pdgAlgebra, ← h]

variable {k p} {m : ℕ} {D : StrandAlgebra k (m + 1) →ₗ[k] StrandAlgebra k (m + 1)}
  (hD : PDG.IsPDGAlgebra p 2 (strandGrading k (m + 1)) D)

/-- The nilHecke algebra with a differential `D`, as the proofs bundle it, is the official p-DG
algebra for the residue `a` exactly if `D` is the derivation `∂_a`. -/
theorem strandAlg_eq_pdgAlgebra_iff (a : ZMod p) :
    strandAlg hD = Published2.NilHecke.pdgAlgebra k (m + 1) a ↔
      D = Published2.NilHecke.differential (a.cast : k) := by
  constructor
  · intro h
    simpa [Published2.NilHecke.pdgAlgebra] using h
  · rintro rfl
    rfl

/-- Under the assumptions that the proofs make on the values of `D` this is the case for `a = 1`. -/
theorem strandAlg_eq_pdgAlgebra (hx : ∀ i, D (dot k i) = dot k i ^ 2)
    (hu : ∀ j, D (crossing k j) =
      -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j)) :
    strandAlg hD = Published2.NilHecke.pdgAlgebra k (m + 1) 1 := by
  rw [← dotSquareAlg_eq_pdgAlgebra]
  obtain rfl : D = dotSquareD k p (m + 1) :=
    linearMap_leibniz_ext (adjoin_range_dot_union_range_crossing k (m + 1)) hD.leibniz
      (dotSquareAlg k p (m + 1)).isPDGAlgebra.leibniz <| by
        rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · rw [hx, dotSquareD_dot]
        · rw [hu, dotSquareD_crossing]
  rfl

end Algebra

section Polynomial

/-- Both derivations of the polynomials in `m + 1` variables that square the variables agree. -/
theorem squareDerivation_eq_squareDerivation (m : ℕ) :
    squareDerivation (k := k) m = Published2.NilHecke.squareDerivation k (Fin (m + 1)) :=
  rfl

/-- The differentials of the balanced polynomial module agree. -/
theorem balancedD_eq_balancedDifferential (n : ℕ) :
    balancedD k n = Published2.NilHecke.balancedDifferential k n := by
  simp only [balancedD, Published2.NilHecke.balancedDifferential,
    Published2.NilHecke.twistedDifferential, smul_eq_C_mul]
  rfl

/-- The degrees of the balanced polynomial module agree. -/
theorem balancedGrading_eq_balancedGrading (n : ℕ) :
    balancedGrading k n = Published2.NilHecke.balancedGrading k n :=
  rfl

end Polynomial

end Published2.Links.NilHecke
