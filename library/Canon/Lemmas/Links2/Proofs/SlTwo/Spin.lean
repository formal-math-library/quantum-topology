import Canon.Lemmas.LieSuper.SlTwoTrace.Representation
import Canon.Lemmas.Links2.Proofs.SlTwo.Trace
import Canon.Published2.SlTwo.SpinMatrix

/-!
# Representations of `sl(2)` by spin matrices

The spin matrices of the proofs are the official matrices of `su(2)`, and the representation that
the proofs build from them is the direct sum of official irreducible representations, in the bases
of monomials.

## Main results

* `Published2.Links.SlTwo.spinMatrix_eq`
* `Published2.Links.SlTwo.spinRep_eq`
-/

open LieAlgebra.SpecialLinear

namespace Published2.Links.SlTwo

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The spin matrices** of the proofs are the official matrices of `su(2)` in its irreducible
representations, for every size and each of the three indices, in the basis of monomials. -/
theorem spinMatrix_eq (n : ℕ) (a : Fin 3) : SlTwoTrace.spinMatrix (n + 1) a =
    SlTwo.binomials ℂ n * SlTwo.suTwoMatrix n a * (SlTwo.binomials ℂ n)⁻¹ := by
  have hI : Complex.I / 2 * Complex.I = -(1 / 2) := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I, neg_div]
  rw [SlTwo.suTwoMatrix, ← map_smul, ← rep_eq_irreducible]
  fin_cases a <;> simp [SlTwoTrace.spinMatrix, SU2Rep.pauliMatrix, hI]

/-- The spin matrices of size two are the Pauli matrices times `i / 2`. -/
theorem spinMatrix_two (a : Fin 3) :
    SlTwoTrace.spinMatrix 2 a = (Complex.I / 2) • SU2Rep.pauliMatrix a := by
  have hI : Complex.I / 2 * Complex.I = -2⁻¹ := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I, neg_div, one_div]
  ext i k
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [SlTwoTrace.spinMatrix, SlTwoTrace.rep, SlTwoTrace.weight, SU2Rep.pauliMatrix, hI]
  ring

variable {J : Type*} [Fintype J] [DecidableEq J] (n : J → ℕ)

/-- **The representations by spin matrices agree**: the representation of the proofs for a family of
positive dimensions is the direct sum of the official irreducible representations of these
dimensions, in the bases of monomials. -/
theorem spinRep_eq (A : sl (Fin 2) ℂ) :
    SlTwoTrace.spinRep (fun j => n j + 1) A = Matrix.toLin' (Matrix.blockDiagonal' fun j =>
      SlTwo.binomials ℂ (n j) * SlTwo.irreducible (n j) A * (SlTwo.binomials ℂ (n j))⁻¹) := by
  let φ : sl (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ ((Σ j, Fin (n j + 1)) → ℂ) :=
    { toFun := fun A => Matrix.toLin' (Matrix.blockDiagonal' fun j =>
        SlTwo.binomials ℂ (n j) * SlTwo.irreducible (n j) A * (SlTwo.binomials ℂ (n j))⁻¹)
      map_add' := fun A B => by
        simp only [map_add, mul_add, add_mul]
        rw [← map_add, ← Matrix.blockDiagonal'_add]
        rfl
      map_smul' := fun r A => by
        simp only [map_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
        rw [← map_smul, ← Matrix.blockDiagonal'_smul]
        rfl }
  refine LinearMap.congr_fun (f := (SlTwoTrace.spinRep fun j => n j + 1).toLinearMap) (g := φ)
    (SlTwoTrace.killingBasis.ext fun a => ?_) A
  refine (SlTwoTrace.spinRep_killingBasis _ a).trans ?_
  refine congrArg (fun M => Matrix.toLin' (Matrix.blockDiagonal' M)) (funext fun j => ?_)
  rw [SlTwoTrace.killingBasis_apply, spinMatrix_eq, SlTwo.suTwoMatrix, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← map_smul, ← map_smul]
  refine congrArg (fun B => SlTwo.binomials ℂ (n j) * SlTwo.irreducible (n j) B *
    (SlTwo.binomials ℂ (n j))⁻¹) (Subtype.ext ?_)
  change _ = SlTwoTrace.killingScale • SlTwoTrace.spinMatrix 2 a
  rw [spinMatrix_two]
  rfl

end Published2.Links.SlTwo
