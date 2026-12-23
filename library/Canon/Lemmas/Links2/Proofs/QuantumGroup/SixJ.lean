/-
The coefficients of the Turaev–Viro state sums in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.QuantumSixJ
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah
import Canon.TuraevViro.Coefficient

/-!
# Trihedral and tetrahedral coefficients

The coefficients of Kauffman and Lins that a Turaev–Viro state sum attaches to a face and to a
tetrahedron are defined over a field at a unit `q` (`Canon.thetaCoefficient`,
`Canon.tetrahedralCoefficient`), and officially over a field at the Kauffman variable `A` with
`q = A ^ 2` (`TuraevViro.theta`, `TuraevViro.tet`) and over `ℂ` at `q`
(`QuantumGroup.trihedralCoefficient`, `QuantumGroup.tetrahedralCoefficient`).  The values agree
for all colours, admissible or not.

## Main statements

* `thetaCoefficient_eq`, `tetrahedralCoefficient_sq_eq`: over every field, at `q = A ^ 2`.
* `thetaCoefficient_complex_eq`, `tetrahedralCoefficient_eq`: over `ℂ`, at every unit `q`.
-/

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup

/-- The largest of four natural numbers, as a supremum and as nested maxima. -/
private theorem sup_univ_four (g : Fin 4 → ℕ) :
    Finset.univ.sup g = max (max (g 0) (g 1)) (max (g 2) (g 3)) := by
  refine le_antisymm (Finset.sup_le fun a _ => by fin_cases a <;> simp) ?_
  simp only [max_le_iff]
  exact ⟨⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩,
    Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩

/-- The least of three natural numbers, as an infimum and as nested minima. -/
private theorem inf'_univ_three (g : Fin 3 → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (min (g 0) (g 1)) (g 2) := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun a _ => by fin_cases a <;> simp)
  simp only [le_min_iff]
  exact ⟨⟨Finset.inf'_le _ (Finset.mem_univ _), Finset.inf'_le _ (Finset.mem_univ _)⟩,
    Finset.inf'_le _ (Finset.mem_univ _)⟩

section Field

variable {K : Type*} [Field K]

/-- The trihedral coefficient `θ(i, j, k)` at a unit `q` that is a square `A ^ 2` is the official
trihedral coefficient of the same colours at the Kauffman variable `A`. -/
theorem thetaCoefficient_eq (A : Kˣ) (i j k : ℕ) :
    Canon.thetaCoefficient (A ^ 2) i j k = TuraevViro.theta A i j k := by
  simp only [Canon.thetaCoefficient, TuraevViro.theta, otherQFactorial_eq, mul_assoc]

/-- The tetrahedral coefficient of six colours at a unit `q` that is a square `A ^ 2` is the
official tetrahedral coefficient of the same colours at the Kauffman variable `A`. -/
theorem tetrahedralCoefficient_sq_eq (A : Kˣ) (i j k l m n : ℕ) :
    Canon.tetrahedralCoefficient (A ^ 2) i j k l m n = TuraevViro.tet A i j k l m n := by
  simp only [Canon.tetrahedralCoefficient, Canon.quantumSixJ, TuraevViro.tet, otherQFactorial_eq,
    sup_univ_four, inf'_univ_three]
  rw [Finset.prod_comm]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Canon.faceSums, Canon.quadSums, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_assoc]

end Field

/-- Over `ℂ` the trihedral coefficient `θ(i, j, k)` at a unit `q` is the official trihedral
coefficient `QuantumGroup.trihedralCoefficient` at `q`, for all colours. -/
theorem thetaCoefficient_complex_eq (q : ℂˣ) (i j k : ℕ) :
    Canon.thetaCoefficient q i j k = trihedralCoefficient q i j k := by
  have h : ∀ r, Canon.qFactorial q r = balancedFactorial q r := otherQFactorial_eq q
  simp only [Canon.thetaCoefficient, trihedralCoefficient, h]
  congr 2
  ring

/-- Over `ℂ` the tetrahedral coefficient of six colours at a unit `q` is the official tetrahedral
coefficient `QuantumGroup.tetrahedralCoefficient` at `q`, for all colours. -/
theorem tetrahedralCoefficient_eq (q : ℂˣ) (i j k l m n : ℕ) :
    Canon.tetrahedralCoefficient q i j k l m n =
      _root_.QuantumGroup.tetrahedralCoefficient q i j k l m n := by
  have h : ∀ r, Canon.qFactorial q r = balancedFactorial q r := otherQFactorial_eq q
  simp only [Canon.tetrahedralCoefficient, Canon.quantumSixJ,
    _root_.QuantumGroup.tetrahedralCoefficient, sixJSymbol, racahSum, h, sup_univ_four,
    inf'_univ_three, min_assoc]
  rw [Finset.prod_comm]
  rfl

end Published2.Links.QuantumGroup
