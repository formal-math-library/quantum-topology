import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Coaction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.FrobeniusKernel
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.Distribution

/-!
# The group algebras of the Frobenius kernels acting on rows of variables

The functionals on the coordinate algebra and its matrix of entries are a matrix coaction.  Along
the inclusions of the levels the actions agree.  On level one the functional of a matrix is a
point derivation that takes the matrix as values on the entries.

## Main definitions

* `GarsideBaxter.FiniteGeneration.GeneralLinear.coaction`: the matrix coaction.

## Main statements

* `GarsideBaxter.FiniteGeneration.GeneralLinear.act_inclusion`: the action along an inclusion.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.functional_envelopingToDistribution_entry`: the
  values of a matrix on the entries.
-/

noncomputable section

universe u

open MvPolynomial Coalgebra WithConv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration.GeneralLinear

variable (k : Type u) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
  [CharP k p]

/-- **The matrix coaction of a level**: the functionals and the matrix of entries. -/
def coaction (r : ℕ) : MatrixCoaction k (Distribution k ι p r) (Coordinate k ι p r) ι where
  functional := AlgHom.id k _
  matrix := Coordinate.entry k ι p r
  comul_matrix := Coordinate.comul_entry
  counit_matrix := Coordinate.counit_entry

variable {k ι p} (U : Type*) [Fintype U] [DecidableEq U]

/-- The action along an inclusion of levels is the action. -/
theorem act_inclusion {s r : ℕ} (h : s ≤ r) (x : Distribution k ι p s) :
    (coaction k ι p r).act U (Distribution.inclusion k ι p h x) =
      (coaction k ι p s).act U x :=
  (coaction k ι p r).act_of_hom U (coaction k ι p s)
    (Distribution.inclusion k ι p h : Distribution k ι p s →ₐ[k] Distribution k ι p r)
    (Coordinate.restrict k ι p h : Coordinate k ι p r →ₐ[k] Coordinate k ι p s)
    (Matrix.ext fun i j => Coordinate.restrict_entry h i j) (fun _ _ => rfl) x

/-- The functional of a matrix on an entry is its entry. -/
theorem functional_envelopingToDistribution_entry (A : Matrix ι ι k) (i j : ι) :
    (coaction k ι p 1).functional
        (envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k A))
        ((coaction k ι p 1).matrix i j) = A i j := by
  show envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k A)
    (Coordinate.entry k ι p 1 i j) = A i j
  rw [envelopingToDistribution_apply, coordRep_ι, coordDerivation_entry, map_sum]
  simp [Coordinate.counit_entry, Matrix.one_apply]

/-- The functional of a matrix is a point derivation at the counit. -/
theorem functional_envelopingToDistribution_mul (A : Matrix ι ι k) (a b : Coordinate k ι p 1) :
    (coaction k ι p 1).functional
        (envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k A)) (a * b) =
      (coaction k ι p 1).functional
          (envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k A)) a *
          counit (R := k) b +
        counit (R := k) a *
          (coaction k ι p 1).functional
            (envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k A)) b := by
  set h := envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k A) with hh
  show h (a * b) = h a * counit (R := k) b + counit (R := k) a * h b
  simp only [hh, envelopingToDistribution_apply, coordRep_ι, Derivation.leibniz, smul_eq_mul,
    map_add, Bialgebra.counit_mul]
  ring

end GarsideBaxter.FiniteGeneration.GeneralLinear

end
