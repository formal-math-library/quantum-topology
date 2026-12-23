import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Mathlib.Data.Matrix.Composition

/-!
# The Fox Jacobian at a representation

The proofs read the Fox derivatives of a family of words of a free group at a representation `ρ`
by square matrices over a commutative ring, as a matrix of blocks.  The official Fox derivatives
lie in the group ring of the free group, and the official Alexander matrix of a presentation in the
group ring of the abelianised presented group.  The block of the proofs' Jacobian at a word and a
generator is the value at the official derivative of the ring homomorphism that extends `ρ`.  Hence
the Jacobian of the relators of a presentation, at a representation of the abelianised presented
group, is the image of the official Alexander matrix; and the official Alexander matrix is the
Jacobian of the relators at the tautological representation of rank one.

## Main results

* `Published2.Links.Alexander.foxJacobian_eq`: the Jacobian from the official Fox derivatives, for
  all representations and words.
* `Published2.Links.Alexander.foxJacobian_comp_eq`: the Jacobian from the official Alexander matrix.
* `Published2.Links.Alexander.matrix_apply_eq_foxJacobian`: the official Alexander matrix from the
  Jacobian.
-/

open Matrix Gauge.SplittingTorsion

namespace Published2.Links.Alexander

variable {ι κ n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R]

/-- The block of the generator `i` in the row of Fox derivatives of a word `w` at `ρ` is the value
of `ρ`, extended to the group ring, at the official Fox derivative of `w` with respect to `i`. -/
theorem fox_submatrix (ρ : FreeGroup ι →* Matrix n n R) (w : FreeGroup ι) (i : ι) :
    (fox ρ w).submatrix id (Prod.mk i) = MonoidAlgebra.lift ℤ (Matrix n n R) (FreeGroup ι) ρ
      (FreeGroup.foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup ι) w)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [-MonoidAlgebra.of_apply, FreeGroup.foxDerivative_one]
  | of j =>
    rw [fox_of, FreeGroup.foxDerivative_of_of]
    ext a b
    by_cases h : j = i
    · subst h
      simp [Matrix.one_apply, eq_comm]
    · simp [h, Ne.symm h]
  | inv_of j ih =>
    rw [fox_inv, FreeGroup.foxDerivative_of_inv, map_neg, map_mul, ← ih, MonoidAlgebra.lift_of]
    rfl
  | mul x y hx hy =>
    rw [fox_mul, FreeGroup.foxDerivative_of_mul, map_add, map_mul, ← hx, ← hy,
      MonoidAlgebra.lift_of]
    rfl

/-- **The Fox Jacobian agrees with the official Fox derivatives**: at every representation `ρ` and
for every family of words, the block of the word `w k` and the generator `i` is the value of `ρ`,
extended to the group ring, at the official derivative of `w k` with respect to `i`. -/
theorem foxJacobian_eq (ρ : FreeGroup ι →* Matrix n n R) (w : κ → FreeGroup ι) :
    foxJacobian ρ w = Matrix.comp κ ι n n R
      (Matrix.of fun k i => MonoidAlgebra.lift ℤ (Matrix n n R) (FreeGroup ι) ρ
        (FreeGroup.foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup ι) (w k)))) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  exact congrFun₂ (fox_submatrix ρ (w k) i) a b

/-- **The Fox Jacobian agrees with the official Alexander matrix**: at a representation `σ` of the
abelianised group presented by the relators `r`, the Jacobian of the relators is the image of the
official Alexander matrix under `σ`, extended to the group ring. -/
theorem foxJacobian_comp_eq (r : κ → FreeGroup ι)
    (σ : Abelianization (PresentedGroup (Set.range r)) →* Matrix n n R) :
    foxJacobian (σ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) r =
      Matrix.comp κ ι n n R
        ((_root_.Alexander.matrix r).map (MonoidAlgebra.lift ℤ (Matrix n n R) _ σ)) := by
  rw [foxJacobian_eq]
  refine congrArg _ (Matrix.ext fun k i => ?_)
  refine DFunLike.congr_fun (?_ : MonoidAlgebra.lift ℤ (Matrix n n R) (FreeGroup ι) _ =
    (MonoidAlgebra.lift ℤ (Matrix n n R) _ σ).comp (MonoidAlgebra.mapDomainAlgHom ℤ ℤ _)) _
  ext w : 2
  simp

/-- **The official Alexander matrix is a Fox Jacobian**: the entries of the official Alexander
matrix are those of the Jacobian of the relators at the representation of rank one over the group
ring of the abelianised presented group that sends each generator to its class. -/
theorem matrix_apply_eq_foxJacobian (r : κ → FreeGroup ι) (k : κ) (i : ι) (a b : Unit) :
    _root_.Alexander.matrix r k i =
      foxJacobian (((Matrix.scalar Unit).toMonoidHom.comp (MonoidAlgebra.of ℤ _)).comp
        (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) r (k, a) (i, b) := by
  have h : MonoidAlgebra.lift ℤ (Matrix Unit Unit _) _ ((Matrix.scalar Unit).toMonoidHom.comp
      (MonoidAlgebra.of ℤ (Abelianization (PresentedGroup (Set.range r))))) =
      Matrix.scalarAlgHom Unit ℤ := by
    ext g : 2
    simp
  refine Eq.trans ?_ (congrFun₂ (foxJacobian_comp_eq r _) (k, a) (i, b)).symm
  refine Eq.trans ?_ (congrFun₂ (DFunLike.congr_fun h (_root_.Alexander.matrix r k i)) a b).symm
  simp

end Published2.Links.Alexander
