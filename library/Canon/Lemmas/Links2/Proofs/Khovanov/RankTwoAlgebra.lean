/-
The rank two Frobenius algebras by their structure constants and as quadratic algebras.
-/
import Canon.Khovanov.RankTwo
import Canon.Other.Proofs.LinkHomology.Khovanov.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Module

/-!
# The rank two Frobenius algebras and their structure constants

The proofs about Khovanov homology give the rank two Frobenius algebra with parameters `h` and `t`
by structure constants on the labels `1` and `x` of a circle.  Officially it is the quadratic
algebra `R[X]/(X² - hX - t)` with the counit `KhovanovB.rankTwoCounit` and the comultiplication
`KhovanovB.rankTwoComul`.  The labels index a basis of this algebra, and in this basis its unit,
product, coproduct and counit have the constants of the proofs, for all `h` and `t` in every
commutative ring.

## Main results

* `Published2.Links.Khovanov.labelBasis`: the basis of the algebra that the labels index.
* `Published2.Links.Khovanov.eq_rankTwoCounit_iff`: the two counits agree.
* `Published2.Links.Khovanov.labelBasis_mul`, `Published2.Links.Khovanov.sum_frobeniusUnit`,
  `Published2.Links.Khovanov.rankTwoComul_labelBasis`: so do products, units and coproducts.
-/

open scoped TensorProduct QuadraticAlgebra
open Canon.LinkHomology KhovanovB

namespace Published2.Links.Khovanov

variable {R : Type*} [CommRing R] (h t : R)

/-- The two labels in the order `1`, `x`. -/
def labelIndex : Fin 2 ≃ KhovanovLabel where
  toFun := ![.one, .x]
  invFun l := if l = .one then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv l := by cases l <;> rfl

/-- The basis of the rank two algebra that the labels index: `1` for the label `1`, the generator
`X` for the label `x`. -/
noncomputable def labelBasis : Module.Basis KhovanovLabel R (QuadraticAlgebra R t h) :=
  (QuadraticAlgebra.basis t h).reindex labelIndex

/-- The label `1` stands for the unit. -/
@[simp]
theorem labelBasis_one : labelBasis h t .one = 1 := by
  refine ((QuadraticAlgebra.basis t h).reindex_apply labelIndex _).trans ?_
  refine (QuadraticAlgebra.basis t h).repr.injective ?_
  ext i
  fin_cases i <;> simp [labelIndex, QuadraticAlgebra.basis_repr_apply]

/-- The label `x` stands for the generator. -/
@[simp]
theorem labelBasis_x : labelBasis h t .x = ω := by
  refine ((QuadraticAlgebra.basis t h).reindex_apply labelIndex _).trans ?_
  refine (QuadraticAlgebra.basis t h).repr.injective ?_
  ext i
  fin_cases i <;> simp [labelIndex, QuadraticAlgebra.basis_repr_apply]

/-- A sum over the labels has two terms. -/
theorem sum_label {M : Type*} [AddCommMonoid M] (f : KhovanovLabel → M) :
    ∑ l, f l = f .one + f .x :=
  (labelIndex.sum_comp f).symm.trans (Fin.sum_univ_two _)

/-- On the labels the counit of the rank two algebra has the values that the proofs give it, for
all parameters. -/
theorem rankTwoCounit_labelBasis (l : KhovanovLabel) :
    rankTwoCounit h t (labelBasis h t l) = frobeniusCounit l := by
  cases l
  · rw [labelBasis_one]; rfl
  · rw [labelBasis_x]; rfl

/-- **The counits agree.**  For all parameters the official counit `KhovanovB.rankTwoCounit` is the
linear form whose values on the labels are those of `Canon.LinkHomology.frobeniusCounit`. -/
theorem eq_rankTwoCounit_iff (f : QuadraticAlgebra R t h →ₗ[R] R) :
    f = rankTwoCounit h t ↔ ∀ l, f (labelBasis h t l) = frobeniusCounit l :=
  ⟨fun hf l => hf ▸ rankTwoCounit_labelBasis h t l, fun hf =>
    (labelBasis h t).ext fun l => (hf l).trans (rankTwoCounit_labelBasis h t l).symm⟩

/-- The units agree. -/
theorem sum_frobeniusUnit :
    ∑ l, (frobeniusUnit l : R) • labelBasis h t l = (1 : QuadraticAlgebra R t h) := by
  simp [sum_label, frobeniusUnit]

/-- The products agree: those of two labels have the coefficients
`Canon.LinkHomology.frobeniusMul`. -/
theorem labelBasis_mul (a b : KhovanovLabel) :
    labelBasis h t a * labelBasis h t b = ∑ c, frobeniusMul h t a b c • labelBasis h t c := by
  rw [sum_label]
  cases a <;> cases b <;> simp [frobeniusMul, QuadraticAlgebra.omega_mul_omega_eq_add]

/-- The coproducts agree: that of a label has the coefficients
`Canon.LinkHomology.frobeniusComul`. -/
theorem rankTwoComul_labelBasis (a : KhovanovLabel) :
    rankTwoComul h t (labelBasis h t a) =
      ∑ b, ∑ c, frobeniusComul h t a b c • (labelBasis h t b ⊗ₜ[R] labelBasis h t c) := by
  simp only [sum_label]
  cases a <;> simp [frobeniusComul, rankTwoComul] <;> module

/-- The coefficients `Canon.LinkHomology.frobeniusComul` are the coordinates of the official
coproducts in the basis of the tensors of two labels. -/
theorem frobeniusComul_eq_repr (a b c : KhovanovLabel) :
    frobeniusComul h t a b c = ((labelBasis h t).tensorProduct (labelBasis h t)).repr
      (rankTwoComul h t (labelBasis h t a)) (b, c) := by
  rw [rankTwoComul_labelBasis]
  simp [← Module.Basis.tensorProduct_apply, Finsupp.single_apply, sum_label]
  cases b <;> cases c <;> simp

end Published2.Links.Khovanov
