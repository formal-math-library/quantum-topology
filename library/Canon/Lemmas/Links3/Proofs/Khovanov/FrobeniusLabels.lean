import Canon.Khovanov.GradedFrobeniusAlgebra
import Canon.Khovanov.RankTwoFrobenius
import Canon.Other.Proofs.LinkHomology.Khovanov.Algebra
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# The labels `1` and `x` and Khovanov's Frobenius algebras

Some proofs describe the Frobenius algebras of Khovanov homology by structure constants on the two
labels `Canon.LinkHomology.KhovanovLabel`. The labels are the standard homogeneous basis of the
official graded algebra `V` of a circle, and the structure constants are the coordinates of the
product and of the unit of the official rank two Frobenius algebra with parameters `h` and `t`.
-/

universe u

open Canon.LinkHomology KhovanovB
open scoped DualNumber QuadraticAlgebra

namespace Published3.Links.Khovanov

/-- The labels `1` and `x` as the numbers `0` and `1`. -/
def labelEquivFin : KhovanovLabel ≃ Fin 2 where
  toFun l := if l = .one then 0 else 1
  invFun i := if i = 0 then .one else .x
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- **The labels.** Over every field the labels `1` and `x` are the basis `1`, `ε` of the official
graded Frobenius algebra `V = k[ε]` of a circle, and the piece of `V` in the degree of a label is
the line that the basis vector spans. -/
theorem khovanovLabel_agreement (k : Type u) [Field k] :
    ∃ b : Module.Basis KhovanovLabel k (gradedFrobeniusAlgebra k).1,
      b .one = 1 ∧ b .x = (ε : k[ε]) ∧
        ∀ l, (gradedFrobeniusAlgebra k).2.1 l.degree = Submodule.span k {b l} := by
  have h1 : (Module.Basis.finTwoProd k).reindex labelEquivFin.symm .one = (1 : k[ε]) := by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.finTwoProd_zero k
  have hx : (Module.Basis.finTwoProd k).reindex labelEquivFin.symm .x = (ε : k[ε]) := by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.finTwoProd_one k
  refine ⟨(Module.Basis.finTwoProd k).reindex labelEquivFin.symm, h1, hx, fun l => ?_⟩
  change degreePiece k 1 (-1) l.degree = Submodule.span k
    {((Module.Basis.finTwoProd k).reindex labelEquivFin.symm l : k[ε])}
  cases l
  · rw [h1]
    exact if_pos rfl
  · rw [hx]
    exact (if_neg (by decide)).trans (if_pos rfl)

noncomputable section

variable {R : Type u} [CommRing R] (h t : R)

/-- The basis `1`, `X` of the official rank two Frobenius algebra, indexed by the labels. -/
def rankTwoBasis : Module.Basis KhovanovLabel R (rankTwoFrobenius h t) :=
  (QuadraticAlgebra.basis t h).reindex labelEquivFin.symm

/-- The coordinates of an element `r + s X` are `r` and `s`. -/
theorem rankTwoBasis_repr (z : QuadraticAlgebra R t h) (c : KhovanovLabel) :
    (rankTwoBasis h t).repr z c = if c = .one then z.re else z.im := by
  cases c <;> rfl

/-- The label `1` is the unit. -/
theorem rankTwoBasis_one : rankTwoBasis h t .one = 1 :=
  (rankTwoBasis h t).repr.injective (Finsupp.ext fun c => by
    rw [Module.Basis.repr_self]
    refine Eq.trans ?_ (rankTwoBasis_repr h t 1 c).symm
    cases c <;> simp)

/-- The label `x` is the generator `X`. -/
theorem rankTwoBasis_x : rankTwoBasis h t .x = (ω : QuadraticAlgebra R t h) :=
  (rankTwoBasis h t).repr.injective (Finsupp.ext fun c => by
    rw [Module.Basis.repr_self]
    refine Eq.trans ?_ (rankTwoBasis_repr h t ω c).symm
    cases c <;> simp)

/-- **The multiplication.** The structure constants of the product are the coordinates of the
products of basis vectors of the official rank two Frobenius algebra. -/
theorem frobeniusMul_agreement (a b c : KhovanovLabel) :
    (rankTwoBasis h t).repr (rankTwoBasis h t a * rankTwoBasis h t b) c =
      frobeniusMul h t a b c := by
  have key : ∀ (x y : QuadraticAlgebra R t h), rankTwoBasis h t a = x → rankTwoBasis h t b = y →
      (rankTwoBasis h t).repr (rankTwoBasis h t a * rankTwoBasis h t b) c =
        if c = .one then (x * y).re else (x * y).im := by
    rintro x y hx hy
    rw [hx, hy]
    exact rankTwoBasis_repr h t (x * y) c
  cases a <;> cases b
  · rw [key 1 1 (rankTwoBasis_one h t) (rankTwoBasis_one h t)]
    cases c <;> simp [frobeniusMul]
  · rw [key 1 ω (rankTwoBasis_one h t) (rankTwoBasis_x h t)]
    cases c <;> simp [frobeniusMul]
  · rw [key ω 1 (rankTwoBasis_x h t) (rankTwoBasis_one h t)]
    cases c <;> simp [frobeniusMul]
  · rw [key ω ω (rankTwoBasis_x h t) (rankTwoBasis_x h t)]
    cases c <;> simp [frobeniusMul]

/-- **The unit.** The coordinates of the unit are those of the unit of the official rank two
Frobenius algebra. -/
theorem frobeniusUnit_agreement (c : KhovanovLabel) :
    (rankTwoBasis h t).repr 1 c = frobeniusUnit c := by
  cases c <;> rfl

end

end Published3.Links.Khovanov
