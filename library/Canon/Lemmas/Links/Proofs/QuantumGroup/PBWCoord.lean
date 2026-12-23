import Canon.Lemmas.Links.Proofs.QuantumGroup.PBWMonomial
import Canon.Lemmas.QuantumGroup.SmallFrobenius.WeightFunctional
import Canon.Published.QuantumGroup.PBWBasis

/-!
# Coefficients in the PBW basis

The PBW monomials of a longest word are orthogonal for Lusztig's bilinear form on the algebra `f`.
The functional `QuantumGroup.Uq.pbwCoord` pairs an element of `f` with a monomial and divides by the
norm of the monomial. It gives the coefficient of the monomial in the basis
`Published.QuantumGroup.pbwBasis`, which has these monomials for the opposite word.

## Main results

* `Published.Links.PBWCoord.pbwCoord_eq`: the functional is the coefficient.
-/

namespace Published.Links.PBWCoord

open _root_.QuantumGroup PBWMonomial

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **Coefficients in the PBW basis.** For every longest word and all exponents, the functional
`QuantumGroup.Uq.pbwCoord` on Lusztig's algebra `f` is the coefficient of the member with the
opposite exponents of the basis `Published.QuantumGroup.pbwBasis` for the opposite word. -/
theorem pbwCoord_eq (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (c : Fin w.length → ℕ) :
    Uq.pbwCoord hC hw c =
      (Published.QuantumGroup.pbwBasis hC (isLongestWord_oppositeWord hw)).coord
        (oppositeExponents hw c) := by
  refine (Published.QuantumGroup.pbwBasis hC (isLongestWord_oppositeWord hw)).ext fun c' => ?_
  obtain ⟨c', rfl⟩ := (oppositeExponents hw).surjective c'
  have h : Published.QuantumGroup.pbwBasis hC (isLongestWord_oppositeWord hw)
      (oppositeExponents hw c') = LusztigAlgebraB.pbwMonomial hC hw c' := by
    rw [PBWMonomial.pbwMonomial, Published.QuantumGroup.pbwBasis, Module.Basis.mk_apply]
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, h,
    Uq.pbwCoord_pbwMonomial]
  simp only [(oppositeExponents hw).injective.eq_iff]

end Published.Links.PBWCoord
