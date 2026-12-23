import Canon.Lemmas.Links.Proofs.QuantumGroup.PBWMonomial
import Canon.Lemmas.Links.Proofs.QuantumGroup.PlusMinus
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallBasis

/-!
# The PBW monomials of the restricted quantum group

`QuantumGroup.RestrictedUq.posMonomial` and `QuantumGroup.RestrictedUq.negMonomial` are monomials of
the two parts of the restricted quantum group of the root lattice at a unit `ζ` of a field.  They
are the values at `q = ζ` of `x⁺` and `x⁻` for the official PBW monomials `x` of Lusztig's algebra
`f`.

## Main results

* `Published.Links.RestrictedPBWMonomial.posMonomial_eq`: the monomials of the positive part.
* `Published.Links.RestrictedPBWMonomial.negMonomial_eq`: the monomials of the negative part.
-/

namespace Published.Links.RestrictedPBWMonomial

open _root_.QuantumGroup PBWMonomial

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {k : Type*} [Field k] (ζ : kˣ) {w : List I} (hw : C.IsLongestWord w) (c : Fin w.length → ℕ)

/-- **The positive part.**  Let `x` be the official PBW monomial of the opposite word with the
opposite exponents.  Then `x⁺` is an element `y` of the integral form of the quantum group, and the
monomial `QuantumGroup.RestrictedUq.posMonomial` is the value of `y` at `q = ζ`. -/
theorem posMonomial_eq : ∃ y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
    y.1 = Published.QuantumGroup.plusHom (.inl rfl) (RootDatum.rootLattice C)
      (Published.QuantumGroup.pbwMonomial hC (isLongestWord_oppositeWord hw).1
        (oppositeExponents hw c)) ∧
      RestrictedUq.posMonomial hC ζ hw c =
        RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ y :=
  ⟨_, (congrArg (Uq.posFormMap hC) (PBWMonomial.pbwMonomial hw hC c)).trans
    (DFunLike.congr_fun (PlusMinus.posFormMap_eq_plusHom hC) _), rfl⟩

/-- **The negative part.**  Let `x` be the official PBW monomial of the opposite word with the
opposite exponents.  Then `x⁻` is an element `y` of the integral form of the quantum group, and the
monomial `QuantumGroup.RestrictedUq.negMonomial` is the value of `y` at `q = ζ`. -/
theorem negMonomial_eq : ∃ y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
    y.1 = Published.QuantumGroup.minusHom (.inl rfl) (RootDatum.rootLattice C)
      (Published.QuantumGroup.pbwMonomial hC (isLongestWord_oppositeWord hw).1
        (oppositeExponents hw c)) ∧
      RestrictedUq.negMonomial hC ζ hw c =
        RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ y :=
  ⟨_, (congrArg (Uq.negFormMap hC) (PBWMonomial.pbwMonomial hw hC c)).trans
    (DFunLike.congr_fun (PlusMinus.negFormMap_eq_minusHom hC) _), rfl⟩

end Published.Links.RestrictedPBWMonomial
