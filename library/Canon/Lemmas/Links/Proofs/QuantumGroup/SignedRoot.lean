import Canon.Lemmas.Links.Proofs.QuantumGroup.RootDatum
import Canon.RepresentationTheory.Categorification.KLR.Diagram

/-!
# The root of a letter with a sign

A letter `± i` of the sequences that label products of generators `E_i` and `F_i` is a pair
`(i, ± 1)` for `Matrix.RootDatum.signedRoot` and a signed index for `Canon.RootDatum.signedRoot`.
The root `± α_i` of the letter is the same.

## Main results

* `Published.Links.RootDatum.signedRoot_ofMatrix`: the root of a letter, for every root datum of
  the matrix of a Cartan datum.
* `Published.Links.RootDatum.signedRoot_equiv_symm`: the same from the other side.
* `Published.Links.RootDatum.seqWeight_ofMatrix`: the weight of a sequence of letters.
-/

noncomputable section

namespace Published.Links.RootDatum

open Module

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (C : QuantumGroup.CartanDatum I)

/-- A letter `(i, ± 1)` as a signed index: `(i, 1)` is `pos i` and `(i, -1)` is `neg i`. -/
def letter : I × ℤˣ ≃ Canon.SignedIndex I := (Equiv.prodComm I ℤˣ).trans QuantumGroup.signedLetter

/-- The letter of `E_i`. -/
@[simp]
theorem letter_one (i : I) : letter (i, 1) = .pos i := rfl

/-- The letter of `F_i`. -/
@[simp]
theorem letter_neg_one (i : I) : letter (i, -1) = .neg i := rfl

/-- The root of a letter with a sign `Canon.RootDatum.signedRoot` is `Matrix.RootDatum.signedRoot`,
for every root datum of the matrix of a Cartan datum and every letter. -/
@[simp]
theorem signedRoot_ofMatrix (D : C.cartan.RootDatum X Y) (s : I × ℤˣ) :
    (ofMatrix C D).signedRoot (letter s) = D.signedRoot s :=
  C.signedRoot_signedLetter D.simpleRoot (fun i => (D.pairing (D.simpleCoroot i)).toAddMonoidHom)
    D.pairing_simpleCoroot_simpleRoot s.swap

/-- The root of a letter with a sign `Canon.RootDatum.signedRoot` is `Matrix.RootDatum.signedRoot`,
for every root datum `Canon.RootDatum` with distinct simple roots and distinct simple coroots on a
lattice and every identification of a second lattice with the dual of the first. -/
theorem signedRoot_equiv_symm [Free ℤ X] [Module.Finite ℤ X]
    (p : {R : Canon.RootDatum C.toOther X // R.root.Injective ∧ R.coroot.Injective} ×
      (Y ≃ₗ[ℤ] Dual ℤ X)) (s : Canon.SignedIndex I) :
    ((equiv C).symm p).signedRoot (letter.symm s) = p.1.1.signedRoot s := by
  rw [← signedRoot_ofMatrix, Equiv.apply_symm_apply]
  exact congrArg (fun r => r.1.1.signedRoot s) ((equiv C).apply_symm_apply p)

/-- The weight of a sequence of letters with signs `Canon.RootDatum.seqWeight` is
`Matrix.RootDatum.wordWeight`. -/
theorem seqWeight_ofMatrix (D : C.cartan.RootDatum X Y) (w : List (I × ℤˣ)) :
    (ofMatrix C D).seqWeight (w.map letter) = D.wordWeight w := by
  simp [Canon.RootDatum.seqWeight, Matrix.RootDatum.wordWeight, Function.comp_def]

end Published.Links.RootDatum
