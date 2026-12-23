/-
The translation of q-characters and the shift of the spectral parameter.
-/
import Canon.Lemmas.Links2.QCharacter.SpectralShift

/-!
# The shift of the spectral parameter

The translation in the proofs on Kirillov–Reshetikhin modules is the official shift of the spectral
parameter on the ring of q-characters.

## Main results

* `Published2.Links.QuantumAffine.translateRingHom_eq`
-/

open QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumAffine

/-- For every `t` the translation by `t` of the proofs, a ring endomorphism, is the official
automorphism of the ring of q-characters that sends `Y_{i,a}` to `Y_{i,a t}`. -/
theorem translateRingHom_eq {I : Type} [Fintype I] [DecidableEq I] (t : ℂˣ) :
    translateRingHom (I := I) t = QCharacter.spectralShift I t := by
  refine RingHom.ext fun P => ?_
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | single m n =>
    exact AddMonoidAlgebra.mapDomain_single.trans (QCharacter.spectralShift_single t m n).symm

end Published2.Links.QuantumAffine
