import Canon.Lemmas.Homology.PageMap
import Canon.Published.SpectralSequence.PageMap

/-!
# Maps between the terms of spectral sequences, defined twice

A chain map that respects the filtrations induces a map between the terms `E_r^p` of the spectral
sequences of two filtered complexes.  `FilteredComplex.pageMap` defines it for three consecutive
terms in one universe, and `Published.SpectralSequence.pageMap` without this restriction.  The two
maps are equal wherever the first is defined.

## Main results

* `Published.Links.PageMap.pageMap_eq`: the two maps are equal.
-/

universe u v w

namespace Published.Links.PageMap

variable {R : Type u} [Ring R] {A B C : Type v} {A' B' C' : Type w}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {dIn' : A' →ₗ[R] B'} {dOut' : B' →ₗ[R] C'}
  {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
  {FA' : ℤ → Submodule R A'} {FB' : ℤ → Submodule R B'} {FC' : ℤ → Submodule R C'}
  {fA : A →ₗ[R] A'} {fB : B →ₗ[R] B'} {fC : C →ₗ[R] C'}

/-- **The induced map on the terms of a spectral sequence** is the same in
`FilteredComplex.pageMap` and in `Published.SpectralSequence.pageMap`. -/
theorem pageMap_eq (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hA : ∀ p, FA p ≤ (FA' p).comap fA) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC) (r p : ℤ) :
    FilteredComplex.pageMap dIn dOut dIn' dOut' FA FB FC FA' FB' FC' fA fB fC
        hIn hOut hA hB hC r p =
      Published.SpectralSequence.pageMap hIn hOut hA hB hC r p :=
  rfl

end Published.Links.PageMap
