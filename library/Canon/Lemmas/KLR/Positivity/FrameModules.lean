import Canon.Lemmas.KLR.Positivity.Frame
import Canon.Lemmas.RingTheory.Graded.PositiveUpToShift

/-!
# Endomorphisms of graded modules by degree

* `GradedPieces.homogeneousEnd`: the endomorphisms of a degree, multiplied from left to right.
-/

universe u v w

namespace GradedPieces

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {M : Type w}
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] [SMulCommClass A k M]

/-- The endomorphisms that raise the degree by `n`, in the opposite of the algebra of all
endomorphisms, so that `x * y` is `x` followed by `y`. -/
def homogeneousEnd (ℳ : ℤ → Submodule k M) (n : ℤ) : Submodule k (Module.End A M)ᵐᵒᵖ where
  carrier := {f | ∀ p, ∀ m ∈ ℳ p, f.unop m ∈ ℳ (p + n)}
  zero_mem' p _ _ := (ℳ (p + n)).zero_mem
  add_mem' hf hg p m hm := (ℳ (p + n)).add_mem (hf p m hm) (hg p m hm)
  smul_mem' r _ hf p m hm := (ℳ (p + n)).smul_mem r (hf p m hm)

end GradedPieces
