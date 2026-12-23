import Canon.KazhdanWenzl.ParityTwist
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ParityTwist

/-!
# Twists along a parity

The braided categorification that the proofs on the classification of Tuba and Wenzl twist along a
parity has as its braided linear monoidal category the official twist of that of the given one.

## Main results

* `Published2.Links.KazhdanWenzl.parityTwist_eq_parityTwist`
-/

open CategoryTheory TensorCat

namespace Published2.Links.KazhdanWenzl

universe w' w v u

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}

/-- The braided linear monoidal category of a braided categorification, as the tuple of its type of
objects and its structures. -/
def braidedCategory (𝒞 : TubaWenzl.BraidedCategorification.{w', w, v, u} k B) :
    (D : Type u) × (_ : Category.{v} D) × (_ : Preadditive D) × (_ : Linear k D) ×
      (_ : MonoidalCategory D) × BraidedCategory D :=
  ⟨𝒞.C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- For every braided categorification, every parity `γ` on it and every scalar `ξ` with
`ξ ^ 4 = 1`, the twist of the proofs has as its braided linear monoidal category the official twist
along `γ` by `ξ`: the same objects and morphisms, with the same addition, scalars, tensor product,
associativity isomorphisms and braiding. -/
theorem parityTwist_eq_parityTwist (𝒞 : TubaWenzl.BraidedCategorification.{w', w, v, u} k B)
    (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C) (ξ : kˣ) (hξ : ξ ^ 4 = 1) :
    braidedCategory (𝒞.parityTwist γ ξ hξ) = TubaWenzl.ParityTwist γ ξ hξ :=
  rfl

end Published2.Links.KazhdanWenzl
