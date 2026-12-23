/-
The monomials of two words in the quantized coordinate ring of the special linear group.
-/
import Canon.Lemmas.KazhdanWenzl.WordComodule

/-!
# The monomials of two words in `O_q(SL_n)`

The proofs about the word comodules of the official Hopf algebra `QuantumGroup.OqSL` use a monomial
`x_{IJ}` for two words `I` and `J` of the same length.  It is the product of the official generators
`QuantumGroup.OqSL.x (I a) (J a)`, in the order of the letters.

## Main results

* `Published3.Links.WordMonomial.mono_eq_prod`: the monomial as a product of official generators.
* `Published3.Links.WordMonomial.mono_unique`: it is the only function of two words of the same
  length that is `1` at the empty words and multiplies by a generator with each letter.
-/

namespace Published3.Links.WordMonomial

open QuantumGroup

universe u

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- **The monomial of two words is a product of official generators** of `O_q(SL_n)`, one for each
position, in the order of the positions. -/
theorem mono_eq_prod {m : ℕ} (I J : Fin m → Fin n) :
    OqSL.mono q n I J =
      (List.ofFn fun a => (OqSL.x (I a) (J a) : (OqSL k q n).1)).prod :=
  OqSL.mono_eq_prod q n I J

/-- The monomials are determined by the value `1` at the empty words and by the multiplication by a
generator for a letter put in front of each word. -/
theorem mono_unique (f : ∀ m : ℕ, (Fin m → Fin n) → (Fin m → Fin n) → (OqSL k q n).1)
    (h0 : ∀ I J, f 0 I J = 1)
    (h : ∀ m i j I J, f (m + 1) (Fin.cons i I) (Fin.cons j J) = OqSL.x i j * f m I J) {m : ℕ}
    (I J : Fin m → Fin n) : f m I J = OqSL.mono q n I J := by
  induction m with
  | zero => rw [h0, OqSL.mono_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail I, ← Fin.cons_self_tail J, h, ih, OqSL.mono_cons]

end Published3.Links.WordMonomial
