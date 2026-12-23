/-
The Hecke algebras on the first and on the last strands acting on the word comodules of
`O_q(SL_n)`.
-/
import Canon.Lemmas.KazhdanWenzl.WordComodule
import Canon.Lemmas.Hecke.Seminormal.ShiftWords

/-!
# Two commuting Hecke algebras on the word comodules

Let `W_m` be the comodule of words of length `m` over `O_q(SL_n)`. Under the isomorphism
`W_{a+b} ≅ W_a ⊗ W_b` that splits a word into its first `a` and its last `b` letters
(`QuantumGroup.OqSL.wordAddIso`), the Hecke algebra on the first `a` strands acts on the first
factor and the Hecke algebra on the last `b` strands, embedded by `HeckeAlgebraB.shift`, acts on
the second factor:

* `QuantumGroup.OqSL.heckeEnd_incl_mul_shift`: `incl x * shift y` acts by the tensor product of
  the actions of `x` and `y`;
* `QuantumGroup.OqSL.heckeEnd_shift`: the special case of the last `b` strands, in which the
  action is tensored with the identity of the first factor.
-/

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- Splitting words is the inverse of concatenation. -/
theorem wordAddEquiv_eq_symm (a b : ℕ) :
    wordAddEquiv (k := k) n a b = (HeckeAlgebraB.TensorRep.catEquiv k (Fin n) a b).symm :=
  rfl

/-- Splitting words is inverse to concatenation. -/
theorem wordAddEquiv_catEquiv (a b : ℕ)
    (t : ((Fin a → Fin n) →₀ k) ⊗[k] ((Fin b → Fin n) →₀ k)) :
    wordAddEquiv n a b (HeckeAlgebraB.TensorRep.catEquiv k (Fin n) a b t) = t := by
  rw [wordAddEquiv_eq_symm, LinearEquiv.symm_apply_apply]

/-- Concatenation is inverse to splitting words. -/
theorem catEquiv_wordAddEquiv (a b : ℕ) (x : (Fin (a + b) → Fin n) →₀ k) :
    HeckeAlgebraB.TensorRep.catEquiv k (Fin n) a b (wordAddEquiv n a b x) = x := by
  rw [wordAddEquiv_eq_symm, LinearEquiv.apply_symm_apply]

/-- On the words of length `a + b`, split into their first `a` and their last `b` letters, the
product of an element of the Hecke algebra on the first `a` strands and an element of the Hecke
algebra on the last `b` strands acts by the tensor product of their actions. -/
theorem heckeEnd_incl_mul_shift (a b : ℕ)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) a)
    (h' : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) b) :
    heckeEnd q n (a + b)
        (HeckeAlgebraB.incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_add_right a b) h *
          HeckeAlgebraB.shift ((q : k) ^ 2 - 1) ((q : k) ^ 2) a h') =
      (wordAddIso q n a b).hom ≫ (heckeEnd q n a h ⊗ₘ heckeEnd q n b h') ≫
        (wordAddIso q n a b).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply FDComod.hom_ext
  apply LinearMap.ext
  intro x
  have key := LinearMap.congr_fun
    (HeckeAlgebraB.TensorRep.rep_incl_mul_shift_comp_catEquiv ((q : k) ^ 2) (q : k)
      (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm (fun _ => Or.inl rfl) h h')
    (wordAddEquiv n a b x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, catEquiv_wordAddEquiv] at key
  change wordAddEquiv n a b (wordRep q n (a + b) _ x) =
    TensorProduct.map (wordRep q n a h) (wordRep q n b h') (wordAddEquiv n a b x)
  rw [key, wordAddEquiv_catEquiv]

/-- An element of the Hecke algebra on the last `b` strands acts on the words of length `a + b`
through their last `b` letters. -/
theorem heckeEnd_shift (a b : ℕ) (h' : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) b) :
    heckeEnd q n (a + b) (HeckeAlgebraB.shift ((q : k) ^ 2 - 1) ((q : k) ^ 2) a h') =
      (wordAddIso q n a b).hom ≫ (wordComodule q n a ◁ heckeEnd q n b h') ≫
        (wordAddIso q n a b).inv := by
  have key := heckeEnd_incl_mul_shift q n a b 1 h'
  rw [map_one, one_mul, map_one] at key
  rw [key]
  rfl

end OqSL

end QuantumGroup
