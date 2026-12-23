/-
The Hecke algebras on the first and on the last strands acting on concatenated words.
-/
import Canon.Lemmas.Hecke.Seminormal.Shift
import Canon.Lemmas.Hecke.TensorRep
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The tensor-space representation on concatenated words

The free module on the words of length `k + l` is the tensor product of the free modules on the
words of length `k` and of length `l`: a word is the concatenation of its first `k` and its last
`l` letters. `HeckeAlgebraB.TensorRep.cat` is the corresponding bilinear map, sending two basis
vectors to the basis vector of the concatenated word.

In the tensor-space representation of the Hecke algebra on `k + l` strands, the Hecke algebra on
the first `k` strands acts on the first factor (`rep_incl_cat`) and the Hecke algebra on the last
`l` strands, embedded by the shift map, acts on the second factor (`rep_shift_cat`). Hence
`incl x * shift y` acts as the tensor product of the actions of `x` and `y`
(`rep_incl_mul_shift_cat`; `rep_incl_mul_shift_comp_catEquiv` states this with the linear
equivalence `catEquiv` from the tensor product of the two free modules).
-/

namespace HeckeAlgebraB

namespace TensorRep

section Cat

variable {R : Type*} [CommRing R] {I : Type*}

/-- Concatenation of words, as a bilinear map on the free modules: the basis vectors of a word
`f` of length `k` and a word `g` of length `l` go to the basis vector of the word `f g` of length
`k + l`. -/
noncomputable def cat (k l : ℕ) :
    ((Fin k → I) →₀ R) →ₗ[R] ((Fin l → I) →₀ R) →ₗ[R] ((Fin (k + l) → I) →₀ R) :=
  Finsupp.linearCombination R fun f : Fin k → I =>
    Finsupp.lmapDomain R R fun g : Fin l → I => (Fin.append f g : Fin (k + l) → I)

/-- Concatenation sends two basis vectors to the basis vector of the concatenated word. -/
theorem cat_bas {k l : ℕ} (f : Fin k → I) (g : Fin l → I) :
    cat k l (bas f : (Fin k → I) →₀ R) (bas g) = bas (Fin.append f g : Fin (k + l) → I) := by
  simp [cat, bas]

/-- Two bilinear maps on the free modules on words agree when they agree on basis vectors. -/
theorem hom_ext_bas₂ {P Q : Type*} {M : Type*} [AddCommMonoid M] [Module R M]
    {A B : ((P → I) →₀ R) →ₗ[R] ((Q → I) →₀ R) →ₗ[R] M}
    (h : ∀ f g, A (bas f) (bas g) = B (bas f) (bas g)) : A = B :=
  hom_ext_bas fun f => hom_ext_bas fun g => h f g

/-- Exchanging two of the first `k` positions of a concatenated word exchanges them in the
first part. -/
theorem append_comp_swap_castAdd {k l : ℕ} (f : Fin k → I) (g : Fin l → I) (u v : Fin k) :
    (Fin.append f g : Fin (k + l) → I) ∘ Equiv.swap (Fin.castAdd l u) (Fin.castAdd l v) =
      Fin.append (f ∘ Equiv.swap u v) g := by
  funext p
  induction p using Fin.addCases with
  | left p =>
    have h : Equiv.swap (Fin.castAdd l u) (Fin.castAdd l v) (Fin.castAdd l p) =
        Fin.castAdd l (Equiv.swap u v p) :=
      (Fin.castAdd_injective k l).swap_apply u v p
    simp only [Function.comp_apply, h, Fin.append_left]
  | right p =>
    have h : Equiv.swap (Fin.castAdd l u) (Fin.castAdd l v) (Fin.natAdd k p) = Fin.natAdd k p := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · intro e
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    simp only [Function.comp_apply, h, Fin.append_right]

/-- Exchanging two of the last `l` positions of a concatenated word exchanges them in the
second part. -/
theorem append_comp_swap_natAdd {k l : ℕ} (f : Fin k → I) (g : Fin l → I) (u v : Fin l) :
    (Fin.append f g : Fin (k + l) → I) ∘ Equiv.swap (Fin.natAdd k u) (Fin.natAdd k v) =
      Fin.append f (g ∘ Equiv.swap u v) := by
  funext p
  induction p using Fin.addCases with
  | left p =>
    have h : Equiv.swap (Fin.natAdd k u) (Fin.natAdd k v) (Fin.castAdd l p) = Fin.castAdd l p := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · intro e
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    simp only [Function.comp_apply, h, Fin.append_left]
  | right p =>
    have h : Equiv.swap (Fin.natAdd k u) (Fin.natAdd k v) (Fin.natAdd k p) =
        Fin.natAdd k (Equiv.swap u v p) :=
      (Fin.natAdd_injective l k).swap_apply u v p
    simp only [Function.comp_apply, h, Fin.append_right]

end Cat

section Action

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I]

/-- An exchange operator at two of the first `k` positions acts on the first factor of a
concatenation. -/
theorem op_castAdd_cat (q s : R) (c : I → R) {k l : ℕ} (u v : Fin k) (x : (Fin k → I) →₀ R)
    (y : (Fin l → I) →₀ R) :
    op q s c (Fin.castAdd l u) (Fin.castAdd l v) (cat k l x y) = cat k l (op q s c u v x) y := by
  have h : (cat k l).compr₂ (op q s c (Fin.castAdd l u) (Fin.castAdd l v)) =
      (cat (R := R) (I := I) k l) ∘ₗ op q s c u v := by
    apply hom_ext_bas₂
    intro f g
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, cat_bas, op_bas, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, Fin.append_left, append_comp_swap_castAdd]
  exact congrArg (fun A => A x y) h

/-- An exchange operator at two of the last `l` positions acts on the second factor of a
concatenation. -/
theorem op_natAdd_cat (q s : R) (c : I → R) {k l : ℕ} (u v : Fin l) (x : (Fin k → I) →₀ R)
    (y : (Fin l → I) →₀ R) :
    op q s c (Fin.natAdd k u) (Fin.natAdd k v) (cat k l x y) = cat k l x (op q s c u v y) := by
  have h : (cat k l).compr₂ (op q s c (Fin.natAdd k u) (Fin.natAdd k v)) =
      (cat (R := R) (I := I) k l).compl₂ (op q s c u v) := by
    apply hom_ext_bas₂
    intro f g
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, cat_bas, op_bas, map_add,
      map_smul, Fin.append_right, append_comp_swap_natAdd]
  exact congrArg (fun A => A x y) h

variable (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)

/-- The Hecke algebra on the first `k` strands acts on the first factor of a concatenation. -/
theorem rep_incl_cat {k l : ℕ} (a : HeckeAlgebraB R (q - 1) q k) (x : (Fin k → I) →₀ R)
    (y : (Fin l → I) →₀ R) :
    rep q s c hs hc (k + l) (incl (q - 1) q (Nat.le_add_right k l) a) (cat k l x y) =
      cat k l (rep q s c hs hc k a x) y := by
  induction a using HeckeAlgebraB.induction_on generalizing x with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply]
  | gen i =>
    rw [incl_T, rep_T, rep_T]
    exact op_castAdd_cat q s c (posL i) (posR i) x y
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha']
  | mul a a' ha ha' =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha', ha]

/-- The Hecke algebra on the last `l` strands acts on the second factor of a concatenation. -/
theorem rep_shift_cat {k l : ℕ} (a : HeckeAlgebraB R (q - 1) q l) (x : (Fin k → I) →₀ R)
    (y : (Fin l → I) →₀ R) :
    rep q s c hs hc (k + l) (shift (q - 1) q k a) (cat k l x y) =
      cat k l x (rep q s c hs hc l a y) := by
  induction a using HeckeAlgebraB.induction_on generalizing y with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | gen i =>
    rw [shift_T, rep_T, rep_T]
    exact op_natAdd_cat q s c (posL i) (posR i) x y
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha']
  | mul a a' ha ha' =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha', ha]

/-- **The two commuting Hecke algebras on concatenated words.** In the tensor-space
representation, the product of an element of the Hecke algebra on the first `k` strands and an
element of the Hecke algebra on the last `l` strands acts on a concatenation by the first
element on the first factor and by the second element on the second factor. -/
theorem rep_incl_mul_shift_cat {k l : ℕ} (a : HeckeAlgebraB R (q - 1) q k)
    (a' : HeckeAlgebraB R (q - 1) q l) (x : (Fin k → I) →₀ R) (y : (Fin l → I) →₀ R) :
    rep q s c hs hc (k + l) (incl (q - 1) q (Nat.le_add_right k l) a * shift (q - 1) q k a')
        (cat k l x y) =
      cat k l (rep q s c hs hc k a x) (rep q s c hs hc l a' y) := by
  rw [map_mul, Module.End.mul_apply, rep_shift_cat, rep_incl_cat]

open scoped TensorProduct

/-- The free module on the words of length `k + l` is the tensor product of the free modules on
the words of length `k` and of length `l`, by concatenation. -/
noncomputable def catEquiv (R : Type*) [CommRing R] (I : Type*) (k l : ℕ) :
    ((Fin k → I) →₀ R) ⊗[R] ((Fin l → I) →₀ R) ≃ₗ[R] ((Fin (k + l) → I) →₀ R) :=
  (finsuppTensorFinsupp' R (Fin k → I) (Fin l → I)).trans
    (Finsupp.domLCongr (Fin.appendEquiv k l))

omit [LinearOrder I] in
/-- The equivalence from the tensor product sends a pure tensor to the concatenation. -/
theorem catEquiv_tmul {k l : ℕ} (x : (Fin k → I) →₀ R) (y : (Fin l → I) →₀ R) :
    catEquiv R I k l (x ⊗ₜ[R] y) = cat k l x y := by
  have h : (TensorProduct.mk R _ _).compr₂ (catEquiv R I k l : _ →ₗ[R] _) =
      cat (R := R) (I := I) k l := by
    apply hom_ext_bas₂
    intro f g
    rw [LinearMap.compr₂_apply, TensorProduct.mk_apply, cat_bas]
    simp [catEquiv, bas, Fin.appendEquiv]
  exact congrArg (fun A => A x y) h

/-- **The two commuting Hecke algebras on the tensor product.** Under the identification of the
words of length `k + l` with the tensor product of the words of length `k` and of length `l`,
the product of an element of the Hecke algebra on the first `k` strands and an element of the
Hecke algebra on the last `l` strands acts by the tensor product of their actions. -/
theorem rep_incl_mul_shift_comp_catEquiv {k l : ℕ} (a : HeckeAlgebraB R (q - 1) q k)
    (a' : HeckeAlgebraB R (q - 1) q l) :
    rep q s c hs hc (k + l) (incl (q - 1) q (Nat.le_add_right k l) a * shift (q - 1) q k a') ∘ₗ
        (catEquiv R I k l : _ →ₗ[R] _) =
      (catEquiv R I k l : _ →ₗ[R] _) ∘ₗ
        TensorProduct.map (rep q s c hs hc k a) (rep q s c hs hc l a') := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, catEquiv_tmul]
  exact rep_incl_mul_shift_cat q s c hs hc a a' x y

end Action

end TensorRep

end HeckeAlgebraB
