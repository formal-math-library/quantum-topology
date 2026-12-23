/-
First properties of the coloured Burau matrix: products, Fox derivatives and independence of the
word.
-/
import Canon.Alexander.FoxCalculus
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Published3.Burau.Coloured

/-!
# Properties of the coloured Burau matrix

* `Published3.colouredBurau_append`: the matrix of a product of words.
* `Published3.colouredBurau_apply`: the entries are Fox derivatives of Artin's action of the braid
  on a free group, read through the colours.
* `Published3.colouredBurau_eq_of_mk_eq`: the matrix depends only on the braid of the word.
* `Published3.colouredBurau_const`: for equal colours it is the matrix of the Burau representation.
-/

namespace Published3

open Braid Braid.BraidGroup
open FreeGroup (of foxDerivativeB foxDerivative_of_mul foxDerivative_of_inv foxDerivative_of_of)

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix of the empty word is the identity. -/
theorem colouredBurau_nil (c : Fin n → Rˣ) : colouredBurau c [] = 1 := rfl

/-- The matrix of a word is the matrix of its first letter times that of the rest of the word, for
the colours below the first letter. -/
theorem colouredBurau_cons (c : Fin n → Rˣ) (i : Fin (n - 1)) (b : Bool)
    (w : List (Fin (n - 1) × Bool)) : colouredBurau c ((i, b) :: w) =
      Burau.blockMat (colouredBurauBlock (c (Burau.lo i)) (c (Burau.hi i)) b) i *
        colouredBurau (c ∘ adjSwap n i) w := rfl

/-- The permutation of a one-letter word. -/
theorem toPerm_mk_singleton (i : Fin (n - 1)) (b : Bool) :
    toPerm n (mk n (FreeGroup.mk [(i, b)])) = adjSwap n i := by
  have h : toPerm n (σ i) = adjSwap n i := lift_σ _ _ _ i
  cases b
  · change toPerm n (mk n (of i)⁻¹) = _
    rw [map_inv, map_inv, mk_of, h]
    exact Equiv.swap_inv _ _
  · change toPerm n (mk n (of i)) = _
    rw [mk_of, h]

/-- The permutation of a word with a first letter. -/
theorem toPerm_mk_cons (i : Fin (n - 1)) (b : Bool) (w : List (Fin (n - 1) × Bool)) :
    toPerm n (mk n (FreeGroup.mk ((i, b) :: w))) =
      adjSwap n i * toPerm n (mk n (FreeGroup.mk w)) := by
  have h : (FreeGroup.mk ([(i, b)] ++ w) : FreeGroup (Fin (n - 1))) =
      FreeGroup.mk [(i, b)] * FreeGroup.mk w := FreeGroup.mul_mk.symm
  rw [← List.singleton_append, h, map_mul, map_mul, toPerm_mk_singleton]

/-- The coloured Burau matrix of a product of two words: the colours of the second factor are those
below the first. -/
theorem colouredBurau_append (c : Fin n → Rˣ) (v w : List (Fin (n - 1) × Bool)) :
    colouredBurau c (v ++ w) =
      colouredBurau c v * colouredBurau (c ∘ toPerm n (mk n (FreeGroup.mk v))) w := by
  induction v generalizing c with
  | nil =>
    have h : toPerm n (mk n (FreeGroup.mk [])) = 1 := by
      rw [← FreeGroup.one_eq_mk, map_one, map_one]
    rw [h, colouredBurau_nil, one_mul]
    rfl
  | cons x v ih =>
    obtain ⟨i, b⟩ := x
    rw [List.cons_append, colouredBurau_cons, colouredBurau_cons, ih, toPerm_mk_cons, mul_assoc]
    rfl

/-! ### Fox derivatives -/

/-- The ring homomorphism from the integral group ring of the free group to `R` that replaces each
free generator by its colour. -/
noncomputable def evalColours (c : Fin n → Rˣ) : MonoidAlgebra ℤ (FreeGroup (Fin n)) →ₐ[ℤ] R :=
  MonoidAlgebra.lift ℤ R (FreeGroup (Fin n)) ((Units.coeHom R).comp (FreeGroup.lift c))

/-- A group element is replaced by the product of its colours. -/
theorem evalColours_of (c : Fin n → Rˣ) (g : FreeGroup (Fin n)) :
    evalColours c (MonoidAlgebra.of ℤ _ g) = ((FreeGroup.lift c g : Rˣ) : R) :=
  MonoidAlgebra.lift_of _ _

/-- Reading the image of an element under an endomorphism `f` of the free group is reading the
element itself, for the colours of the images of the generators. -/
theorem evalColours_mapDomainRingHom (c d : Fin n → Rˣ) (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (h : ∀ i, FreeGroup.lift c (f (of i)) = d i) (x : MonoidAlgebra ℤ (FreeGroup (Fin n))) :
    evalColours c (MonoidAlgebra.mapDomainRingHom ℤ f x) = evalColours d x := by
  have hf : (FreeGroup.lift c).comp f = FreeGroup.lift d :=
    FreeGroup.ext_hom _ _ fun i => by rw [MonoidHom.comp_apply, h, FreeGroup.lift_apply_of]
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [Alexander.mapDomainRingHom_of, evalColours_of, evalColours_of, ← hf, MonoidHom.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_zsmul, map_zsmul, map_zsmul, hx]

/-- Artin's action of a generator on the free generators. -/
theorem artinRepresentation_σ_of (i : Fin (n - 1)) (k : Fin n) :
    artinRepresentation n (σ i) (of k) = FreeGroup.artinHom (Burau.lo i) (Burau.hi i) (of k) := by
  rw [artinRepresentation, lift_σ]
  rfl

/-- Artin's action of an inverse generator on the free generators. -/
theorem artinRepresentation_σ_inv_of (i : Fin (n - 1)) (k : Fin n) :
    artinRepresentation n (σ i)⁻¹ (of k) =
      FreeGroup.artinInvHom (Burau.lo i) (Burau.hi i) (of k) := by
  rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, artinRepresentation, lift_σ]
  exact (DFunLike.congr_fun (FreeGroup.artinHom_comp_artinInvHom (Burau.lo_ne_hi i)) (of k)).symm

/-- Reading the image of an element under Artin's action of a braid is reading the element itself,
for the colours permuted by the braid. -/
theorem lift_artinRepresentation (β : BraidGroup n) :
    ∀ (c : Fin n → Rˣ) (g : FreeGroup (Fin n)),
      FreeGroup.lift c (artinRepresentation n β g) = FreeGroup.lift (c ∘ toPerm n β) g := by
  induction β using Burau.braid_induction with
  | one => intro c g; rw [map_one, map_one]; rfl
  | σ i =>
    intro c g
    have hp : toPerm n (σ i) = Equiv.swap (Burau.lo i) (Burau.hi i) := lift_σ _ _ _ i
    refine DFunLike.congr_fun (f := (FreeGroup.lift c).comp
      (artinRepresentation n (σ i)).toMonoidHom) (FreeGroup.ext_hom _ _ fun k => ?_) g
    change FreeGroup.lift c (artinRepresentation n (σ i) (of k)) = _
    rw [artinRepresentation_σ_of, FreeGroup.lift_apply_of, Function.comp_apply, hp]
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [FreeGroup.artinHom_of_left, Equiv.swap_apply_left, map_mul, map_mul, map_inv,
        mul_comm (FreeGroup.lift c _), mul_inv_cancel_right, FreeGroup.lift_apply_of]
    · by_cases h2 : k = Burau.hi i
      · subst h2
        rw [FreeGroup.artinHom_of_right (Burau.lo_ne_hi i), Equiv.swap_apply_right,
          FreeGroup.lift_apply_of]
      · rw [FreeGroup.artinHom_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2,
          FreeGroup.lift_apply_of]
  | inv β h =>
    intro c g
    have h1 := h (c ∘ (toPerm n β⁻¹ : Equiv.Perm (Fin n))) (artinRepresentation n β⁻¹ g)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
    rw [h1, Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
    rfl
  | mul β γ hβ hγ =>
    intro c g
    rw [map_mul, MulAut.mul_apply, hβ, hγ, map_mul]
    rfl

/-- The block of a letter consists of Fox derivatives of Artin's action of the letter, read through
the colours below it. -/
theorem blockMat_colouredBurauBlock_apply (c : Fin n → Rˣ) (i : Fin (n - 1)) (b : Bool)
    (k m : Fin n) :
    Burau.blockMat (colouredBurauBlock (c (Burau.lo i)) (c (Burau.hi i)) b) i k m =
      evalColours (c ∘ adjSwap n i) (foxDerivativeB m (MonoidAlgebra.of ℤ _
        (artinRepresentation n (mk n (FreeGroup.mk [(i, b)])) (of k)))) := by
  have hlo : (c ∘ adjSwap n i) (Burau.lo i) = c (Burau.hi i) :=
    congrArg c (Equiv.swap_apply_left _ _)
  have hhi : (c ∘ adjSwap n i) (Burau.hi i) = c (Burau.lo i) :=
    congrArg c (Equiv.swap_apply_right _ _)
  have hne := Burau.hi_ne_lo i
  have hne' := Burau.lo_ne_hi i
  -- a generator that the letter does not move
  have hfix : k ≠ Burau.lo i → k ≠ Burau.hi i → ∀ M : Matrix (Fin 2) (Fin 2) R,
      Burau.blockMat M i k m = evalColours (c ∘ adjSwap n i)
        (foxDerivativeB m (MonoidAlgebra.of ℤ _ (of k))) := by
    intro h1 h2 M
    rw [foxDerivative_of_of]
    by_cases h : k = m
    · subst h
      simp [Burau.blockMat, h1, h2]
    · simp [Burau.blockMat, h1, h2, h]
  cases b
  · have h : mk n (FreeGroup.mk [(i, false)]) = (σ i)⁻¹ := by
      rw [← mk_of, ← map_inv]; rfl
    rw [h, artinRepresentation_σ_inv_of]
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [FreeGroup.artinInvHom_of_left, foxDerivative_of_of]
      by_cases h2 : m = Burau.lo i
      · subst h2
        simp [Burau.blockMat, colouredBurauBlock, hne]
      · by_cases h3 : m = Burau.hi i
        · subst h3
          simp [Burau.blockMat, colouredBurauBlock, hne]
        · simp [Burau.blockMat, h2, h3, Ne.symm h3]
    · by_cases h1' : k = Burau.hi i
      · subst h1'
        rw [FreeGroup.artinInvHom_of_right hne']
        simp only [foxDerivative_of_mul, foxDerivative_of_inv, foxDerivative_of_of]
        simp only [map_add, map_neg, map_mul, map_inv, evalColours_of, FreeGroup.lift_apply_of,
          apply_ite (evalColours (c ∘ adjSwap n i)), map_one, map_zero, hlo, hhi]
        by_cases h2 : m = Burau.lo i
        · subst h2
          simp [Burau.blockMat, colouredBurauBlock, hne]
        · by_cases h3 : m = Burau.hi i
          · subst h3
            simp [Burau.blockMat, colouredBurauBlock, hne, hne']
            ring
          · simp [Burau.blockMat, h2, h3, hne, Ne.symm h2, Ne.symm h3]
      · rw [FreeGroup.artinInvHom_of_ne h1 h1']
        exact hfix h1 h1' _
  · have h : mk n (FreeGroup.mk [(i, true)]) = σ i := mk_of i
    rw [h, artinRepresentation_σ_of]
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [FreeGroup.artinHom_of_left]
      simp only [foxDerivative_of_mul, foxDerivative_of_inv, foxDerivative_of_of]
      simp only [map_add, map_neg, map_mul, map_inv, evalColours_of, FreeGroup.lift_apply_of,
        apply_ite (evalColours (c ∘ adjSwap n i)), map_one, map_zero, hlo, hhi]
      by_cases h2 : m = Burau.lo i
      · subst h2
        simp [Burau.blockMat, colouredBurauBlock, hne]
        ring_nf
        simp
      · by_cases h3 : m = Burau.hi i
        · subst h3
          simp [Burau.blockMat, colouredBurauBlock, hne, hne']
        · simp [Burau.blockMat, h2, h3, Ne.symm h2, Ne.symm h3]
    · by_cases h1' : k = Burau.hi i
      · subst h1'
        rw [FreeGroup.artinHom_of_right hne', foxDerivative_of_of]
        by_cases h2 : m = Burau.lo i
        · subst h2
          simp [Burau.blockMat, colouredBurauBlock, hne]
        · simp [Burau.blockMat, colouredBurauBlock, h2, Ne.symm h2, hne]
      · rw [FreeGroup.artinHom_of_ne h1 h1']
        exact hfix h1 h1' _

/-- The permutation of the word read backwards is the inverse permutation. -/
theorem toPerm_mk_reverse (w : List (Fin (n - 1) × Bool)) :
    toPerm n (mk n (FreeGroup.mk w.reverse)) = (toPerm n (mk n (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil => rw [List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, map_one, inv_one]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, map_mul, ih, toPerm_mk_singleton,
      toPerm_mk_cons, mul_inv_rev]
    exact congrArg _ (Equiv.swap_inv _ _).symm

/-- The entries of the coloured Burau matrix are Fox derivatives. Artin's action of the letters, one
after the other from the top, writes the free generator of the upper end `k` in the generators of
the lower ends; the entry in the row `k` and the column `l` is its derivative with respect to the
generator of the lower end `l`, read through the colours of the lower ends. -/
theorem colouredBurau_apply (c : Fin n → Rˣ) (w : List (Fin (n - 1) × Bool)) (k l : Fin n) :
    colouredBurau c w k l = evalColours (c ∘ toPerm n (mk n (FreeGroup.mk w)))
      (foxDerivativeB l (MonoidAlgebra.of ℤ _
        (artinRepresentation n (mk n (FreeGroup.mk w.reverse)) (of k)))) := by
  induction w generalizing c k with
  | nil =>
    rw [colouredBurau_nil, List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, map_one, map_one,
      MulAut.one_apply, foxDerivative_of_of, Matrix.one_apply]
    by_cases h : k = l <;> simp [h]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have hA : artinRepresentation n (mk n (FreeGroup.mk ((i, b) :: w).reverse)) (of k) =
        (artinRepresentation n (mk n (FreeGroup.mk w.reverse))).toMonoidHom
          (artinRepresentation n (mk n (FreeGroup.mk [(i, b)])) (of k)) := by
      rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, map_mul, MulAut.mul_apply]
      rfl
    rw [hA, FreeGroup.foxDerivative_of_map, map_sum, colouredBurau_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hd : c ∘ toPerm n (mk n (FreeGroup.mk ((i, b) :: w))) =
        (c ∘ adjSwap n i) ∘ toPerm n (mk n (FreeGroup.mk w)) := by
      rw [toPerm_mk_cons]
      rfl
    rw [map_mul, ih, blockMat_colouredBurauBlock_apply, hd]
    congr 1
    refine (evalColours_mapDomainRingHom _ (c ∘ adjSwap n i) _ (fun j => ?_) _).symm
    refine (lift_artinRepresentation _ _ (of j)).trans ?_
    rw [FreeGroup.lift_apply_of, toPerm_mk_reverse]
    simp

/-- Reading a braid backwards, as an anti-automorphism of the braid group that fixes the generators.
-/
def readBackwards (n : ℕ) : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  lift (fun i => MulOpposite.op (σ i))
    (fun i j h => by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, σ_comm h])
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← mul_assoc, ← mul_assoc, σ_braid h])

/-- The braid of a word read backwards. -/
theorem readBackwards_mk (w : List (Fin (n - 1) × Bool)) :
    readBackwards n (mk n (FreeGroup.mk w)) = MulOpposite.op (mk n (FreeGroup.mk w.reverse)) := by
  induction w with
  | nil => rw [List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, map_one, MulOpposite.op_one]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have h1 : readBackwards n (mk n (FreeGroup.mk [(i, b)])) =
        MulOpposite.op (mk n (FreeGroup.mk [(i, b)])) := by
      have h : readBackwards n (σ i) = MulOpposite.op (σ i) := lift_σ _ _ _ i
      cases b
      · change readBackwards n (mk n (of i)⁻¹) = MulOpposite.op (mk n (of i)⁻¹)
        rw [map_inv, map_inv, mk_of, h, MulOpposite.op_inv]
      · change readBackwards n (mk n (of i)) = MulOpposite.op (mk n (of i))
        rw [mk_of, h]
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, h1, ih,
      ← MulOpposite.op_mul, ← map_mul, FreeGroup.mul_mk, List.reverse_append,
      List.reverse_singleton]

/-- The coloured Burau matrix depends only on the colours and on the braid of the word. -/
theorem colouredBurau_eq_of_mk_eq (c : Fin n → Rˣ) {v w : List (Fin (n - 1) × Bool)}
    (h : mk n (FreeGroup.mk v) = mk n (FreeGroup.mk w)) :
    colouredBurau c v = colouredBurau c w := by
  have h' : mk n (FreeGroup.mk v.reverse) = mk n (FreeGroup.mk w.reverse) :=
    MulOpposite.op_injective (by rw [← readBackwards_mk, ← readBackwards_mk, h])
  ext k l
  rw [colouredBurau_apply, colouredBurau_apply, h, h']

/-- For equal colours `t` the coloured Burau matrix is that of the Burau representation with the
parameter `t`. -/
theorem colouredBurau_const (t : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    colouredBurau (fun _ : Fin n => t) w =
      (Burau.rep t 1 n (mk n (FreeGroup.mk w)) : Matrix (Fin n) (Fin n) R) := by
  have hblock : ∀ i : Fin (n - 1), ∀ b : Bool,
      Burau.blockMat (colouredBurauBlock t t b) i =
        (Burau.rep t 1 n (mk n (FreeGroup.mk [(i, b)])) : Matrix (Fin n) (Fin n) R) := by
    intro i b
    cases b
    · have h : mk n (FreeGroup.mk [(i, false)]) = (σ i)⁻¹ := by
        rw [← mk_of, ← map_inv]; rfl
      rw [h, map_inv, Burau.rep_σ, Burau.gen_inv_val]
      congr 1
      ext a b
      fin_cases a <;> fin_cases b <;> simp [colouredBurauBlock, Burau.blockInv, mul_sub]
    · have h : mk n (FreeGroup.mk [(i, true)]) = σ i := mk_of i
      rw [h, Burau.rep_σ, Burau.gen_val]
      congr 1
      ext a b
      fin_cases a <;> fin_cases b <;> simp [colouredBurauBlock, Burau.block]
  induction w with
  | nil => rw [colouredBurau_nil, ← FreeGroup.one_eq_mk, map_one, map_one, Units.val_one]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have h : (FreeGroup.mk ([(i, b)] ++ w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [(i, b)] * FreeGroup.mk w := FreeGroup.mul_mk.symm
    rw [← List.singleton_append, h, map_mul, map_mul, Units.val_mul, ← hblock, ← ih]
    rfl

end Published3
