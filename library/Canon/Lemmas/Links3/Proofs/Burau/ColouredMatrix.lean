import Canon.Lemmas.Links3.Burau.Coloured
import Canon.Other.Proofs.Lemmas.Braid.Burau.Coloured

/-!
# The coloured Burau matrices

The coloured Burau matrix `Canon.BraidWord.burauMatrix w T` of a braid word has a row for each lower
end and a column for each upper end of a strand; the official `Published3.colouredBurau` has a row
for each upper end.  So the first is to be compared with the official matrix of the inverse word,
whose upper ends are the lower ends of `w`.  They agree up to two further conventions: the colours
are replaced by their inverses, and each basis vector is multiplied by its colour.

## Main results

* `Published3.Links.burauMatrix_eq_colouredBurau`: braid words.
* `Published3.Links.burauLetter_eq_colouredBurau`: a single crossing.
-/

open Matrix Braid.BraidGroup

namespace Published3.Links

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The colours below a crossing are those above it, with two neighbours exchanged. -/
theorem labelBelow_eq_comp_adjSwap (T : Fin n → Rˣ) (l : Fin (n - 1) × Bool) :
    Canon.BraidWord.labelBelow l T = T ∘ adjSwap n l.1 := rfl

/-- **The coloured Burau matrix of a crossing.**  Let `T` be the colours above a crossing and `c`
those below it.  The matrix `Canon.BraidWord.burauLetter` of the crossing is the official coloured
Burau matrix of the inverse crossing for the colours `c⁻¹`, with the row `p` multiplied by `c p` and
the column `q` divided by `T q`. -/
theorem burauLetter_eq_colouredBurau (T c : Fin n → Rˣ) (i : Fin (n - 1)) (b : Bool)
    (hc : c = T ∘ adjSwap n i) :
    Canon.BraidWord.burauLetter T (i, b) = diagonal (fun p => (c p : R)) *
      colouredBurau c⁻¹ [(i, !b)] * diagonal fun q => (((T q)⁻¹ : Rˣ) : R) := by
  have hne : Burau.lo i ≠ Burau.hi i := Burau.lo_ne_hi i
  have hl : c (Burau.lo i) = T (Burau.hi i) := hc ▸ congrArg T (Equiv.swap_apply_left _ _)
  have hr : c (Burau.hi i) = T (Burau.lo i) := hc ▸ congrArg T (Equiv.swap_apply_right _ _)
  have ho : ∀ p, p ≠ Burau.lo i → p ≠ Burau.hi i → c p = T p := fun p h1 h2 =>
    hc ▸ congrArg T (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have e1 : Canon.BraidGroup.left i = Burau.lo i := rfl
  have e2 : Canon.BraidGroup.right i = Burau.hi i := rfl
  have es := Units.mul_inv (T (Burau.lo i))
  have et := Units.mul_inv (T (Burau.hi i))
  ext p q
  rw [mul_diagonal, diagonal_mul, colouredBurau_cons, colouredBurau_nil, mul_one]
  simp only [Canon.BraidWord.burauLetter, Burau.blockMat, of_apply, Pi.inv_apply, e1, e2, hl, hr]
  rcases eq_or_ne p (Burau.lo i) with rfl | h1
  · rcases eq_or_ne q (Burau.lo i) with rfl | h3
    · cases b <;> simp [colouredBurauBlock, hl, hne]
      linear_combination ((T (Burau.lo i))⁻¹ : Rˣ) * et
    · rcases eq_or_ne q (Burau.hi i) with rfl | h4
      · cases b <;> simp [colouredBurauBlock, hl, hne.symm]
        linear_combination -((T (Burau.lo i))⁻¹ : Rˣ) * et
      · cases b <;> simp [h3, h4]
  rcases eq_or_ne p (Burau.hi i) with rfl | h2
  · rcases eq_or_ne q (Burau.lo i) with rfl | h3
    · cases b <;> simp [colouredBurauBlock, hr, hne, hne.symm]
      linear_combination -(T (Burau.hi i) : R) * es
    · rcases eq_or_ne q (Burau.hi i) with rfl | h4
      · cases b <;> simp [colouredBurauBlock, hr, hne.symm]
        linear_combination ((T (Burau.lo i) : R) - 1) * et -
          (T (Burau.hi i) : R) * ((T (Burau.hi i))⁻¹ : Rˣ) * es
      · cases b <;> simp [h3, h4, hne.symm]
  · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, ho p h1 h2, Pi.single_apply]
    rcases eq_or_ne q p with rfl | h
    · simp
    · simp [h, h.symm]

/-- **The coloured Burau matrix of a braid word.**  Let `T` be the colours of the strands above the
word `w` and `c` those below it.  The matrix `Canon.BraidWord.burauMatrix` of `w` is the official
coloured Burau matrix of the inverse word for the colours `c⁻¹`, with the row `p` multiplied by
`c p` and the column `q` divided by `T q`. -/
theorem burauMatrix_eq_colouredBurau (w : List (Fin (n - 1) × Bool)) (T c : Fin n → Rˣ)
    (hc : c = T ∘ toPerm n (mk n (FreeGroup.mk w))) :
    Canon.BraidWord.burauMatrix w T = diagonal (fun p => (c p : R)) *
      colouredBurau c⁻¹ (FreeGroup.invRev w) * diagonal fun q => (((T q)⁻¹ : Rˣ) : R) := by
  subst hc
  induction w generalizing T with
  | nil =>
    have h : toPerm n (mk n (FreeGroup.mk [])) = 1 := by
      rw [← FreeGroup.one_eq_mk, map_one, map_one]
    have h' : colouredBurau (T ∘ toPerm n (mk n (FreeGroup.mk [])))⁻¹
      (FreeGroup.invRev ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
    rw [h', h, mul_one, diagonal_mul_diagonal]
    simp [Canon.BraidWord.burauMatrix]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have h : FreeGroup.invRev ((i, b) :: w) = FreeGroup.invRev w ++ [(i, !b)] := by
      simp [FreeGroup.invRev]
    have h' : (T ∘ (adjSwap n i * toPerm n (mk n (FreeGroup.mk w)) : Equiv.Perm (Fin n)))⁻¹ ∘
        toPerm n (mk n (FreeGroup.mk (FreeGroup.invRev w))) = (T ∘ adjSwap n i)⁻¹ := by
      rw [← FreeGroup.inv_mk, map_inv, map_inv]
      funext p
      simp
    have h1 : diagonal (fun q => (((T ∘ adjSwap n i) q)⁻¹ : Rˣ) : Fin n → R) *
        diagonal (fun p => ((T ∘ adjSwap n i) p : R)) = 1 := by
      rw [diagonal_mul_diagonal]
      simp
    rw [Canon.BraidWord.burauMatrix, labelBelow_eq_comp_adjSwap, ih,
      burauLetter_eq_colouredBurau T _ i b rfl, h, colouredBurau_append, toPerm_mk_cons]
    simp only [mul_assoc]
    rw [← mul_assoc (diagonal _) (diagonal _), h1, one_mul, h']
    rfl

end Published3.Links
