/-
The idempotents of the divided powers for the two numberings of the strands.
-/
import Canon.Lemmas.KLR.NilHeckeBothEnds
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# The divided powers do not depend on the numbering of the strands

Rouquier numbers the strands of `E_i^n` from the right and those of `F_i^n` from the left.  With
these numbers the element `b_n = T_{w[1,n]} X_1^{n-1} ⋯ X_{n-1}` is an idempotent only after
multiplication by the sign `(-1) ^ (n (n - 1) / 2)`.  The image of the corrected element is
isomorphic to that of the idempotent `KacMoody.A.divIdem`, where the strands are numbered from the
other end and no sign is needed.

## Main results

* `KacMoody.A.nonempty_iso_divIdem_up`: the divided powers of `E_i`.
* `KacMoody.A.nonempty_iso_divIdem_down`: the divided powers of `F_i`.
-/

universe u v w w'

open CategoryTheory Idempotents PresentedBicategory

namespace KLRAlgebra.IsNilHecke

variable {A : Type*} [Ring A] {X T : ℕ → A} {n : ℕ}

/-- An element that the sign `(-1) ^ m` makes an idempotent squares to itself up to this sign. -/
private theorem mul_self_of_sign {b c : A} {m : ℕ} (hc : c = (-1) ^ m * b) (h : c * c = c) :
    b * b = (-1) ^ m * b := by
  have hσ : (-1 : A) ^ m * (-1) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hb : b = (-1) ^ m * c := by rw [hc, ← mul_assoc, hσ, one_mul]
  rw [hb, mul_assoc, ← mul_assoc c, ((Commute.neg_one_right c).pow_right _).eq, mul_assoc, h]

/-- The element `nilLong * nilStair` for the strands numbered from the other end is an idempotent up
to a sign, and the corrected element and the idempotent of the given numbers absorb each other. -/
theorem sign_mul_flip (h : IsNilHecke X T n) :
    let b := nilLong (fun a => T (n - 2 - a)) n * nilStair (fun a => X (n - 1 - a)) n
    let c := (-1) ^ n.choose 2 * b
    let e := nilLong T n * nilStair X n
    b * b = (-1) ^ n.choose 2 * b ∧ c * c = c ∧ e * c = c ∧ c * e = e := by
  intro b c e
  have hc : c = nilLong (fun a => -T (n - 2 - a)) n * nilStair (fun a => X (n - 1 - a)) n := by
    rw [KacMoody.nilLong_neg, mul_assoc]
  have hsq : c * c = c := by rw [hc, h.flip.long_mul_stair_mul_self]
  exact ⟨mul_self_of_sign rfl hsq, hsq, by rw [hc, h.long_mul_stair_absorb_flip.1],
    by rw [hc, h.long_mul_stair_absorb_flip.2]⟩

/-- If the negatives of the `T r` satisfy the relations, then `nilLong * nilStair` is an idempotent
up to a sign, and the corrected element and the idempotent of the strands numbered from the other
end absorb each other. -/
theorem sign_mul_neg (h : IsNilHecke X (fun r => -T r) n) :
    let b := nilLong T n * nilStair X n
    let c := (-1) ^ n.choose 2 * b
    let e := nilLong (fun a => T (n - 2 - a)) n * nilStair (fun a => X (n - 1 - a)) n
    b * b = (-1) ^ n.choose 2 * b ∧ c * c = c ∧ e * c = c ∧ c * e = e := by
  intro b c e
  have hc : c = nilLong (fun a => -T a) n * nilStair X n := by
    rw [KacMoody.nilLong_neg, mul_assoc]
  have hsq : c * c = c := by rw [hc, h.long_mul_stair_mul_self]
  have key := h.long_mul_stair_absorb_flip
  simp only [neg_neg] at key
  exact ⟨mul_self_of_sign rfl hsq, hsq, by rw [hc, key.2], by rw [hc, key.1]⟩

end KLRAlgebra.IsNilHecke

namespace KacMoody

open KLRAlgebra

/-- Two endomorphisms that absorb each other are idempotents with isomorphic images. -/
theorem exists_karoubi_iso {C : Type*} [Category C] {f : C} {e c : f ⟶ f} (h : e ≫ c = e)
    (h' : c ≫ e = c) : ∃ (he : e ≫ e = e) (hc : c ≫ c = c),
      Nonempty (Karoubi.mk f e he ≅ Karoubi.mk f c hc) := by
  have he : e ≫ e = e := by
    nth_rw 1 [← h]
    rw [Category.assoc, h', h]
  have hc : c ≫ c = c := by
    nth_rw 1 [← h']
    rw [Category.assoc, h, h']
  exact ⟨he, hc, ⟨⟨⟨e, by simp [he, h]⟩, ⟨c, by simp [hc, h']⟩, Karoubi.hom_ext_iff.2 h,
    Karoubi.hom_ext_iff.2 h'⟩⟩⟩

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {i : I}

namespace A

variable (k α h Q)

/-- The 1-morphism of a signed sequence with divided powers, in the presented 2-category. -/
abbrev wordHom (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h))
      fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) ⟶ PresentedBicategory.mk mu :=
  word k α h Q w lam mu hw

variable {k α h Q}

/-- For a letter `(+, i, n)` the idempotent is that of the nilHecke ring of the strands, numbered
from the left. -/
theorem divIdem_up (n : ℕ) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    (divIdem k α h Q [(1, i, n)] lam mu hw : End (wordHom k α h Q [(1, i, n)] lam mu hw)) =
      nilLong (blockCross (wordHom k α h Q [(1, i, n)] lam mu hw) 1 i [] [] n) n *
        nilStair (blockDot (wordHom k α h Q [(1, i, n)] lam mu hw) 1 i [] [] n) n := by
  set f := wordHom k α h Q [(1, i, n)] lam mu hw
  have hf : f.1 = ([] : List (Letter I)) ++ List.replicate n (1, i) ++ [] := by
    simp [f, word, divHom, plainWord]
  have hS : stairDots k α lam 1 i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
    rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
  have hL : longCross k α lam 1 i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
    rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
  rw [← toEnd_stairDots f 1 i [] [] n hf, ← toEnd_longCross f 1 i [] [] n hf, ← toEnd_mul f hS hL]
  exact (cell_congr (by simp [divPowSeq, divPowBlock, plainWord])).trans
    (toEnd_of_mem f (mul_mem_cells hS hL)).symm

/-- For a letter `(-, i, n)` the idempotent is that of the nilHecke ring of the strands, numbered
from the right. -/
theorem divIdem_down (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    (divIdem k α h Q [(-1, i, n)] lam mu hw : End (wordHom k α h Q [(-1, i, n)] lam mu hw)) =
      nilLong (fun r =>
          blockCross (wordHom k α h Q [(-1, i, n)] lam mu hw) (-1) i [] [] n (n - 2 - r)) n *
        nilStair (fun r =>
          blockDot (wordHom k α h Q [(-1, i, n)] lam mu hw) (-1) i [] [] n (n - 1 - r)) n := by
  set f := wordHom k α h Q [(-1, i, n)] lam mu hw
  have hf : f.1 = ([] : List (Letter I)) ++ List.replicate n (-1, i) ++ [] := by
    simp [f, word, divHom, plainWord]
  have hS : mateStairDots k α lam i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
    rw [hf]; exact mateStairDots_mem_cells _ _ _ _ _
  have hL : mateLongCross k α lam i n [] [] ∈ cells k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam f.1 f.1 := by
    rw [hf]; exact mateLongCross_mem_cells _ _ _ _ _
  rw [← toEnd_mateStairDots f i [] [] n hf, ← toEnd_mateLongCross f i [] [] n hf,
    ← toEnd_mul f hS hL]
  exact (cell_congr (by simp [divPowSeq, divPowBlock, plainWord])).trans
    (toEnd_of_mem f (mul_mem_cells hS hL)).symm

/-- The strands of `F_i^n`, numbered from the left, satisfy the relations of the nilHecke ring with
the negatives of their crossings. -/
theorem isNilHecke_blockDown (hQ : Q i i = 0) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    IsNilHecke (blockDot (wordHom k α h Q [(-1, i, n)] lam mu hw) (-1) i [] [] n)
      (fun r => -blockCross (wordHom k α h Q [(-1, i, n)] lam mu hw) (-1) i [] [] n r) n := by
  obtain ⟨nu, rfl⟩ : ∃ nu, wtUp α i nu n = lam := ⟨lam - n • α i, by rw [wtUp_eq]; abel⟩
  obtain rfl : nu = mu := by
    rw [← hw, wtUp_eq]; simp [QuantumGroup.Udot.wtDiv]
  have key := isNilHecke_Fb (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) Q
    (fun _ _ _ => Set.subset_union_left) i nu n hQ
  rwa [Fb_eq_divHom i nu n hw] at key

/-- **The divided power `E_i^(n)` does not depend on the numbering of the strands**: let `b` be
`T_{w[1,n]} X_1^{n-1} ⋯ X_{n-1}` for the strands numbered from the right.  Then the idempotent that
`b` gives after the correction of its sign has an image isomorphic to that of `divIdem`. -/
theorem nonempty_iso_divIdem_up (hQ : Q i i = 0) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu)
    {b c : End (wordHom k α h Q [(1, i, n)] lam mu hw)}
    (hb : b = nilLong (fun r => blockCross _ 1 i [] [] n (n - 2 - r)) n *
      nilStair (fun r => blockDot _ 1 i [] [] n (n - 1 - r)) n)
    (hc : c = (-1) ^ n.choose 2 * b) :
    ∃ (he : divIdem k α h Q [(1, i, n)] lam mu hw ≫ divIdem k α h Q [(1, i, n)] lam mu hw =
        divIdem k α h Q [(1, i, n)] lam mu hw) (hc : c ≫ c = c),
      Nonempty (Karoubi.mk _ (divIdem k α h Q [(1, i, n)] lam mu hw) he ≅ Karoubi.mk _ c hc) := by
  subst hb hc
  have hN : IsNilHecke (blockDot (wordHom k α h Q [(1, i, n)] lam mu hw) 1 i [] [] n)
      (blockCross (wordHom k α h Q [(1, i, n)] lam mu hw) 1 i [] [] n) n :=
    isNilHecke_blockUp _ i [] [] n Q (fun _ _ _ => Set.subset_union_left) hQ
      (by simp [word, divHom, plainWord])
  obtain ⟨-, -, h1, h2⟩ := hN.sign_mul_flip
  rw [← divIdem_up n lam mu hw] at h1 h2
  exact exists_karoubi_iso h2 h1

/-- **The divided power `F_i^(n)` does not depend on the numbering of the strands**: let `b` be
`T_{w[1,n]} X_1^{n-1} ⋯ X_{n-1}` for the strands numbered from the left.  Then the idempotent that
`b` gives after the correction of its sign has an image isomorphic to that of `divIdem`. -/
theorem nonempty_iso_divIdem_down (hQ : Q i i = 0) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu)
    {b c : End (wordHom k α h Q [(-1, i, n)] lam mu hw)}
    (hb : b = nilLong (blockCross _ (-1) i [] [] n) n * nilStair (blockDot _ (-1) i [] [] n) n)
    (hc : c = (-1) ^ n.choose 2 * b) :
    ∃ (he : divIdem k α h Q [(-1, i, n)] lam mu hw ≫ divIdem k α h Q [(-1, i, n)] lam mu hw =
        divIdem k α h Q [(-1, i, n)] lam mu hw) (hc : c ≫ c = c),
      Nonempty (Karoubi.mk _ (divIdem k α h Q [(-1, i, n)] lam mu hw) he ≅ Karoubi.mk _ c hc) := by
  subst hb hc
  obtain ⟨-, -, h1, h2⟩ := (isNilHecke_blockDown hQ n lam mu hw).sign_mul_neg
  rw [← divIdem_down n lam mu hw] at h1 h2
  exact exists_karoubi_iso h2 h1

end A

end KacMoody
