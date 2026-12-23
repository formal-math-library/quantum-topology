/-
Copies of an element of a Hecke algebra on parallel bundles of strands.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Hecke.Seminormal.UniversalRing
import Canon.Lemmas.Hecke.SkeinDescent

/-!
# Elements on bundles of strands

`HeckeAlgebraB.slot a b N p e` is the element `e` of the Hecke algebra on `l` strands on the
strands `p, …, p + l - 1` of the Hecke algebra on `N` strands, and
`HeckeAlgebraB.bundleProd a b N e p k` is the product of its copies on `k` bundles of `l` strands
from the strand `p` on.  The crossing of the first `m - 1` bundles with the last one, the cable of
the product of the generators on `m` strands, permutes the bundles cyclically, so it commutes with
the product of the copies of `e` on all of them.

* `HeckeAlgebraB.slot`, `HeckeAlgebraB.bundleProd`: the two elements.
* `HeckeAlgebraB.commute_braidHom_blockProd_bundleProd`: the cyclic crossing commutes with the
  product.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R) {l : ℕ}

/-- The element `e` of the Hecke algebra on `l` strands on the strands `p, …, p + l - 1` of the
Hecke algebra on `N` strands; `1` when there are not that many strands. -/
noncomputable def slot (N p : ℕ) (e : HeckeAlgebraB R a b l) : HeckeAlgebraB R a b N :=
  if h : p + l ≤ N then incl a b h (shift a b p e) else 1

/-- In range a slot is the shifted and included element. -/
theorem slot_of_le {N p : ℕ} (h : p + l ≤ N) (e : HeckeAlgebraB R a b l) :
    slot a b N p e = incl a b h (shift a b p e) :=
  dif_pos h

/-- A slot of a generator is the shifted generator. -/
theorem slot_T {N p : ℕ} (h : p + l ≤ N) (i : Fin (l - 1)) :
    slot a b N p (T a b i) = T a b ⟨p + i.val, by have := i.isLt; omega⟩ := by
  rw [slot_of_le a b h, shift_T, incl_T]
  rfl

/-- The elements on two bundles without common strands commute. -/
theorem commute_slot {N p q l' : ℕ} (hpq : p + l ≤ q) (x : HeckeAlgebraB R a b l)
    (y : HeckeAlgebraB R a b l') : Commute (slot a b N p x) (slot a b N q y) := by
  by_cases hq : q + l' ≤ N
  · have hp : p + l ≤ N := by omega
    rw [slot_of_le a b hp, slot_of_le a b hq]
    induction x using HeckeAlgebraB.induction_on with
    | scalar r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      exact Algebra.commute_algebraMap_left r _
    | gen i =>
      induction y using HeckeAlgebraB.induction_on with
      | scalar r =>
        rw [AlgHom.commutes (shift a b q), AlgHom.commutes (incl a b hq)]
        exact Algebra.commute_algebraMap_right r _
      | gen j =>
        rw [shift_T, incl_T, shift_T, incl_T]
        refine T_comm a b _ _ ?_
        have := i.isLt
        simp only [Fin.val_castLE, shiftIdx_val]
        omega
      | add y z hy hz =>
        simp only [map_add]
        exact hy.add_right hz
      | mul y z hy hz =>
        simp only [map_mul]
        exact hy.mul_right hz
    | add x z hx hz =>
      simp only [map_add]
      exact hx.add_left hz
    | mul x z hx hz =>
      simp only [map_mul]
      exact hx.mul_left hz
  · rw [slot, slot, dif_neg hq]
    exact Commute.one_right _

/-- A slot of an idempotent is idempotent. -/
theorem isIdempotentElem_slot (N p : ℕ) {e : HeckeAlgebraB R a b l} (he : IsIdempotentElem e) :
    IsIdempotentElem (slot a b N p e) := by
  by_cases h : p + l ≤ N
  · rw [slot_of_le a b h]
    exact (he.map (shift a b p)).map (incl a b h)
  · rw [slot, dif_neg h]
    exact IsIdempotentElem.one

/-- The product of the copies of `e` on `k` bundles of `l` strands from the strand `p` on. -/
noncomputable def bundleProd (N : ℕ) (e : HeckeAlgebraB R a b l) (p : ℕ) :
    ℕ → HeckeAlgebraB R a b N
  | 0 => 1
  | k + 1 => bundleProd N e p k * slot a b N (p + k * l) e

/-- The product over no bundles is one. -/
@[simp]
theorem bundleProd_zero (N p : ℕ) (e : HeckeAlgebraB R a b l) : bundleProd a b N e p 0 = 1 := rfl

/-- The product over one bundle more adds a slot on the right. -/
theorem bundleProd_succ (N p k : ℕ) (e : HeckeAlgebraB R a b l) :
    bundleProd a b N e p (k + 1) = bundleProd a b N e p k * slot a b N (p + k * l) e := rfl

/-- The product over one bundle more also begins with the first slot. -/
theorem bundleProd_succ' (N p k : ℕ) (e : HeckeAlgebraB R a b l) :
    bundleProd a b N e p (k + 1) = slot a b N p e * bundleProd a b N e (p + l) k := by
  induction k with
  | zero => simp [bundleProd_succ]
  | succ k ih =>
    rw [bundleProd_succ, ih, bundleProd_succ a b N (p + l), mul_assoc,
      show p + (k + 1) * l = p + l + k * l by ring]

/-- An element on a bundle before the bundles of a product commutes with the product. -/
theorem commute_slot_bundleProd {N p q : ℕ} (hpq : p + l ≤ q) (k : ℕ)
    (x e : HeckeAlgebraB R a b l) : Commute (slot a b N p x) (bundleProd a b N e q k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih => exact ih.mul_right (commute_slot a b (by omega) x e)

/-- A product of copies of an idempotent on disjoint bundles is idempotent. -/
theorem isIdempotentElem_bundleProd (N p : ℕ) {e : HeckeAlgebraB R a b l}
    (he : IsIdempotentElem e) : ∀ k, IsIdempotentElem (bundleProd a b N e p k)
  | 0 => IsIdempotentElem.one
  | k + 1 => by
    rw [bundleProd_succ']
    exact (isIdempotentElem_slot a b N p he).mul_of_commute
      (commute_slot_bundleProd a b le_rfl k e e) (isIdempotentElem_bundleProd N (p + l) he k)

/-- The product of copies of an idempotent absorbs the copy on its first bundle. -/
theorem slot_mul_bundleProd_succ (N p k : ℕ) {e : HeckeAlgebraB R a b l}
    (he : IsIdempotentElem e) :
    slot a b N p e * bundleProd a b N e p (k + 1) = bundleProd a b N e p (k + 1) := by
  rw [bundleProd_succ', ← mul_assoc, (isIdempotentElem_slot a b N p he).eq]

section Braid

variable [Invertible b]

open Braid

/-- The crossing of a cable of `A` strands with a cable of `l` strands carries the element on a
bundle inside the first cable `l` places further. -/
theorem braidHom_blockProd_mul_slot {N A p : ℕ} (hN : A + l ≤ N) (hp : p + l ≤ A)
    (e : HeckeAlgebraB R a b l) :
    braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) A l) * slot a b N p e =
      slot a b N (p + l) e * braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) A l) := by
  rw [slot_of_le a b (show p + l ≤ N by omega), slot_of_le a b (show p + l + l ≤ N by omega)]
  induction e using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | gen i =>
    have hi := i.isLt
    rw [shift_T, shift_T, incl_T, incl_T, ← braidHom_σ a b, ← braidHom_σ a b, ← map_mul,
      ← map_mul]
    congr 1
    have h1 : p + i.val < N - 1 := by omega
    have h2 : p + l + i.val < N - 1 := by omega
    have h := (BraidGroup.σNat_rel N).mul_blockProd (m := A) (n := l) (i := p + i.val)
      (by omega) (by omega)
    rw [← Nat.add_assoc, Nat.add_comm l p, BraidGroup.σNat_of_lt h2,
      BraidGroup.σNat_of_lt h1] at h
    exact h.symm
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- The crossing of a cable of `A` strands with a cable of `l` strands carries the element on the
second cable to the first `l` places. -/
theorem braidHom_blockProd_mul_slot_last {N A : ℕ} (hN : A + l ≤ N)
    (e : HeckeAlgebraB R a b l) :
    braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) A l) * slot a b N A e =
      slot a b N 0 e * braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) A l) := by
  rw [slot_of_le a b hN, slot_of_le a b (show 0 + l ≤ N by omega)]
  induction e using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | gen i =>
    have hi := i.isLt
    rw [shift_T, shift_T, incl_T, incl_T, ← braidHom_σ a b, ← braidHom_σ a b, ← map_mul,
      ← map_mul]
    congr 1
    have h1 : A + i.val < N - 1 := by omega
    have h2 : i.val < N - 1 := by omega
    have h := (BraidGroup.σNat_rel N).mul_blockProd' (m := A) (n := l) (i := i.val)
      (by omega) (by omega)
    rw [BraidGroup.σNat_of_lt h2, BraidGroup.σNat_of_lt h1] at h
    refine Eq.trans h.symm ?_
    congr 2
    exact Fin.ext (by simp)
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- **The cyclic crossing of the bundles commutes with the product of the copies of an element on
all of them.** -/
theorem commute_braidHom_blockProd_bundleProd {N : ℕ} (k : ℕ) (hN : (k + 1) * l ≤ N)
    (e : HeckeAlgebraB R a b l) :
    Commute (braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l))
      (bundleProd a b N e 0 (k + 1)) := by
  set X := braidHom a b N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l) with hX
  have hkl : k * l + l ≤ N := by rw [← Nat.succ_mul]; exact hN
  have hmove : ∀ j, j ≤ k →
      X * bundleProd a b N e 0 j = bundleProd a b N e l j * X := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : j * l + l ≤ k * l := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right l hj
      rw [bundleProd_succ, bundleProd_succ, ← mul_assoc, ih (by omega), mul_assoc, hX,
        braidHom_blockProd_mul_slot a b hkl (by omega), ← hX, ← mul_assoc, Nat.zero_add,
        Nat.add_comm (j * l) l]
  refine Eq.trans ?_ (show bundleProd a b N e 0 (k + 1) * X = _ from rfl)
  rw [bundleProd_succ a b N 0 k, Nat.zero_add, ← mul_assoc, hmove k le_rfl, mul_assoc, hX,
    braidHom_blockProd_mul_slot_last a b hkl, ← hX, ← mul_assoc]
  congr 1
  have h1 := bundleProd_succ' a b N 0 k e
  have h2 := bundleProd_succ a b N 0 k e
  rw [Nat.zero_add] at h1 h2
  rw [← h2, h1]
  exact (commute_slot_bundleProd a b (Nat.zero_add l).le k e e).symm.eq

end Braid

end HeckeAlgebraB
