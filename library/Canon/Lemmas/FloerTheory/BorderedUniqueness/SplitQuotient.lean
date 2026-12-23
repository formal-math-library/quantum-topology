/-
Chain quotients that are tensor products, and cycles that give homotopy equivalences there.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Split quotients

A complex over the field with two elements with a distinguished set of generators, numbered by
pairs with equal idempotents, has these as a chain quotient when no arrow enters the set from
outside.  The quotient is split when its arrows change one coordinate at a time, by matrices `dA`
and `dR`.  A cycle then gives a chain map between `dA` and `dR`.  A chain map of complexes with
split quotients which acts there on the second coordinate alone by a homotopy equivalence keeps
the cycles that give homotopy equivalences.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsMatrixEquivalence`: homotopy equivalences of matrix complexes.
* `FloerTheory.BorderedUniqueness.IsSplitQuotient`: split quotients.
* `FloerTheory.BorderedUniqueness.HasEquivalenceCycle`: cycles that give homotopy equivalences.

## Main results

* `FloerTheory.BorderedUniqueness.HasEquivalenceCycle.map`: such cycles are kept.
-/

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A B Y Y' X X' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype X] [Fintype X']

/-- The matrix joins only indices with equal idempotents. -/
def IsIdemCompatible (s : A → ZMod 2) (t : B → ZMod 2) (M : Matrix A B (ZMod 2)) : Prop :=
  ∀ a b, s a ≠ t b → M a b = 0

/-- The matrix is a chain map from `(s, dA)` to `(t, dB)` with an inverse up to homotopy, all
within the idempotents. -/
def IsMatrixEquivalence (s : A → ZMod 2) (dA : Matrix A A (ZMod 2)) (t : B → ZMod 2)
    (dB : Matrix B B (ZMod 2)) (M : Matrix A B (ZMod 2)) : Prop :=
  IsIdemCompatible s t M ∧ dA * M = M * dB ∧
    ∃ (K : Matrix B A (ZMod 2)) (h : Matrix A A (ZMod 2)) (k : Matrix B B (ZMod 2)),
      IsIdemCompatible t s K ∧ IsIdemCompatible s s h ∧ IsIdemCompatible t t k ∧
        dB * K = K * dA ∧ M * K = 1 + dA * h + h * dA ∧ K * M = 1 + dB * k + k * dB

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Compatible matrices compose. -/
theorem IsIdemCompatible.mul {C : Type*} [Fintype B] {s : A → ZMod 2} {t : B → ZMod 2}
    {u : C → ZMod 2} {M : Matrix A B (ZMod 2)} {N : Matrix B C (ZMod 2)}
    (hM : IsIdemCompatible s t M) (hN : IsIdemCompatible t u N) :
    IsIdemCompatible s u (M * N) := fun a c hac => Finset.sum_eq_zero fun b _ => by
  by_cases h : s a = t b
  · exact mul_eq_zero_of_right _ (hN b c (h ▸ hac))
  · exact mul_eq_zero_of_left (hM a b h) _

/-- Homotopy equivalences compose. -/
theorem IsMatrixEquivalence.trans {C : Type*} [Fintype C] [DecidableEq C] {s : A → ZMod 2}
    {dA : Matrix A A (ZMod 2)} {t : B → ZMod 2} {dB : Matrix B B (ZMod 2)} {u : C → ZMod 2}
    {dC : Matrix C C (ZMod 2)} {M : Matrix A B (ZMod 2)} {N : Matrix B C (ZMod 2)}
    (hM : IsMatrixEquivalence s dA t dB M) (hN : IsMatrixEquivalence t dB u dC N) :
    IsMatrixEquivalence s dA u dC (M * N) := by
  obtain ⟨hm, cm, K, h, k, hK, hh, hk, cK, e₁, e₂⟩ := hM
  obtain ⟨hn, cn, L, h', k', hL, hh', hk', cL, f₁, f₂⟩ := hN
  refine ⟨hm.mul hn, by rw [← Matrix.mul_assoc, cm, Matrix.mul_assoc M, cn, ← Matrix.mul_assoc],
    L * K, h + M * h' * K, k' + L * k * N, hL.mul hK, ?_, ?_,
    by rw [← Matrix.mul_assoc, cL, Matrix.mul_assoc L, cK, ← Matrix.mul_assoc], ?_, ?_⟩
  · exact fun a b hab => by simp [hh a b hab, (hm.mul hh').mul hK a b hab]
  · exact fun a b hab => by simp [hk' a b hab, (hL.mul hk).mul hn a b hab]
  · calc M * N * (L * K) = M * (N * L) * K := by simp only [Matrix.mul_assoc]
      _ = M * K + (M * dB) * h' * K + M * h' * (dB * K) := by
        rw [f₁]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by
        rw [← cm, cK, e₁]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
  · calc L * K * (M * N) = L * (K * M) * N := by simp only [Matrix.mul_assoc]
      _ = L * N + (L * dB) * k * N + L * k * (dB * N) := by
        rw [e₂]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by
        rw [← cL, cn, f₂]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel

variable {s : A → ZMod 2} {t : Y → ZMod 2} {t' : Y' → ZMod 2}

/-- The generators `e (a, y)` span a chain quotient of `d`, in which `d` is `dA` transposed on the
first coordinate plus `dR` on the second. -/
def IsSplitQuotient (e : {p : A × Y // s p.1 = t p.2} → X) (d : Matrix X X (ZMod 2))
    (dA : Matrix A A (ZMod 2)) (dR : Matrix Y Y (ZMod 2)) : Prop :=
  Function.Injective e ∧ (∀ x, x ∉ Set.range e → ∀ q, d x (e q) = 0) ∧
    ∀ p q, d (e p) (e q) = (if p.1.2 = q.1.2 then dA q.1.1 p.1.1 else 0) +
      (if p.1.1 = q.1.1 then dR p.1.2 q.1.2 else 0)

/-- The matrix of a chain read on the split quotient. -/
def quotientMatrix (e : {p : A × Y // s p.1 = t p.2} → X) (c : X → ZMod 2) :
    Matrix A Y (ZMod 2) :=
  fun a y => if h : s a = t y then c (e ⟨(a, y), h⟩) else 0

/-- Some cycle of `d` is a homotopy equivalence from `dA` to `dR` on the split quotient. -/
def HasEquivalenceCycle (e : {p : A × Y // s p.1 = t p.2} → X) (d : Matrix X X (ZMod 2))
    (dA : Matrix A A (ZMod 2)) (dR : Matrix Y Y (ZMod 2)) : Prop :=
  ∃ c : X → ZMod 2, c ᵥ* d = 0 ∧ IsMatrixEquivalence s dA t dR (quotientMatrix e c)

omit [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype X'] in
/-- A map that acts on the second coordinate alone multiplies the matrices on the right. -/
theorem quotientMatrix_vecMul {e : {p : A × Y // s p.1 = t p.2} → X}
    {e' : {p : A × Y' // s p.1 = t' p.2} → X'} (he : Function.Injective e)
    {F : Matrix X X' (ZMod 2)} {G : Matrix Y Y' (ZMod 2)} (hG : IsIdemCompatible t t' G)
    (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e' q) = 0)
    (hblock : ∀ p q, F (e p) (e' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (c : X → ZMod 2) : quotientMatrix e' (c ᵥ* F) = quotientMatrix e c * G := by
  classical
  ext a y'
  by_cases h : s a = t' y'
  swap
  · simp only [quotientMatrix, dif_neg h, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    split_ifs with hy
    · rw [hG y y' (hy ▸ h), mul_zero]
    · rw [zero_mul]
  simp only [quotientMatrix, dif_pos h, Matrix.mul_apply, vecMul, dotProduct]
  have hsplit : ∑ x, c x * F x (e' ⟨(a, y'), h⟩) = ∑ p, c (e p) * F (e p) (e' ⟨(a, y'), h⟩) := by
    rw [← Finset.sum_image (f := fun x => c x * F x (e' ⟨(a, y'), h⟩)) he.injOn]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    rw [hout x (fun ⟨p, hp⟩ => hx (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)), mul_zero]
  rw [hsplit]
  simp only [hblock]
  set g : A × Y → ZMod 2 := fun p =>
    quotientMatrix e c p.1 p.2 * (if p.1 = a then G p.2 y' else 0) with hg
  calc _ = ∑ p : {p : A × Y // s p.1 = t p.2}, g p.1 :=
        Finset.sum_congr rfl fun p _ => by simp [hg, quotientMatrix, p.2]
    _ = ∑ p : A × Y, g p := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun p : A × Y => s p.1 = t p.2) (by simp)]
        exact Finset.sum_filter_of_ne fun p _ hp => by
          by_contra hne
          simp [hg, quotientMatrix, hne] at hp
    _ = _ := by simp [hg, Fintype.sum_prod_type, mul_ite, quotientMatrix]

/-- **Cycles that give homotopy equivalences are kept** by a chain map acting on the split
quotients by a homotopy equivalence of the second coordinate. -/
theorem HasEquivalenceCycle.map {e : {p : A × Y // s p.1 = t p.2} → X}
    {e' : {p : A × Y' // s p.1 = t' p.2} → X'} (he : Function.Injective e)
    {d : Matrix X X (ZMod 2)} {d' : Matrix X' X' (ZMod 2)} {dA : Matrix A A (ZMod 2)}
    {dR : Matrix Y Y (ZMod 2)} {dR' : Matrix Y' Y' (ZMod 2)} {F : Matrix X X' (ZMod 2)}
    {G : Matrix Y Y' (ZMod 2)} (h : HasEquivalenceCycle e d dA dR) (hF : d * F = F * d')
    (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e' q) = 0)
    (hblock : ∀ p q, F (e p) (e' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (hG : IsMatrixEquivalence t dR t' dR' G) : HasEquivalenceCycle e' d' dA dR' := by
  obtain ⟨c, hc, hM⟩ := h
  refine ⟨c ᵥ* F, ?_, ?_⟩
  · rw [Matrix.vecMul_vecMul, ← hF, ← Matrix.vecMul_vecMul, hc, Matrix.zero_vecMul]
  · rw [quotientMatrix_vecMul he hG.1 hout hblock]
    exact hM.trans hG

end FloerTheory.BorderedUniqueness
