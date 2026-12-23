/-
The crossing count of a product of two braids.
-/
import Canon.Export.FiniteType.CrossingCount
import Canon.Lemmas.Braid.PureGenerators

/-!
# Crossing counts of products and of pure braids

The crossing count of a braid for a colouring of its strands (`Export.crossingCount`) is computed on
any word for the braid, and in a product the second factor sees the colours that the first factor
has carried to its end. On pure braids, where the colours return to their places, the count is
additive, and the full twist of two strands counts two for the pair of their colours.
-/

namespace Published2.PureBraid

open Braid BraidGroup Export

variable {n : ℕ} {κ : Type*}

/-- The crossing count is the weighted exponent sum of any word for the braid. -/
theorem crossingCount_mk [DecidableEq κ] (w : List (Fin (n - 1) × Bool)) (f : Fin n → κ)
    (z : Sym2 κ) : crossingCount (mk n (FreeGroup.mk w)) f z =
      weightedExponent (fun x y => if s(x, y) = z then 1 else 0) w f := by
  have h := (BraidGroup.mk_surjective n (mk n (FreeGroup.mk w))).choose_spec
  rw [← FreeGroup.mk_toWord (x := Exists.choose _)] at h
  rw [crossingCount, weightedExponent_congr _ h f]
  congr!

/-- In a product the second factor sees the colours carried through the first. -/
theorem crossingCount_mul (a b : BraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (a * b) f z = crossingCount a f z + crossingCount b (f ∘ toPerm n a) z := by
  classical
  obtain ⟨x, rfl⟩ := mk_surjective n a
  obtain ⟨y, rfl⟩ := mk_surjective n b
  rw [← map_mul, ← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y),
    FreeGroup.mul_mk, crossingCount_mk, crossingCount_mk, crossingCount_mk,
    weightedExponent_append, strandPerm_eq_toPerm_inv, inv_inv]

/-- The crossing count is additive on products whose first factor is a pure braid. -/
theorem crossingCount_mul_of_mem {a : BraidGroup n} (ha : a ∈ PureBraidGroup n) (b : BraidGroup n)
    (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (a * b) f z = crossingCount a f z + crossingCount b f z := by
  rw [crossingCount_mul, MonoidHom.mem_ker.1 ha]
  rfl

/-- The trivial braid has no crossings. -/
theorem crossingCount_one (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (1 : BraidGroup n) f z = 0 := by
  have h := crossingCount_mul_of_mem (one_mem (PureBraidGroup n)) 1 f z
  rw [mul_one] at h
  omega

/-- The crossing count of a conjugate of a pure braid: the conjugating braid only carries the
colours. -/
theorem crossingCount_conj {a : BraidGroup n} (ha : a ∈ PureBraidGroup n) (g : BraidGroup n)
    (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (g * a * g⁻¹) f z = crossingCount a (f ∘ toPerm n g) z := by
  have h := crossingCount_mul g g⁻¹ f z
  rw [mul_inv_cancel, crossingCount_one] at h
  rw [mul_assoc, crossingCount_mul, crossingCount_mul_of_mem ha]
  omega

/-- The full twist of two strands counts two for the pair of their colours. -/
theorem crossingCount_A_of_lt [DecidableEq κ] {i j : Fin n} (h : i < j) (f : Fin n → κ)
    (z : Sym2 κ) :
    crossingCount (PureBraidGroup.A i j) f z = if s(f i, f j) = z then 2 else 0 := by
  refine PureBraidGroup.A_induction
    (C := fun i j x => x ∈ PureBraidGroup n ∧
      ∀ f : Fin n → κ, crossingCount x f z = if s(f i, f j) = z then 2 else 0)
    (fun i => ⟨PureBraidGroup.σ_sq_mem i, fun f => ?_⟩)
    (fun i j hij hj x hx => ⟨(PureBraidGroup.instNormal n).conj_mem _ hx.1 _, fun f => ?_⟩) h
    |>.2 f
  · have h1 : σ i ^ 2 = mk n (FreeGroup.mk [(i, true), (i, true)]) := by
      rw [sq]; rfl
    rw [h1, crossingCount_mk]
    simp only [weightedExponent, Function.comp_apply, BraidGroup.adjSwap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, if_true, add_zero]
    rw [Sym2.eq_swap (a := f ⟨i.val + 1, _⟩)]
    split_ifs <;> rfl
  · rw [crossingCount_conj hx.1, hx.2]
    have h2 : toPerm n (σ ⟨j.val, by omega⟩) = Equiv.swap j ⟨j.val + 1, hj⟩ := rfl
    rw [h2, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hij.ne]
    exact fun e => absurd (congrArg Fin.val e) (by simp; omega)

end Published2.PureBraid
