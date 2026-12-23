/-
Equivalences of matrix complexes from those of the parts of each idempotent.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Equivalences by idempotents

A homotopy equivalence can be renumbered, and matrices that join only equal idempotents give a
homotopy equivalence as soon as they do so on the generators of each idempotent.  A step is shown
to be an equivalence on each capped piece, which has the generators of one idempotent.

## Main results

* `FloerTheory.BorderedUniqueness.IsMatrixEquivalence.reindex`: other numberings.
* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_fibres`: the criterion.
-/

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] {s : A → ZMod 2} {t : B → ZMod 2}
  {dA : Matrix A A (ZMod 2)} {dB : Matrix B B (ZMod 2)} {M : Matrix A B (ZMod 2)}

/-- An equivalence read in other numberings of the generators. -/
theorem IsMatrixEquivalence.reindex (h : IsMatrixEquivalence s dA t dB M) (α : A' ≃ A)
    (β : B' ≃ B) :
    IsMatrixEquivalence (s ∘ α) (dA.submatrix α α) (t ∘ β) (dB.submatrix β β)
      (M.submatrix α β) := by
  obtain ⟨hM, hc, K, h₁, k, hK, hh, hk, cK, e₁, e₂⟩ := h
  refine ⟨fun a b => hM _ _, ?_, K.submatrix β α, h₁.submatrix α α, k.submatrix β β,
    fun b a => hK _ _, fun a a' => hh _ _, fun b b' => hk _ _, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, hc]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, cK]
  · simp only [submatrix_mul_equiv, e₁, submatrix_add, Pi.add_apply, submatrix_one_equiv]
  · simp only [submatrix_mul_equiv, e₂, submatrix_add, Pi.add_apply, submatrix_one_equiv]

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
  [DecidableEq B'] in
/-- A product of compatible matrices is computed inside the fibre of the row. -/
theorem mul_apply_eq_sum_fibre {C : Type*} {M₁ : Matrix B A (ZMod 2)} {M₂ : Matrix A C (ZMod 2)}
    (h : IsIdemCompatible t s M₁) (b : B) (c : C) (z : ZMod 2) (hb : t b = z) :
    (M₁ * M₂) b c = ∑ a : {a // s a = z}, M₁ b a.1 * M₂ a.1 c := by
  rw [Matrix.mul_apply]
  rw [← Finset.sum_subtype (p := fun a => s a = z) (Finset.univ.filter fun a => s a = z)
    (fun _ => by simp) fun a => M₁ b a * M₂ a c]
  refine (Finset.sum_filter_of_ne fun a _ ha => ?_).symm
  by_contra hne
  exact ha (by rw [h b a (hb ▸ Ne.symm hne), zero_mul])

/-- **The criterion.**  Compatible matrices that are an equivalence on the fibre of each
idempotent are an equivalence. -/
theorem isMatrixEquivalence_of_fibres (hs : IsIdemCompatible s s dA) (ht : IsIdemCompatible t t dB)
    (hM : IsIdemCompatible s t M)
    (h : ∀ z, IsMatrixEquivalence (fun _ : {a // s a = z} => z)
      (dA.submatrix Subtype.val Subtype.val) (fun _ : {b // t b = z} => z)
      (dB.submatrix Subtype.val Subtype.val) (M.submatrix Subtype.val Subtype.val)) :
    IsMatrixEquivalence s dA t dB M := by
  choose hc hcomm K h₁ k hK hh hk cK e₁ e₂ using h
  let K' : Matrix B A (ZMod 2) := fun b a =>
    if e : s a = t b then K (t b) ⟨b, rfl⟩ ⟨a, e⟩ else 0
  let h' : Matrix A A (ZMod 2) := fun a a' =>
    if e : s a' = s a then h₁ (s a) ⟨a, rfl⟩ ⟨a', e⟩ else 0
  let k' : Matrix B B (ZMod 2) := fun b b' =>
    if e : t b' = t b then k (t b) ⟨b, rfl⟩ ⟨b', e⟩ else 0
  have hK' : IsIdemCompatible t s K' := fun b a hne => dif_neg (Ne.symm hne)
  have hh' : IsIdemCompatible s s h' := fun a a' hne => dif_neg (Ne.symm hne)
  have hk' : IsIdemCompatible t t k' := fun b b' hne => dif_neg (Ne.symm hne)
  have vK : ∀ z (b : {b // t b = z}) (a : {a // s a = z}), K' b.1 a.1 = K z b a := by
    rintro z ⟨b, rfl⟩ ⟨a, ha⟩
    exact dif_pos ha
  have vh : ∀ z (a a' : {a // s a = z}), h' a.1 a'.1 = h₁ z a a' := by
    rintro z ⟨a, rfl⟩ ⟨a', ha⟩
    exact dif_pos ha
  have vk : ∀ z (b b' : {b // t b = z}), k' b.1 b'.1 = k z b b' := by
    rintro z ⟨b, rfl⟩ ⟨b', hb⟩
    exact dif_pos hb
  refine ⟨hM, ?_, K', h', k', hK', hh', hk', ?_, ?_, ?_⟩
  · ext a b
    by_cases hab : s a = t b
    · rw [mul_apply_eq_sum_fibre hs a b (s a) rfl, mul_apply_eq_sum_fibre hM a b (s a) rfl]
      exact congrFun (congrFun (hcomm (s a)) ⟨a, rfl⟩) ⟨b, hab.symm⟩
    · rw [(hs.mul hM) a b hab, (hM.mul ht) a b hab]
  · ext b a
    by_cases hab : t b = s a
    · rw [mul_apply_eq_sum_fibre ht b a (t b) rfl, mul_apply_eq_sum_fibre hK' b a (t b) rfl]
      have := congrFun (congrFun (cK (t b)) ⟨b, rfl⟩) ⟨a, hab.symm⟩
      simp only [Matrix.mul_apply, submatrix_apply] at this
      simp only [fun y : {y // t y = t b} => vK (t b) y ⟨a, hab.symm⟩,
        fun x : {x // s x = t b} => vK (t b) ⟨b, rfl⟩ x]
      exact this
    · rw [(ht.mul hK') b a hab, (hK'.mul hs) b a hab]
  · ext a a'
    by_cases hab : s a = s a'
    · simp only [Matrix.add_apply]
      rw [mul_apply_eq_sum_fibre hM a a' (s a) rfl, mul_apply_eq_sum_fibre hs a a' (s a) rfl,
        mul_apply_eq_sum_fibre hh' a a' (s a) rfl]
      have := congrFun (congrFun (e₁ (s a)) ⟨a, rfl⟩) ⟨a', hab.symm⟩
      simp only [Matrix.mul_apply, submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Subtype.mk.injEq] at this
      simp only [Matrix.one_apply, fun x : {x // s x = s a} => vh (s a) x ⟨a', hab.symm⟩,
        fun x : {x // s x = s a} => vh (s a) ⟨a, rfl⟩ x,
        fun y : {y // t y = s a} => vK (s a) y ⟨a', hab.symm⟩]
      exact this
    · simp only [Matrix.add_apply]
      rw [(hM.mul hK') a a' hab, (hs.mul hh') a a' hab, (hh'.mul hs) a a' hab, add_zero, add_zero,
        one_apply_ne (fun h => hab (congrArg s h))]
  · ext b b'
    by_cases hab : t b = t b'
    · simp only [Matrix.add_apply]
      rw [mul_apply_eq_sum_fibre hK' b b' (t b) rfl, mul_apply_eq_sum_fibre ht b b' (t b) rfl,
        mul_apply_eq_sum_fibre hk' b b' (t b) rfl]
      have := congrFun (congrFun (e₂ (t b)) ⟨b, rfl⟩) ⟨b', hab.symm⟩
      simp only [Matrix.mul_apply, submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Subtype.mk.injEq] at this
      simp only [Matrix.one_apply, fun y : {y // t y = t b} => vk (t b) y ⟨b', hab.symm⟩,
        fun y : {y // t y = t b} => vk (t b) ⟨b, rfl⟩ y,
        fun x : {x // s x = t b} => vK (t b) ⟨b, rfl⟩ x]
      exact this
    · simp only [Matrix.add_apply]
      rw [(hK'.mul hM) b b' hab, (ht.mul hk') b b' hab, (hk'.mul ht) b b' hab, add_zero, add_zero,
        one_apply_ne (fun h => hab (congrArg t h))]

end FloerTheory.BorderedUniqueness
