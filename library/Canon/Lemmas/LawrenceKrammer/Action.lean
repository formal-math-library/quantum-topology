import Canon.Lemmas.Garside.ArtinDelta
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.List.FinRange
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Lawrence–Krammer generators as linear maps

The formula of Bigelow's Theorem 4.1 defines, for every generator index `i`, a linear
endomorphism `LawrenceKrammer.act q t i` of the free module on `ℕ × ℕ`: a basis vector `(j, k)`
with `j < k` goes to `LawrenceKrammer.column q t i j k`, the finitely supported family of the
coefficients of the formula, and the other basis vectors are fixed. This file does not use the
matrices `LawrenceKrammer.genMatrix`; it proves, for these endomorphisms,

* the six rules for the action on basis vectors, in a form suited to rewriting;
* the braid relations and the cubic relation `(σ - 1)(σ + q)(σ + t q²) = 0`;
* that the full twist `(σ_{n-1} ⋯ σ_1)^n` of the source, here the `n`-th power of the product of
  the generators with indices `n - 2, …, 0`, multiplies every basis vector `(j, k)` with
  `j < k < n` by `q^(2n) t²` (`act_fullTwist_single`): it commutes with the generators, it
  multiplies the basis vector `(0, 1)` by this scalar, and every basis vector is the image of
  `(0, 1)` under a product of generators.

The second part transfers these facts to square matrices indexed by the pairs `(j, k)`,
`j < k < n`, whose entries are the coefficients of the columns `column q t i j k`
(`mul_comm_of_column`, `braid_of_column`, `cubic_of_column`, `fullTwist_of_column`). The
matrices `LawrenceKrammer.genMatrix` are of this kind.

The file begins with a fact on families `s 0, …, s m` in a monoid that satisfy Artin's braid
relations: the power `(s m ⋯ s 0) ^ (m + 2)` commutes with every `s i`
(`Garside.ArtinFamily.descProd_pow_mul`).
-/

namespace Garside

variable {M : Type*} [Monoid M] {s : ℕ → M} {m : ℕ}

/-- `s k * ⋯ * s 0 = (s k * ⋯ * s 1) * s 0`. -/
theorem descProd_succ_shift (s : ℕ → M) (k : ℕ) :
    descProd s (k + 1) = descProd (fun i => s (i + 1)) k * s 0 := by
  induction k with
  | zero => simp [descProd]
  | succ k ih => rw [descProd_succ, ih, descProd_succ, mul_assoc]

namespace ArtinFamily

/-- `δ * (s k * ⋯ * s 1) = (s (k - 1) * ⋯ * s 0) * δ` for `k < m`, where
`δ = s (m - 1) * ⋯ * s 0`. -/
theorem descProd_mul_descProd_shift (h : ArtinFamily s m) {k : ℕ} (hk : k < m) :
    descProd s m * descProd (fun i => s (i + 1)) k = descProd s k * descProd s m := by
  induction k with
  | zero => simp [descProd]
  | succ k ih =>
    rw [descProd_succ, ← mul_assoc, h.descProd_mul (by omega) le_rfl, mul_assoc, ih (by omega),
      descProd_succ, mul_assoc]

/-- `δ ^ 2 * s 0 = s m * δ ^ 2`, where `δ = s m * ⋯ * s 0`. -/
theorem descProd_sq_mul (h : ArtinFamily s (m + 1)) :
    descProd s (m + 1) ^ 2 * s 0 = s m * descProd s (m + 1) ^ 2 := by
  have h1 : descProd s (m + 1) * descProd (fun i => s (i + 1)) m =
      descProd s m * descProd s (m + 1) := h.descProd_mul_descProd_shift (by omega)
  have h2 : descProd s (m + 1) = descProd (fun i => s (i + 1)) m * s 0 := descProd_succ_shift s m
  symm
  calc s m * descProd s (m + 1) ^ 2
      = s m * (descProd s (m + 1) * (descProd (fun i => s (i + 1)) m * s 0)) := by
        rw [pow_two, ← h2]
    _ = s m * (descProd s (m + 1) * descProd (fun i => s (i + 1)) m) * s 0 := by
        simp only [mul_assoc]
    _ = s m * (descProd s m * descProd s (m + 1)) * s 0 := by rw [h1]
    _ = descProd s (m + 1) ^ 2 * s 0 := by
        rw [pow_two, descProd_succ]
        simp only [mul_assoc]

/-- The full twist is central: the power `δ ^ (m + 2)` of `δ = s m * ⋯ * s 0` commutes with
`s 0, …, s m`. No cancellation is used. -/
theorem descProd_pow_mul (h : ArtinFamily s (m + 1)) {i : ℕ} (hi : i ≤ m) :
    descProd s (m + 1) ^ (m + 2) * s i = s i * descProd s (m + 1) ^ (m + 2) := by
  have down : ∀ j, j ≤ m → descProd s (m + 1) ^ j * s j = s 0 * descProd s (m + 1) ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [pow_succ, mul_assoc, h.descProd_mul (by omega) le_rfl, ← mul_assoc, ih (by omega),
        mul_assoc]
  have up : ∀ k, k ≤ m →
      descProd s (m + 1) ^ k * s m = s (m - k) * descProd s (m + 1) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hmk : m - k = (m - (k + 1)) + 1 := by omega
      rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc, hmk,
        h.descProd_mul (by omega) le_rfl, mul_assoc]
  have e : m + 2 = (m - i) + (2 + i) := by omega
  calc descProd s (m + 1) ^ (m + 2) * s i
      = descProd s (m + 1) ^ (m - i) * (descProd s (m + 1) ^ 2 *
          (descProd s (m + 1) ^ i * s i)) := by
        rw [e, pow_add, pow_add]
        simp only [mul_assoc]
    _ = descProd s (m + 1) ^ (m - i) * (descProd s (m + 1) ^ 2 * s 0) *
          descProd s (m + 1) ^ i := by
        rw [down i hi]
        simp only [mul_assoc]
    _ = descProd s (m + 1) ^ (m - i) * s m * descProd s (m + 1) ^ 2 *
          descProd s (m + 1) ^ i := by
        rw [h.descProd_sq_mul]
        simp only [mul_assoc]
    _ = s i * descProd s (m + 1) ^ (m + 2) := by
        rw [up (m - i) (by omega), Nat.sub_sub_self hi, e, pow_add, pow_add]
        simp only [mul_assoc]

end ArtinFamily

end Garside

namespace LawrenceKrammer

open Finsupp

variable {R : Type*} [CommRing R] (q t : R)

/-- The image of the basis vector `v_{j,k}` (for `j < k`) under the Artin generator with index
`i`, as a finitely supported family on `ℕ × ℕ`: the six cases of the formula of Theorem 4.1, in
the order: `i = j - 1`; `i = j ≠ k - 1`; `i = k - 1 ≠ j`; `i = k`; `i = j = k - 1`; and the
remaining case, where the vector is fixed. -/
noncomputable def column (i j k : ℕ) : ℕ × ℕ →₀ R :=
  if i + 1 = j then
    Finsupp.single (i, k) q + Finsupp.single (i, j) (q ^ 2 - q) + Finsupp.single (j, k) (1 - q)
  else if i = j ∧ i + 1 ≠ k then
    Finsupp.single (j + 1, k) 1
  else if i + 1 = k ∧ i ≠ j then
    Finsupp.single (j, i) q + Finsupp.single (j, k) (1 - q) -
      Finsupp.single (i, k) ((q ^ 2 - q) * t)
  else if i = k then
    Finsupp.single (j, k + 1) 1
  else if i = j ∧ i + 1 = k then
    Finsupp.single (j, k) (-(t * q ^ 2))
  else
    Finsupp.single (j, k) 1

/-- The endomorphism of the free module on `ℕ × ℕ` given by the generator with index `i`:
the basis vector `(j, k)` with `j < k` goes to `column q t i j k`, the others are fixed. -/
noncomputable def act (i : ℕ) : (ℕ × ℕ →₀ R) →ₗ[R] (ℕ × ℕ →₀ R) :=
  Finsupp.linearCombination R fun p => if p.1 < p.2 then column q t i p.1 p.2 else single p 1

/-- The action of a generator on a basis vector. -/
theorem act_single (i j k : ℕ) :
    act q t i (single (j, k) 1) = if j < k then column q t i j k else single (j, k) 1 := by
  simp [act, linearCombination_single]

/-- A basis vector `(j, k)` with `k ≤ j` is fixed. -/
theorem act_of_not_lt {i j k : ℕ} (h : ¬ j < k) :
    act q t i (single (j, k) 1) = single (j, k) 1 := by
  rw [act_single, if_neg h]

/-- First case: the generator does not meet the pair. -/
theorem act_fix {i j k : ℕ} (h : i + 1 < j ∨ k < i ∨ (j < i ∧ i + 1 < k)) :
    act q t i (single (j, k) 1) = single (j, k) 1 := by
  rw [act_single]
  split_ifs with hjk
  · unfold column
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  · rfl

/-- Second case: `i = j - 1`. -/
theorem act_two {i j k : ℕ} (h : i + 1 = j) (hjk : j < k) :
    act q t i (single (j, k) 1) =
      q • single (i, k) 1 + (q ^ 2 - q) • single (i, i + 1) 1 + (1 - q) • single (i + 1, k) 1 := by
  subst h
  rw [act_single, if_pos hjk]
  unfold column
  rw [if_pos rfl]
  simp only [smul_single, smul_eq_mul, mul_one]

/-- Third case: `i = j ≠ k - 1`. -/
theorem act_three {i j k : ℕ} (h : i = j) (hk : i + 1 < k) :
    act q t i (single (j, k) 1) = single (i + 1, k) 1 := by
  subst h
  rw [act_single, if_pos (by omega)]
  unfold column
  rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩]

/-- Fourth case: `i = k - 1 ≠ j`. -/
theorem act_four {i j k : ℕ} (h : i + 1 = k) (hj : j < i) :
    act q t i (single (j, k) 1) =
      q • single (j, i) 1 + (1 - q) • single (j, i + 1) 1 -
        ((q ^ 2 - q) * t) • single (i, i + 1) 1 := by
  subst h
  rw [act_single, if_pos (by omega)]
  unfold column
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, by omega⟩]
  simp only [smul_single, smul_eq_mul, mul_one]

/-- Fifth case: `i = k`. -/
theorem act_five {i j k : ℕ} (h : i = k) (hjk : j < k) :
    act q t i (single (j, k) 1) = single (j, i + 1) 1 := by
  subst h
  rw [act_single, if_pos hjk]
  unfold column
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- Sixth case: `i = j = k - 1`. -/
theorem act_six {i j k : ℕ} (h : i = j) (hk : i + 1 = k) :
    act q t i (single (j, k) 1) = (-(t * q ^ 2)) • single (i, i + 1) 1 := by
  subst h hk
  rw [act_single, if_pos (by omega)]
  unfold column
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨rfl, rfl⟩]
  simp only [smul_single, smul_eq_mul, mul_one]

/-- The braid relation on a basis vector. -/
theorem act_braid_single (i : ℕ) (p : ℕ × ℕ) :
    act q t i (act q t (i + 1) (act q t i (single p 1))) =
      act q t (i + 1) (act q t i (act q t (i + 1) (single p 1))) := by
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 2 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 2 ∨ i + 2 < k := by omega
    rcases hj with hj | rfl | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [map_add, map_sub, map_smul, act_fix, act_two, act_three,
          act_four, act_five, act_six, Nat.add_assoc, Nat.reduceAdd] <;> module)
  · simp only [act_of_not_lt q t hjk]

/-- Far commutation on a basis vector. -/
theorem act_comm_single {i i' : ℕ} (h : i + 2 ≤ i') (p : ℕ × ℕ) :
    act q t i (act q t i' (single p 1)) = act q t i' (act q t i (single p 1)) := by
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ (i + 1 < j ∧ j < i') ∨ j = i' ∨ j = i' + 1 ∨
        i' + 1 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ (i + 1 < k ∧ k < i') ∨ k = i' ∨ k = i' + 1 ∨
        i' + 1 < k := by omega
    rcases hj with hj | rfl | rfl | hj | rfl | rfl | hj <;>
      rcases hk with hk | rfl | rfl | hk | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [map_add, map_sub, map_smul, act_fix, act_two, act_three,
          act_four, act_five, act_six] <;> module)
  · simp only [act_of_not_lt q t hjk]

/-- The cubic relation `(σ - 1)(σ + q)(σ + t q²) = 0` on a basis vector, in expanded form. -/
theorem act_cubic_single (i : ℕ) (p : ℕ × ℕ) :
    act q t i (act q t i (act q t i (single p 1))) +
        (q + t * q ^ 2 - 1) • act q t i (act q t i (single p 1)) +
        (t * q ^ 3 - q - t * q ^ 2) • act q t i (single p 1) =
      (t * q ^ 3) • single p 1 := by
  obtain ⟨j, k⟩ := p
  by_cases hjk : j < k
  · have hj : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j := by omega
    have hk : k < i ∨ k = i ∨ k = i + 1 ∨ i + 1 < k := by omega
    rcases hj with hj | rfl | rfl | hj <;> rcases hk with hk | rfl | rfl | hk <;>
      first
      | (exfalso; omega)
      | (simp (disch := omega) only [map_add, map_sub, map_smul, act_fix, act_two, act_three,
          act_four, act_five, act_six]
         module)
  · simp only [act_of_not_lt q t hjk]
    module

/-- Two endomorphisms of the free module on `ℕ × ℕ` that agree on the basis vectors are
equal. -/
theorem lhom_ext_one {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (ℕ × ℕ →₀ R) →ₗ[R] M}
    (h : ∀ p, f (single p 1) = g (single p 1)) : f = g := by
  refine Finsupp.lhom_ext fun p r => ?_
  have h1 : (single p r : ℕ × ℕ →₀ R) = r • single p 1 := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, h p]

/-- The braid relation between the endomorphisms of neighbouring generators. -/
theorem act_braid (i : ℕ) :
    act q t i ∘ₗ act q t (i + 1) ∘ₗ act q t i =
      act q t (i + 1) ∘ₗ act q t i ∘ₗ act q t (i + 1) :=
  lhom_ext_one fun p => act_braid_single q t i p

/-- The endomorphisms of generators that are not neighbours commute. -/
theorem act_comm {i i' : ℕ} (h : i + 2 ≤ i') :
    act q t i ∘ₗ act q t i' = act q t i' ∘ₗ act q t i :=
  lhom_ext_one fun p => act_comm_single q t h p

/-- The cubic relation `(σ - 1)(σ + q)(σ + t q²) = 0` satisfied by the endomorphism of a
generator, in expanded form. -/
theorem act_cubic (i : ℕ) :
    act q t i ∘ₗ act q t i ∘ₗ act q t i + (q + t * q ^ 2 - 1) • (act q t i ∘ₗ act q t i) +
        (t * q ^ 3 - q - t * q ^ 2) • act q t i = (t * q ^ 3) • LinearMap.id :=
  lhom_ext_one fun p => act_cubic_single q t i p

open scoped Matrix

/-- The index type of the Lawrence–Krammer matrices: pairs `(j, k)` with `j < k < n`. -/
abbrev Pair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The embedding of the coordinate vectors on pairs `(j, k)`, `j < k < n`, into the free
module on `ℕ × ℕ`. -/
noncomputable def emb (n : ℕ) : (Pair n → R) →ₗ[R] (ℕ × ℕ →₀ R) :=
  Fintype.linearCombination R fun β : Pair n => single ((β.1.1 : ℕ), (β.1.2 : ℕ)) (1 : R)

theorem emb_apply (n : ℕ) (c : Pair n → R) :
    emb n c = ∑ β : Pair n, c β • single ((β.1.1 : ℕ), (β.1.2 : ℕ)) (1 : R) :=
  rfl

/-- The embedding sends the basis vector of a pair `(j, k)` to the basis vector of `(j, k)`. -/
theorem emb_single (n : ℕ) (γ : Pair n) :
    emb n (Pi.single γ (1 : R)) = single ((γ.1.1 : ℕ), (γ.1.2 : ℕ)) 1 := by
  rw [emb, Fintype.linearCombination_apply_single, one_smul]

/-- The coordinates of an embedded vector. -/
theorem emb_apply_apply (n : ℕ) (c : Pair n → R) (β : Pair n) :
    emb n c ((β.1.1 : ℕ), (β.1.2 : ℕ)) = c β := by
  rw [emb_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single β]
  · simp
  · intro γ _ hγ
    have : ((γ.1.1 : ℕ), (γ.1.2 : ℕ)) ≠ ((β.1.1 : ℕ), (β.1.2 : ℕ)) := by
      intro h
      apply hγ
      have h1 := (Prod.mk.injEq _ _ _ _).mp h
      exact Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ β) h

/-- The embedding is injective. -/
theorem emb_injective (n : ℕ) : Function.Injective (emb (R := R) n) := by
  intro c d h
  funext β
  rw [← emb_apply_apply n c β, ← emb_apply_apply n d β, h]

/-- A finitely supported family on `ℕ × ℕ` that vanishes outside the pairs `(j, k)` with
`j < k < n` is the embedding of its restriction. -/
theorem eq_emb_of_support {n : ℕ} (f : ℕ × ℕ →₀ R)
    (hf : ∀ p : ℕ × ℕ, f p ≠ 0 → p.1 < p.2 ∧ p.2 < n) :
    f = emb n fun β => f ((β.1.1 : ℕ), (β.1.2 : ℕ)) := by
  ext ⟨a, b⟩
  by_cases h : a < b ∧ b < n
  · have ha : a < n := by omega
    have := emb_apply_apply (R := R) n (fun β => f ((β.1.1 : ℕ), (β.1.2 : ℕ)))
      ⟨(⟨a, ha⟩, ⟨b, h.2⟩), by simpa using h.1⟩
    simpa using this.symm
  · have h0 : f (a, b) = 0 := by
      by_contra hne
      exact h (hf (a, b) hne)
    rw [h0, emb_apply, Finsupp.finsetSum_apply]
    symm
    apply Finset.sum_eq_zero
    intro γ _
    have : ((γ.1.1 : ℕ), (γ.1.2 : ℕ)) ≠ (a, b) := by
      intro hγ
      have h1 := (Prod.mk.injEq _ _ _ _).mp hγ
      apply h
      have h2 : (γ.1.1 : ℕ) < (γ.1.2 : ℕ) := γ.2
      have h3 := γ.1.2.isLt
      omega
    simp [this]

/-- The image of a basis vector `(j, k)` with `j < k < n` under a generator with index
`i < n - 1` is supported on the pairs `(a, b)` with `a < b < n`. -/
theorem column_support {n i j k : ℕ} (hi : i + 1 < n) (hjk : j < k) (hk : k < n)
    (p : ℕ × ℕ) (hp : column q t i j k p ≠ 0) : p.1 < p.2 ∧ p.2 < n := by
  obtain ⟨a, b⟩ := p
  by_contra hcon
  apply hp
  unfold column
  split_ifs <;>
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply,
      Prod.mk.injEq] <;>
    (repeat rw [if_neg (by omega)]) <;> simp

/-- Two linear maps on the free module on `ℕ × ℕ` that agree on the basis vectors `(c, d)` with
`c < d < n` agree on the embedded coordinate vectors. -/
theorem ext_emb {M : Type*} [AddCommGroup M] [Module R M] {f g : (ℕ × ℕ →₀ R) →ₗ[R] M} (n : ℕ)
    (h : ∀ c d : ℕ, c < d → d < n → f (single (c, d) 1) = g (single (c, d) 1))
    (x : Pair n → R) : f (emb n x) = g (emb n x) := by
  rw [emb_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, map_smul, h _ _ β.2 β.1.2.isLt]

/-! ### The full twist -/

/-- The endomorphisms of the generators satisfy Artin's braid relations in the monoid of
endomorphisms of the free module on `ℕ × ℕ`. -/
theorem artinFamily_act (m : ℕ) : Garside.ArtinFamily (act q t) m where
  comm _ _ hij _ := act_comm q t hij
  braid i _ := by
    rw [mul_assoc, mul_assoc]
    exact act_braid q t i

/-- The product of the generators with indices `k, …, 1, 0`, the last one acting first, sends the
basis vector `(0, 1)` to `-t q²` times the basis vector `(0, k + 1)`. -/
theorem descProd_act_zero_one (k : ℕ) :
    Garside.descProd (act q t) (k + 1) (single (0, 1) 1) =
      (-(t * q ^ 2)) • single (0, k + 1) 1 := by
  induction k with
  | zero =>
    rw [Garside.descProd_succ, Garside.descProd_zero, mul_one]
    exact act_six q t rfl rfl
  | succ k ih =>
    rw [Garside.descProd_succ, Module.End.mul_apply, ih, map_smul, act_five q t rfl (by omega)]

/-- The product of the generators with indices `k - 1, …, 1, 0` sends the basis vector `(0, N)`
to the basis vector `(k, N)`, for `k < N`. -/
theorem descProd_act_zero_top {N k : ℕ} (hk : k < N) :
    Garside.descProd (act q t) k (single (0, N) 1) = single (k, N) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Garside.descProd_succ, Module.End.mul_apply, ih (by omega), act_three q t rfl (by omega)]

/-- The product of the generators with indices `N, …, 1, 0` sends the basis vector `(0, N + 1)`
to `-t q²` times the basis vector `(N, N + 1)`. -/
theorem descProd_act_top (N : ℕ) :
    Garside.descProd (act q t) (N + 1) (single (0, N + 1) 1) =
      (-(t * q ^ 2)) • single (N, N + 1) 1 := by
  rw [Garside.descProd_succ, Module.End.mul_apply, descProd_act_zero_top q t (Nat.lt_succ_self N),
    act_six q t rfl rfl]

/-- The product of the generators with indices `K - 1, …, 1, 0` sends the basis vector
`(j + 1, j + 2)` to `q²` times the basis vector `(j, j + 1)`, for `j + 2 ≤ K`. -/
theorem descProd_act_succ_succ {j K : ℕ} (hK : j + 2 ≤ K) :
    Garside.descProd (act q t) K (single (j + 1, j + 2) 1) = (q ^ 2) • single (j, j + 1) 1 := by
  have h1 : ∀ k, k ≤ j →
      Garside.descProd (act q t) k (single (j + 1, j + 2) 1) = single (j + 1, j + 2) 1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Garside.descProd_succ, Module.End.mul_apply, ih (by omega),
        act_fix q t (Or.inl (by omega))]
  have h2 : Garside.descProd (act q t) (j + 2) (single (j + 1, j + 2) 1) =
      (q ^ 2) • single (j, j + 1) 1 := by
    rw [Garside.descProd_succ, Garside.descProd_succ, Module.End.mul_apply,
      Module.End.mul_apply, h1 j le_rfl]
    simp (disch := omega) only [map_add, map_smul, act_two, act_four, act_five, act_six,
      Nat.add_assoc, Nat.reduceAdd]
    module
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction d with
  | zero => exact h2
  | succ d ih =>
    rw [← add_assoc, Garside.descProd_succ, Module.End.mul_apply, ih (by omega), map_smul,
      act_fix q t (Or.inr (Or.inl (by omega)))]

/-- The `k`-th power of the product of the generators with indices `N - 1, …, 1, 0` sends the
basis vector `(a + k, a + k + 1)` to `q^{2k}` times the basis vector `(a, a + 1)`, when
`a + k + 1 = N`. -/
theorem descProd_act_pow_single {N : ℕ} (k a : ℕ) (h : a + k + 1 = N) :
    (Garside.descProd (act q t) N ^ k) (single (a + k, a + k + 1) 1) =
      (q ^ (2 * k)) • single (a, a + 1) 1 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have e : a + (k + 1) = (a + 1) + k := by omega
    rw [pow_succ', Module.End.mul_apply, e, ih (a + 1) (by omega), map_smul,
      descProd_act_succ_succ q t (by omega), smul_smul]
    congr 1
    ring

/-- The full twist on `N + 2` strands, the power with exponent `N + 2` of the product of the
generators with indices `N, …, 1, 0`, multiplies the basis vector `(0, 1)` by `q^{2(N+2)} t²`. -/
theorem descProd_act_pow_zero_one (N : ℕ) :
    (Garside.descProd (act q t) (N + 1) ^ (N + 2)) (single (0, 1) 1) =
      (q ^ (2 * (N + 2)) * t ^ 2) • single (0, 1) 1 := by
  have h := descProd_act_pow_single q t (N := N + 1) N 0 (by omega)
  simp only [zero_add] at h
  rw [show N + 2 = N + 1 + 1 from rfl, pow_succ, pow_succ, Module.End.mul_apply,
    Module.End.mul_apply, descProd_act_zero_one, map_smul, descProd_act_top, smul_smul, map_smul,
    h, smul_smul]
  congr 1
  ring

/-- The full twist on `n` strands, the `n`-th power of the product of the generators with
indices `n - 2, …, 1, 0`, multiplies the basis vector of every pair `(j, k)` with `j < k < n` by
`q^{2n} t²`: it commutes with these generators, it multiplies the basis vector `(0, 1)` by this
scalar, and the generators with indices `1, …, k - 1` and then `0, …, j - 1` carry `(0, 1)` to
`(j, k)`. -/
theorem act_fullTwist_single {n j k : ℕ} (hjk : j < k) (hk : k < n) :
    (Garside.descProd (act q t) (n - 1) ^ n) (single (j, k) 1) =
      (q ^ (2 * n) * t ^ 2) • single (j, k) 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hc : ∀ i, i ≤ N → ∀ x : ℕ × ℕ →₀ R,
      (Garside.descProd (act q t) (N + 1) ^ (N + 2)) (act q t i x) =
        act q t i ((Garside.descProd (act q t) (N + 1) ^ (N + 2)) x) := fun i hi x =>
    LinearMap.congr_fun ((artinFamily_act q t (N + 1)).descProd_pow_mul hi) x
  have h0 : ∀ k', k' ≤ N →
      (Garside.descProd (act q t) (N + 1) ^ (N + 2)) (single (0, k' + 1) 1) =
        (q ^ (2 * (N + 2)) * t ^ 2) • single (0, k' + 1) 1 := by
    intro k'
    induction k' with
    | zero => intro _; exact descProd_act_pow_zero_one q t N
    | succ k' ih =>
      intro hk'
      rw [← act_five q t (i := k' + 1) (j := 0) rfl (by omega), hc _ hk', ih (by omega), map_smul]
  have key : ∀ j' k', j' < k' → k' ≤ N + 1 →
      (Garside.descProd (act q t) (N + 1) ^ (N + 2)) (single (j', k') 1) =
        (q ^ (2 * (N + 2)) * t ^ 2) • single (j', k') 1 := by
    intro j'
    induction j' with
    | zero =>
      intro k' h1 h2
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      exact h0 k'' (by omega)
    | succ j' ih =>
      intro k' h1 h2
      rw [← act_three q t (i := j') (j := j') (k := k') rfl h1, hc _ (by omega),
        ih k' (by omega) h2, map_smul]
  exact key j k hjk (by omega)

/-! ### Matrices with the columns of the formula -/

section Matrices

open scoped Matrix

variable {q t} {n : ℕ}

/-- A matrix indexed by the pairs `(j, k)`, `j < k < n`, whose entries are the coefficients of
the columns `column q t i j k` is the restriction of the endomorphism `act q t i` to the span of
the basis vectors `(j, k)` with `j < k < n`. -/
theorem act_emb_of_column {i : ℕ} (hi : i + 1 < n) {A : Matrix (Pair n) (Pair n) R}
    (hA : ∀ a b : Pair n, A a b = column q t i b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ)))
    (c : Pair n → R) : act q t i (emb n c) = emb n (A *ᵥ c) := by
  have hcol : ∀ γ : Pair n, act q t i (single ((γ.1.1 : ℕ), (γ.1.2 : ℕ)) 1) =
      emb n fun β => A β γ := by
    intro γ
    have hγ : (γ.1.1 : ℕ) < (γ.1.2 : ℕ) := γ.2
    rw [act_single, if_pos hγ]
    have h := eq_emb_of_support _ (column_support q t hi hγ γ.1.2.isLt)
    simp only [← hA] at h
    exact h
  rw [emb_apply, map_sum]
  simp only [map_smul, hcol]
  simp only [emb_apply, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [mul_comm]

/-- Matrices with the columns of two generators that are not neighbours commute. -/
theorem mul_comm_of_column {i j : ℕ} (hj : j + 1 < n) (h : i + 2 ≤ j)
    {A B : Matrix (Pair n) (Pair n) R}
    (hA : ∀ a b : Pair n, A a b = column q t i b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ)))
    (hB : ∀ a b : Pair n, B a b = column q t j b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ))) :
    A * B = B * A := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [← Matrix.mulVec_mulVec, ← act_emb_of_column (by omega) hA, ← act_emb_of_column hj hB]
  exact LinearMap.congr_fun (act_comm q t h) (emb n c)

/-- Matrices with the columns of two neighbouring generators satisfy the braid relation. -/
theorem braid_of_column {i : ℕ} (hi : i + 2 < n) {A B : Matrix (Pair n) (Pair n) R}
    (hA : ∀ a b : Pair n, A a b = column q t i b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ)))
    (hB : ∀ a b : Pair n, B a b = column q t (i + 1) b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ))) :
    A * B * A = B * A * B := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [← Matrix.mulVec_mulVec, ← act_emb_of_column (by omega) hA, ← act_emb_of_column hi hB]
  exact LinearMap.congr_fun (act_braid q t i) (emb n c)

/-- A matrix `σ` with the columns of a generator satisfies the cubic relation
`(σ - 1)(σ + q)(σ + t q²) = 0`, here in expanded form. -/
theorem cubic_of_column {i : ℕ} (hi : i + 1 < n) {A : Matrix (Pair n) (Pair n) R}
    (hA : ∀ a b : Pair n, A a b = column q t i b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ))) :
    A * A * A + (q + t * q ^ 2 - 1) • (A * A) + (t * q ^ 3 - q - t * q ^ 2) • A =
      (t * q ^ 3) • 1 := by
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_add, map_smul,
    ← Matrix.mulVec_mulVec, ← act_emb_of_column hi hA]
  exact LinearMap.congr_fun (act_cubic q t i) (emb n c)

/-- The product of a family `f 0, …, f (N - 1)` in decreasing order of the indices is the
descending product of any family `s : ℕ → M` that extends it. -/
theorem prod_reverse_ofFn_eq_descProd {M : Type*} [Monoid M] {N : ℕ} (f : Fin N → M) (s : ℕ → M)
    (h : ∀ i : Fin N, s i = f i) : (List.ofFn f).reverse.prod = Garside.descProd s N := by
  induction N with
  | zero => simp [Garside.descProd]
  | succ N ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, Garside.descProd_succ,
      ih (fun i => f i.castSucc) fun i => h i.castSucc]
    congr 1
    exact (h (Fin.last N)).symm

/-- The full twist: for matrices `G 0, …, G (n - 2)` with the columns of the generators, the
`n`-th power of the product `G (n - 2) * ⋯ * G 0` is the scalar matrix `q^{2n} t²`. -/
theorem fullTwist_of_column {G : Fin (n - 1) → Matrix (Pair n) (Pair n) R}
    (hG : ∀ (i : Fin (n - 1)) (a b : Pair n),
      G i a b = column q t i b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ))) :
    (List.ofFn G).reverse.prod ^ n = (q ^ (2 * n) * t ^ 2) • (1 : Matrix (Pair n) (Pair n) R) := by
  rw [prod_reverse_ofFn_eq_descProd G (fun i => if h : i < n - 1 then G ⟨i, h⟩ else 1)
    fun i => dif_pos i.isLt]
  have hs : ∀ k, k < n - 1 → ∀ c : Pair n → R,
      act q t k (emb n c) = emb n ((if h : k < n - 1 then G ⟨k, h⟩ else 1) *ᵥ c) := by
    intro k hk c
    rw [dif_pos hk]
    exact act_emb_of_column (by omega) (hG ⟨k, hk⟩) c
  have hd : ∀ k, k ≤ n - 1 → ∀ c : Pair n → R,
      Garside.descProd (act q t) k (emb n c) =
        emb n (Garside.descProd (fun i => if h : i < n - 1 then G ⟨i, h⟩ else 1) k *ᵥ c) := by
    intro k
    induction k with
    | zero => intro _ c; simp [Garside.descProd]
    | succ k ih =>
      intro hk c
      rw [Garside.descProd_succ, Garside.descProd_succ, Module.End.mul_apply, ih (by omega),
        hs k (by omega), Matrix.mulVec_mulVec]
  have hp : ∀ p : ℕ, ∀ c : Pair n → R,
      (Garside.descProd (act q t) (n - 1) ^ p) (emb n c) =
        emb n ((Garside.descProd (fun i => if h : i < n - 1 then G ⟨i, h⟩ else 1) (n - 1) ^ p)
          *ᵥ c) := by
    intro p
    induction p with
    | zero => intro c; simp
    | succ p ih =>
      intro c
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih, hd _ le_rfl, Matrix.mulVec_mulVec]
  apply Matrix.mulVec_injective
  funext c
  apply emb_injective
  rw [← hp, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
  exact ext_emb (f := Garside.descProd (act q t) (n - 1) ^ n)
    (g := (q ^ (2 * n) * t ^ 2) • LinearMap.id) n
    (fun c d hcd hd => act_fullTwist_single q t hcd hd) c

end Matrices

end LawrenceKrammer
