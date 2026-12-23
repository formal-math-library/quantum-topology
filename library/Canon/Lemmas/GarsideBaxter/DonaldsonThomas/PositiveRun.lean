import Canon.Cluster.DonaldsonThomas
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ExchangeableBlock
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Origin
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Mutation runs as positive rational functions

A run of mutations is given by quotients of polynomials with rational coefficients that are
positive at the positive points; so two runs that agree at the positive points of `ℝ` agree
outside the zeros of a non-zero polynomial, over every field of characteristic zero.  A run can be
undone at positive points and commutes with relabelling.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.IsPositiveRational`: a positive rational function, in every field.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isPositiveRational_run`: the coordinates after a run.
* `GarsideBaxter.DonaldsonThomas.IsPositiveRational.exists_eq_of_pos`: identities from positive
  points.
* `GarsideBaxter.DonaldsonThomas.xMutationRun_reverse`, `xMutationRun_map`: inverse, relabelling.
-/

open Cluster MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [DecidableEq I]

/-- The run along a concatenation. -/
theorem xMutationRun_append {K : Type*} [Field K] (ε : Matrix I I ℤ) (ks ls : List I) (x : I → K) :
    xMutationRun ε (ks ++ ls) x =
      xMutationRun (ks.foldl (matrixMutation id) ε) ls (xMutationRun ε ks x) := by
  induction ks generalizing ε x with
  | nil => rfl
  | cons k ks ih => simp [xMutationRun, ih]

/-- A run keeps positive points positive. -/
theorem xMutationRun_pos (ks : List I) :
    ∀ (ε : Matrix I I ℤ) {x : I → ℝ}, (∀ i, 0 < x i) → ∀ i, 0 < xMutationRun ε ks x i := by
  induction ks with
  | nil => exact fun _ _ h => h
  | cons k ks ih => exact fun ε _ h => ih _ fun i => xMutationValue_pos ε k h i

/-- The mutation at the same index in the mutated seed undoes a mutation of a positive point. -/
theorem xMutationValue_mutation (ε : Matrix I I ℤ) (k : I) {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    xMutationValue (matrixMutation id ε k) k (xMutationValue ε k x) = x := by
  funext i
  by_cases hi : i = k
  · simp [xMutationValue, hi]
  · have ha : (0 : ℝ) < 1 + x k ^ (-Int.sign (ε i k)) := by
      have := zpow_pos (hx k) (-Int.sign (ε i k))
      linarith
    simp only [xMutationValue, hi, if_false, if_true,
      matrixMutation_of_eq id ε k i k (.inr rfl), Int.sign_neg, neg_neg, inv_zpow', mul_assoc,
      ← zpow_add₀ ha.ne', neg_add_cancel, zpow_zero, mul_one]

/-- A run is undone by the mutations in the opposite order. -/
theorem xMutationRun_reverse (ks : List I) :
    ∀ (ε : Matrix I I ℤ) {x : I → ℝ}, (∀ i, 0 < x i) →
      xMutationRun (ks.foldl (matrixMutation id) ε) ks.reverse (xMutationRun ε ks x) = x := by
  induction ks with
  | nil => exact fun _ _ _ => rfl
  | cons k ks ih =>
    intro ε x hx
    rw [List.reverse_cons, List.foldl_cons, xMutationRun, xMutationRun_append,
      foldl_matrixMutation_reverse,
      ih _ fun i => xMutationValue_pos ε k hx i]
    exact xMutationValue_mutation ε k hx

section Relabel

variable {I' : Type*} [DecidableEq I'] (ρ : I ≃ I')

/-- A run of relabelled mutations gives the relabelled matrix. -/
theorem foldl_matrixMutation_map (ks : List I) (ε : Matrix I I ℤ) :
    (ks.map ρ).foldl (matrixMutation id) (Matrix.reindex ρ ρ ε) =
      Matrix.reindex ρ ρ (ks.foldl (matrixMutation id) ε) := by
  ext i j
  obtain ⟨i, rfl⟩ := ρ.surjective i
  obtain ⟨j, rfl⟩ := ρ.surjective j
  exact (congrFun (congrFun (submatrix_foldl_matrixMutation ρ.injective _ ks) i) j).trans
    (by simp)

/-- A run commutes with relabelling. -/
theorem xMutationRun_map {K : Type*} [Field K] (ks : List I) (ε : Matrix I I ℤ) (x : I → K) :
    xMutationRun (Matrix.reindex ρ ρ ε) (ks.map ρ) (x ∘ ρ.symm) =
      xMutationRun ε ks x ∘ ρ.symm := by
  funext i
  obtain ⟨i, rfl⟩ := ρ.surjective i
  rw [xMutationRun_comp ρ.injective]
  simp [Function.comp_assoc]

/-- A tropical run commutes with relabelling. -/
theorem tropicalXRun_map (ks : List I) (ε : Matrix I I ℤ) (x : I → ℤ) :
    tropicalXRun (Matrix.reindex ρ ρ ε) (ks.map ρ) (x ∘ ρ.symm) =
      tropicalXRun ε ks x ∘ ρ.symm := by
  funext i
  obtain ⟨i, rfl⟩ := ρ.surjective i
  rw [tropicalXRun_comp ρ.injective]
  simp [Function.comp_assoc]

end Relabel

variable {I : Type*}

/-- A non-zero polynomial has a non-zero value on a product of infinite sets of real numbers. -/
theorem exists_mem_aeval_ne_zero {q : MvPolynomial I ℚ} (hq : q ≠ 0) (s : I → Set ℝ)
    (hs : ∀ i, (s i).Infinite) : ∃ y : I → ℝ, (∀ i, y i ∈ s i) ∧ aeval y q ≠ 0 := by
  by_contra! hall
  refine hq (MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective ?_)
  rw [map_zero]
  refine MvPolynomial.funext_set s hs fun y hy => ?_
  rw [map_zero, eval_map, ← aeval_def]
  exact hall y fun i => hy i (Set.mem_univ i)

/-- A function, given in every field of characteristic zero, is a quotient of polynomials that
are positive at the positive points, where such a polynomial does not vanish. -/
def IsPositiveRational (f : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K) : Prop :=
  ∃ q N D : MvPolynomial I ℚ,
    (∀ x : I → ℝ, (∀ i, 0 < x i) → 0 < aeval x q ∧ 0 < aeval x N ∧ 0 < aeval x D) ∧
    ∀ (K : Type) [Field K] [CharZero K] (x : I → K), aeval x q ≠ 0 →
      aeval x N ≠ 0 ∧ aeval x D ≠ 0 ∧ f K x = aeval x N / aeval x D

namespace IsPositiveRational

variable {f g : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K}

/-- The constant one. -/
theorem one : IsPositiveRational (I := I) fun _ _ _ _ => 1 :=
  ⟨1, 1, 1, fun _ _ => by simp, fun _ _ _ _ _ => by simp⟩

/-- The coordinates. -/
theorem coord (i : I) : IsPositiveRational fun _ _ _ x => x i :=
  ⟨X i, X i, 1, fun _ hx => by simp [hx i], fun _ _ _ _ h => by simpa using h⟩

/-- The inverse. -/
theorem inv (hf : IsPositiveRational f) :
    IsPositiveRational fun K _ _ x => (f K x)⁻¹ := by
  obtain ⟨q, N, D, hpos, hval⟩ := hf
  exact ⟨q, D, N, fun x hx => ⟨(hpos x hx).1, (hpos x hx).2.2, (hpos x hx).2.1⟩,
    fun K _ _ x h => ⟨(hval K x h).2.1, (hval K x h).1,
      (congrArg (·⁻¹) (hval K x h).2.2).trans (inv_div _ _)⟩⟩

/-- The product. -/
theorem mul (hf : IsPositiveRational f) (hg : IsPositiveRational g) :
    IsPositiveRational fun K _ _ x => f K x * g K x := by
  obtain ⟨q, N, D, hpos, hval⟩ := hf
  obtain ⟨q', N', D', hpos', hval'⟩ := hg
  refine ⟨q * q', N * N', D * D', fun x hx => ?_, fun K _ _ x h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hpos x hx
    obtain ⟨h1', h2', h3'⟩ := hpos' x hx
    simp only [map_mul]
    exact ⟨mul_pos h1 h1', mul_pos h2 h2', mul_pos h3 h3'⟩
  · rw [map_mul, mul_ne_zero_iff] at h
    obtain ⟨h2, h3, h4⟩ := hval K x h.1
    obtain ⟨h2', h3', h4'⟩ := hval' K x h.2
    simp only [map_mul, h4, h4']
    exact ⟨mul_ne_zero h2 h2', mul_ne_zero h3 h3', div_mul_div_comm _ _ _ _⟩

/-- The sum. -/
theorem add (hf : IsPositiveRational f) (hg : IsPositiveRational g) :
    IsPositiveRational fun K _ _ x => f K x + g K x := by
  obtain ⟨q, N, D, hpos, hval⟩ := hf
  obtain ⟨q', N', D', hpos', hval'⟩ := hg
  refine ⟨q * q' * (N * D' + D * N'), N * D' + D * N', D * D', fun x hx => ?_,
    fun K _ _ x h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hpos x hx
    obtain ⟨h1', h2', h3'⟩ := hpos' x hx
    simp only [map_mul, map_add]
    have hN := add_pos (mul_pos h2 h3') (mul_pos h3 h2')
    exact ⟨mul_pos (mul_pos h1 h1') hN, hN, mul_pos h3 h3'⟩
  · rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at h
    obtain ⟨h2, h3, h4⟩ := hval K x h.1.1
    obtain ⟨h2', h3', h4'⟩ := hval' K x h.1.2
    refine ⟨h.2, by simp [h3, h3'], ?_⟩
    simp only [map_mul, map_add, h4, h4']
    rw [div_add_div _ _ h3 h3']

/-- An integral power. -/
theorem zpow (hf : IsPositiveRational f) :
    ∀ n : ℤ, IsPositiveRational fun K _ _ x => f K x ^ n := by
  have hnat : ∀ n : ℕ, IsPositiveRational fun K _ _ x => f K x ^ n := fun n => by
    induction n with
    | zero => simpa using one
    | succ n ih => simpa [pow_succ] using ih.mul hf
  rintro (n | n)
  · simpa using hnat n
  · simpa using (hnat (n + 1)).inv

/-- Two such functions that agree at the positive points agree outside the zeros of a polynomial. -/
theorem exists_eq_of_pos (hf : IsPositiveRational f) (hg : IsPositiveRational g)
    (h : ∀ x : I → ℝ, (∀ i, 0 < x i) → f ℝ x = g ℝ x) :
    ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      aeval x q ≠ 0 → f K x = g K x := by
  obtain ⟨q, N, D, hpos, hval⟩ := hf
  obtain ⟨q', N', D', hpos', hval'⟩ := hg
  have hzero : N * D' - N' * D = 0 := by
    by_contra hne
    obtain ⟨x, hx', hxne⟩ :=
      exists_mem_aeval_ne_zero hne (fun _ => Set.Ioi (0 : ℝ)) fun _ => Set.Ioi_infinite 0
    obtain ⟨h1, -, h3⟩ := hpos x hx'
    obtain ⟨h1', -, h3'⟩ := hpos' x hx'
    have he := h x hx'
    rw [(hval ℝ x h1.ne').2.2, (hval' ℝ x h1'.ne').2.2, div_eq_div_iff h3.ne' h3'.ne'] at he
    exact hxne (by rw [map_sub, map_mul, map_mul, he, sub_self])
  refine ⟨q * q', fun h0 => ?_, fun K _ _ x hx => ?_⟩
  · have h1 := (hpos (fun _ => 1) fun _ => one_pos).1
    have h1' := (hpos' (fun _ => 1) fun _ => one_pos).1
    have := congrArg (aeval fun _ : I => (1 : ℝ)) h0
    rw [map_mul, map_zero] at this
    exact (mul_pos h1 h1').ne' this
  · rw [map_mul, mul_ne_zero_iff] at hx
    obtain ⟨-, h3, h4⟩ := hval K x hx.1
    obtain ⟨-, h3', h4'⟩ := hval' K x hx.2
    have he := congrArg (aeval x) hzero
    rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at he
    rw [h4, h4', div_eq_div_iff h3 h3', he]

end IsPositiveRational

variable [DecidableEq I]

/-- The coordinates after a run are positive rational. -/
theorem isPositiveRational_run (ks : List I) :
    ∀ (ε : Matrix I I ℤ) (f : I → ∀ (K : Type) [Field K] [CharZero K], (I → K) → K),
      (∀ j, IsPositiveRational (f j)) → ∀ i,
      IsPositiveRational fun K _ _ x => xMutationRun ε ks (fun j => f j K x) i := by
  induction ks with
  | nil => exact fun _ _ hf => hf
  | cons k ks ih =>
    intro ε f hf i
    refine ih _ (fun j K _ _ x => xMutationValue ε k (fun l => f l K x) j) (fun j => ?_) i
    by_cases hj : j = k
    · simpa [xMutationValue, hj] using (hf k).inv
    · simp only [xMutationValue, hj, if_false]
      exact (hf j).mul ((IsPositiveRational.one.add ((hf k).zpow _)).zpow _)

end GarsideBaxter.DonaldsonThomas
