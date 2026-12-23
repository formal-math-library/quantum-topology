import Canon.Lemmas.KashiwaraVergne.Cosimplicial
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# The theorem of Dynkin, Specht and Wever, evaluated in a ring

The Dynkin operator of the free algebra sends a word `y₁ y₂ ⋯ y_d` to the iterated commutator
`[⋯[[y₁, y₂], y₃], ⋯, y_d]` and multiplies a Lie polynomial that is homogeneous of degree `d`
by `d`. Hence the value of such a polynomial at a family `N` of elements of a ring is `1 / d`
times the sum over the words `w` of length `d` of the coefficient of `w` times the iterated
commutator `KV.commWord N w` of the family along `w` (`KV.lift_eq_sum_commWord`).
-/

open GradedCompletion FreeAlgebra

namespace KV

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {Y : Type*}

/-- The empty word is the unit of the free algebra. -/
private theorem basis_nil : basisFreeMonoid K Y (FreeMonoid.ofList []) = 1 := by
  rw [basisFreeMonoid_apply]
  exact map_one _

/-- A word with a last letter `z` is the product of the word before `z` with `z`. -/
private theorem basis_append_singleton (l : List Y) (z : Y) :
    basisFreeMonoid K Y (FreeMonoid.ofList (l ++ [z])) =
      basisFreeMonoid K Y (FreeMonoid.ofList l) * FreeAlgebra.ι K z := by
  rw [FreeMonoid.ofList_append, ← basisFreeMonoid_mul, FreeMonoid.ofList_singleton,
    basisFreeMonoid_apply K Y (FreeMonoid.of z), FreeMonoid.lift_eval_of]

/-- The projection onto the constants kills the non-empty words. -/
private theorem freeCounit_basis_of_ne_nil {l : List Y} (hl : l ≠ []) :
    freeCounit K Y (basisFreeMonoid K Y (FreeMonoid.ofList l)) = 0 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l z ih =>
    rw [basis_append_singleton, freeCounit_mul_ι]
    by_cases h : l = []
    · subst h
      rw [basis_nil, freeCounit_one, one_mul, mul_one, sub_self]
    · rw [ih h, zero_mul, mul_zero, sub_zero]

/-- The iterated commutator along a word with a last letter `z`. -/
private theorem commWord_append_singleton {R : Type*} [Ring R] (N : Y → R) {l : List Y}
    (hl : l ≠ []) (z : Y) :
    commWord N (l ++ [z]) = commWord N l * N z - N z * commWord N l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y w =>
    simp only [List.cons_append, commWord, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The Dynkin operator sends a word to the iterated commutator of its letters, and so its
value at a family of elements of a ring is the iterated commutator of the family along the
word. -/
private theorem lift_freeDynkin_basis {R : Type*} [Ring R] [Algebra K R] (N : Y → R)
    (l : List Y) :
    FreeAlgebra.lift K N (freeDynkin K Y (basisFreeMonoid K Y (FreeMonoid.ofList l))) =
      commWord N l := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [basis_nil, freeDynkin_one, map_zero]
    rfl
  | append_singleton l z ih =>
    rw [basis_append_singleton, freeDynkin_mul_ι, map_add, map_sub, map_mul, map_mul, map_mul,
      FreeAlgebra.lift_ι_apply, ih]
    by_cases h : l = []
    · subst h
      rw [basis_nil, freeCounit_one, map_one, one_mul]
      simp only [commWord, zero_mul, mul_zero, sub_zero, zero_add, List.nil_append,
        List.foldl_nil]
    · rw [freeCounit_basis_of_ne_nil h, map_zero, zero_mul, add_zero,
        commWord_append_singleton N h z]

/-- The Dynkin operator multiplies a Lie polynomial that is homogeneous of degree `d` by `d`. -/
private theorem freeDynkin_of_mem_lieSpan {d : ℕ} {q : FreeAlgebra K Y}
    (hq : q ∈ LieSubalgebra.lieSpan K (FreeAlgebra K Y) (Set.range (FreeAlgebra.ι K)))
    (hd : q ∈ gradedPart K Y d) : freeDynkin K Y q = (d : K) • q := by
  simp only [freeDynkin, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    freeComul_eq_of_mem_lieSpan hq, map_add, TensorProduct.map_tmul, LinearMap.mul'_apply,
    freeEuler_one, freeAntipode_one, mul_zero, zero_add, one_mul,
    freeEuler_of_mem_gradedPart hd]

/-- The value at a family of elements of a ring of the Dynkin operator applied to a polynomial
that is homogeneous of degree `d`, as a sum over the words of length `d`. -/
private theorem lift_freeDynkin_eq_sum [Fintype Y] {R : Type*} [Ring R] [Algebra K R]
    (N : Y → R) {d : ℕ} {q : FreeAlgebra K Y} (hd : q ∈ gradedPart K Y d) :
    FreeAlgebra.lift K N (freeDynkin K Y q) =
      ∑ w : Fin d → Y, (basisFreeMonoid K Y).repr q (FreeMonoid.ofList (List.ofFn w)) •
        commWord N (List.ofFn w) := by
  classical
  rw [gradedPart_eq_span_basis] at hd
  induction hd using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w₀, hw₀, rfl⟩ := hq
    have hl : (FreeMonoid.toList w₀).length = d := hw₀
    have hw : w₀ = FreeMonoid.ofList (FreeMonoid.toList w₀) := rfl
    rw [hw]
    generalize FreeMonoid.toList w₀ = l at hl ⊢
    subst hl
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    rw [Fintype.sum_eq_single l.get]
    · rw [List.ofFn_get, if_pos rfl, one_smul]
      exact lift_freeDynkin_basis N l
    · intro w hw
      rw [if_neg, zero_smul]
      intro h
      exact hw (List.ofFn_injective
        ((FreeMonoid.ofList.injective h).symm.trans (List.ofFn_get l).symm))
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add, map_add, hp, hq]
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  | smul a p _ hp =>
    rw [map_smul, map_smul, hp]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The theorem of Dynkin, Specht and Wever, evaluated in a ring: the value of a homogeneous
Lie polynomial of degree `d` at a family `N` is `1 / d` times the sum over the words of length
`d` of the coefficient times the iterated commutator. -/
theorem lift_eq_sum_commWord [CharZero K] [Fintype Y] {R : Type*} [Ring R] [Algebra K R]
    (N : Y → R) {d : ℕ} {q : FreeAlgebra K Y}
    (hq : q ∈ LieSubalgebra.lieSpan K (FreeAlgebra K Y) (Set.range (FreeAlgebra.ι K)))
    (hd : q ∈ gradedPart K Y d) :
    FreeAlgebra.lift K N q = (d : K)⁻¹ •
      ∑ w : Fin d → Y, (basisFreeMonoid K Y).repr q (FreeMonoid.ofList (List.ofFn w)) •
        commWord N (List.ofFn w) := by
  have h1 := lift_freeDynkin_eq_sum N hd
  rw [freeDynkin_of_mem_lieSpan hq hd, map_smul] at h1
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · -- a constant Lie polynomial is zero
    have h0 : q = 0 := by
      refine (basisFreeMonoid K Y).repr.map_eq_zero_iff.1 (Finsupp.ext fun w => ?_)
      by_cases hw : w = 1
      · rw [hw]
        exact repr_one_of_mem_lieSpan hq
      · exact repr_eq_zero_of_mem_gradedPart hd fun h => hw (FreeMonoid.length_eq_zero.1 h)
    rw [h0, map_zero, Nat.cast_zero, inv_zero, zero_smul]
  · rw [← h1, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hpos.ne'), one_smul]

end KV
