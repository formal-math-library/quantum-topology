/-
The characteristic map of a trace of one Hecke algebra and juxtaposed elements of given cycle type.
-/
import Canon.Lemmas.Hecke.Seminormal.RowValue
import Canon.Lemmas.LMOV.Cable.Basic
import Canon.Lemmas.LMOV.Congruence.Basic
import Canon.Lemmas.LMOV.Congruence.Shape
import Canon.Lemmas.LMOV.Expansion
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# The characteristic map of a trace

A linear map `φ` on one Hecke algebra over a field, with `φ (x y) = φ (y x)`, is the combination
of the block traces with the values of `φ` at one primitive idempotent of each shape.  If the
block traces of elements on bundles side by side are the characters at given cycle types, times
scalars, then those of their product are the characters at the sum of the types, times the
product of the scalars: the Littlewood–Richardson numbers multiply the characters.

## Main results

* `LMOV.Congruence.trace_eq_sum_blockTrace`: the characteristic map.
* `LMOV.Congruence.blockTrace_bundleTuple`: the block traces of elements side by side.
-/

noncomputable section

namespace LMOV

open Finset MvPolynomial SymmetricFunction

/-- The coefficient of a Schur function in a monomial of power sums is the character. -/
theorem expansionCoeff_eq_symmetricCharacter (μ : ℕ →₀ ℕ) (A : YoungDiagram) :
    expansionCoeff μ A = symmetricCharacter A μ := by
  rw [← schurBasis_repr_prod_powerSum μ A, expansionCoeff, powerSumBasis, Module.Basis.map_repr]
  simp [powerSumEquiv, monomial_eq, map_finsuppProd]

/-- A product of power sums is the combination of the Schur functions with the characters. -/
theorem prod_powerSum_eq_sum_schur {k : ℕ} {μ : ℕ →₀ ℕ} (hμ : Finsupp.weight partWeight μ = k) :
    μ.prod (fun j e => powerSum ℚ (j + 1) ^ e) =
      ∑ A ∈ diagramsOfSize k, symmetricCharacter A μ • schur ℚ A := by
  classical
  set T := μ.prod fun j e => powerSum ℚ (j + 1) ^ e
  conv_lhs => rw [← (schurBasis ℚ).linearCombination_repr T]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := diagramsOfSize k)
    (fun A hA => ?_) (fun A c => c • schurBasis ℚ A) (fun _ _ => zero_smul _ _)]
  · exact sum_congr rfl fun A _ => by rw [schurBasis_repr_prod_powerSum, schurBasis_apply]
  · rw [Finsupp.mem_support_iff, schurBasis_repr_prod_powerSum, symmetricCharacter] at hA
    rw [mem_diagramsOfSize, ← weight_eq_card_of_coeff_ne_zero (right_ne_zero_of_mul hA), hμ]

namespace Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

section Ring

variable {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t)

/-- The primitive idempotent of a chosen tableau of the shape `A`; zero when `A` does not have
`m` cells. -/
def shapeIdem (m : ℕ) (A : YoungDiagram) : HeckeAlgebraB R ((t : R) - 1) t m :=
  open Classical in if h : ∃ U : Std m, U.shape = A then matUnit ht h.choose h.choose else 0

/-- The idempotent of a shape is the matrix unit of a tableau of this shape. -/
theorem exists_shapeIdem_eq {m : ℕ} {A : YoungDiagram} (hA : A.card = m) :
    ∃ U : Std m, U.shape = A ∧ shapeIdem ht m A = matUnit ht U U := by
  obtain ⟨V, hV, -⟩ := exists_std_rowReading A hA
  have h : ∃ U : Std m, U.shape = A := ⟨V, hV⟩
  exact ⟨h.choose, h.choose_spec, by rw [shapeIdem, dif_pos h]⟩

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- A trace takes one value at the matrix units of one shape. -/
theorem trace_matUnit_self {m : ℕ} (φ : HeckeAlgebraB R ((t : R) - 1) t m →ₗ[R] V)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (U : Std m) :
    φ (matUnit ht U U) = φ (shapeIdem ht m U.shape) := by
  obtain ⟨W, hW, e⟩ := exists_shapeIdem_eq ht (Std.card_shape U)
  have e1 := matUnit_mul_matUnit ht (U := U) (V := W) (V' := W) (W := U) hW.symm hW
  have e2 := matUnit_mul_matUnit ht (U := W) (V := U) (V' := U) (W := W) hW hW.symm
  rw [if_pos rfl] at e1 e2
  rw [e, ← e1, hφ, e2]

/-- A trace kills the matrix units off the diagonal. -/
theorem trace_matUnit_of_ne {m : ℕ} (φ : HeckeAlgebraB R ((t : R) - 1) t m →ₗ[R] V)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) {U W : Std m} (h : U ≠ W) :
    φ (matUnit ht U W) = 0 := by
  by_cases hs : U.shape = W.shape
  · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := W) rfl hs
    have e2 := matUnit_mul_matUnit ht (U := U) (V := W) (V' := U) (W := U) hs rfl
    rw [if_pos rfl] at e1
    rw [if_neg h.symm] at e2
    rw [← e1, hφ, e2, map_zero]
  · rw [matUnit_of_shape_ne ht hs, map_zero]

/-- **The characteristic map.** The value of a trace at any element is the sum over the shapes
of its block trace times the value at the idempotent of the shape. -/
theorem trace_eq_sum_blockTrace [DecidableEq YoungDiagram] {m : ℕ}
    (φ : HeckeAlgebraB R ((t : R) - 1) t m →ₗ[R] V) (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    φ x = ∑ A ∈ diagramsOfSize m,
      Matrix.blockTrace (seminormalRep ht m x) Std.shape A • φ (shapeIdem ht m A) := by
  conv_lhs => rw [eq_sum_matUnit ht x]
  simp only [map_sum, map_smul]
  rw [← image_shape_eq_diagramsOfSize m,
    ← sum_fiberwise_of_maps_to (g := Std.shape) fun U hU => mem_image_of_mem _ hU]
  refine sum_congr rfl fun A _ => ?_
  rw [Matrix.blockTrace, sum_smul]
  refine sum_congr (filter_congr fun U _ => Iff.rfl) fun U hU => ?_
  rw [Fintype.sum_eq_single U fun W hW => by
      rw [trace_matUnit_of_ne ht φ hφ hW.symm, smul_zero],
    trace_matUnit_self ht φ hφ U, (mem_filter.1 hU).2]

/-- The block trace at one shape, as a linear map. -/
def blockTraceMap [DecidableEq YoungDiagram] (m : ℕ) (A : YoungDiagram) :
    HeckeAlgebraB R ((t : R) - 1) t m →ₗ[R] R where
  toFun x := Matrix.blockTrace (seminormalRep ht m x) Std.shape A
  map_add' x y := by simp [Matrix.blockTrace, sum_add_distrib]
  map_smul' r x := by simp [Matrix.blockTrace, mul_sum]

/-- The linear block trace, unfolded. -/
theorem blockTraceMap_apply [DecidableEq YoungDiagram] {m : ℕ} (A : YoungDiagram)
    (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    blockTraceMap ht m A x = Matrix.blockTrace (seminormalRep ht m x) Std.shape A := rfl

/-- Block traces of products with a second bundle are traces in the first one. -/
theorem blockTrace_juxt_comm_left [DecidableEq YoungDiagram] {k l : ℕ}
    (u v : HeckeAlgebraB R ((t : R) - 1) t k) (w : HeckeAlgebraB R ((t : R) - 1) t l)
    (A : YoungDiagram) :
    blockTraceMap ht (k + l) A (incl _ _ (Nat.le_add_right k l) (u * v) * shift _ _ k w) =
      blockTraceMap ht (k + l) A (incl _ _ (Nat.le_add_right k l) (v * u) * shift _ _ k w) := by
  rw [map_mul (incl _ _ _), map_mul (incl _ _ _), mul_assoc, blockTraceMap_apply,
    blockTraceMap_apply, blockTrace_seminormalRep_mul_comm, mul_assoc,
    ← (commute_incl_shift _ _ u w).eq, ← mul_assoc]

/-- Block traces of products with a first bundle are traces in the second one. -/
theorem blockTrace_juxt_comm_right [DecidableEq YoungDiagram] {k l : ℕ}
    (u : HeckeAlgebraB R ((t : R) - 1) t k) (v w : HeckeAlgebraB R ((t : R) - 1) t l)
    (A : YoungDiagram) :
    blockTraceMap ht (k + l) A (incl _ _ (Nat.le_add_right k l) u * shift _ _ k (v * w)) =
      blockTraceMap ht (k + l) A (incl _ _ (Nat.le_add_right k l) u * shift _ _ k (w * v)) := by
  rw [map_mul (shift _ _ k), map_mul (shift _ _ k), ← mul_assoc, blockTraceMap_apply,
    blockTraceMap_apply, blockTrace_seminormalRep_mul_comm, ← mul_assoc,
    ← (commute_incl_shift _ _ u w).eq, mul_assoc]

/-- The block trace of two elements side by side is linear in each. -/
def juxtTrace [DecidableEq YoungDiagram] (k l : ℕ) (A : YoungDiagram) :
    HeckeAlgebraB R ((t : R) - 1) t k →ₗ[R] HeckeAlgebraB R ((t : R) - 1) t l →ₗ[R] R :=
  ((LinearMap.mul R (HeckeAlgebraB R ((t : R) - 1) t (k + l))).compl₁₂
    (incl ((t : R) - 1) t (Nat.le_add_right k l)).toLinearMap
    (shift ((t : R) - 1) (t : R) k).toLinearMap).compr₂ (blockTraceMap ht (k + l) A)

/-- The bilinear block trace, unfolded. -/
theorem juxtTrace_apply [DecidableEq YoungDiagram] {k l : ℕ}
    (x : HeckeAlgebraB R ((t : R) - 1) t k) (y : HeckeAlgebraB R ((t : R) - 1) t l)
    (A : YoungDiagram) :
    juxtTrace ht k l A x y = blockTraceMap ht (k + l) A
      (incl _ _ (Nat.le_add_right k l) x * shift _ _ k y) := rfl

/-- **The block traces of two elements side by side.** -/
theorem blockTrace_incl_mul_shift [DecidableEq YoungDiagram] {k l : ℕ}
    (x : HeckeAlgebraB R ((t : R) - 1) t k) (y : HeckeAlgebraB R ((t : R) - 1) t l)
    (A : YoungDiagram) :
    Matrix.blockTrace (seminormalRep ht (k + l)
        (incl _ _ (Nat.le_add_right k l) x * shift _ _ k y)) Std.shape A =
      ∑ α ∈ diagramsOfSize k, ∑ β ∈ diagramsOfSize l,
        Matrix.blockTrace (seminormalRep ht k x) Std.shape α *
          Matrix.blockTrace (seminormalRep ht l y) Std.shape β * (lrNumber α β A : R) := by
  refine Eq.trans (juxtTrace_apply ht x y A).symm ?_
  rw [← LinearMap.flip_apply (juxtTrace ht k l A) x y,
    trace_eq_sum_blockTrace ht ((juxtTrace ht k l A).flip y) fun u v => by
      rw [LinearMap.flip_apply, LinearMap.flip_apply, juxtTrace_apply, juxtTrace_apply,
        blockTrace_juxt_comm_left]]
  refine sum_congr rfl fun α hα => ?_
  rw [LinearMap.flip_apply,
    trace_eq_sum_blockTrace ht (juxtTrace ht k l A (shapeIdem ht k α)) (fun v w => by
      rw [juxtTrace_apply, juxtTrace_apply, blockTrace_juxt_comm_right]) y,
    smul_sum]
  refine sum_congr rfl fun β hβ => ?_
  obtain ⟨U, hU, eU⟩ := exists_shapeIdem_eq ht (mem_diagramsOfSize.1 hα)
  obtain ⟨W, hW, eW⟩ := exists_shapeIdem_eq ht (mem_diagramsOfSize.1 hβ)
  rw [juxtTrace_apply, eU, eW, ← lrIdem, blockTraceMap_apply,
    blockTrace_lrIdem, hU, hW, smul_eq_mul, smul_eq_mul, mul_assoc]

end Ring

section Character

/-- The Schur functions multiply by the Littlewood–Richardson numbers. -/
theorem schur_mul_schur_eq_sum_lrNumber {k l : ℕ} {α β : YoungDiagram} (hα : α.card = k)
    (hβ : β.card = l) :
    schur ℚ α * schur ℚ β = ∑ A ∈ diagramsOfSize (k + l), (lrNumber α β A : ℚ) • schur ℚ A := by
  classical
  have hτ := isTraceFamily_cycleTraceFamily (K := ℚ) (powerSum ℚ)
  have hrow : rowValue (cycleTraceFamily (K := ℚ) (powerSum ℚ)) admissible_one =
      fun j : ℕ => complete ℚ (j : ℤ) :=
    rowValue_cycleTraceFamily_eq_of_newton _ _ (complete_zero ℚ) (succ_mul_complete ℚ)
  have hval : ∀ (n : ℕ) (U : Std n), cycleTraceFamily (K := ℚ) (powerSum ℚ) n
      (matUnit admissible_one U U) = schur ℚ U.shape := fun n U => by
    rw [hτ.apply_matUnit_eq_jtDet admissible_one (U.shape.colLen 0) U le_rfl, hrow]
    exact (JacobiTrudi.map_schur (RingHom.id _) (complete_zero ℚ)
      (fun j => (complete_succ ℚ j).symm) U.shape le_rfl).symm
  obtain ⟨U, hU, -⟩ := exists_shapeIdem_eq (admissible_one (k := ℚ)) hα
  obtain ⟨W, hW, -⟩ := exists_shapeIdem_eq (admissible_one (k := ℚ)) hβ
  rw [← hU, ← hW, ← hval, ← hval, ← hτ.map_juxt,
    trace_eq_sum_blockTrace admissible_one _ (hτ.map_mul_comm (k + l))]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨T, hT, eT⟩ := exists_shapeIdem_eq (admissible_one (k := ℚ)) (mem_diagramsOfSize.1 hA)
  rw [eT, hval, hT, ← lrIdem, blockTrace_lrIdem]

/-- **The Littlewood–Richardson numbers multiply the characters.** -/
theorem sum_symmetricCharacter_mul_lrNumber {k l : ℕ} {μ ν : ℕ →₀ ℕ}
    (hμ : Finsupp.weight partWeight μ = k) (hν : Finsupp.weight partWeight ν = l)
    {A : YoungDiagram} (hA : A.card = k + l) :
    ∑ α ∈ diagramsOfSize k, ∑ β ∈ diagramsOfSize l,
      symmetricCharacter α μ * symmetricCharacter β ν * (lrNumber α β A : ℚ) =
        symmetricCharacter A (μ + ν) := by
  classical
  have h : (μ + ν).prod (fun j e => powerSum ℚ (j + 1) ^ e) =
      ∑ α ∈ diagramsOfSize k, ∑ β ∈ diagramsOfSize l, ∑ B ∈ diagramsOfSize (k + l),
        (symmetricCharacter α μ * symmetricCharacter β ν * (lrNumber α β B : ℚ)) • schur ℚ B := by
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      prod_powerSum_eq_sum_schur hμ, prod_powerSum_eq_sum_schur hν, sum_mul_sum]
    refine sum_congr rfl fun α hα => sum_congr rfl fun β hβ => ?_
    rw [smul_mul_smul_comm, schur_mul_schur_eq_sum_lrNumber (mem_diagramsOfSize.1 hα)
      (mem_diagramsOfSize.1 hβ), smul_sum]
    exact sum_congr rfl fun B _ => smul_smul _ _ _
  rw [← schurBasis_repr_prod_powerSum (μ + ν) A, h]
  simp only [map_sum, map_smul, ← schurBasis_apply, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, sum_ite_eq', mem_diagramsOfSize.2 hA, if_true]

/-- The character at one cycle. -/
theorem cycleCharacter_eq_symmetricCharacter {n : ℕ} (hn : 0 < n) (A : YoungDiagram) :
    cycleCharacter n A = symmetricCharacter A (Finsupp.single (n - 1) 1) := by
  rw [cycleCharacter, schurCoeff, symmetricCharacter, cycleTypeCentralizer,
    Finsupp.prod_single_index (by simp), pow_one, Nat.factorial_one, mul_one,
    Nat.sub_add_cancel hn]

/-- A cycle of length `n` has weight `n`. -/
theorem weight_single_cycle {n : ℕ} (hn : 0 < n) :
    Finsupp.weight partWeight (Finsupp.single (n - 1) 1) = n := by
  simp only [Finsupp.weight_single, one_smul, partWeight]
  omega

end Character

section Tuple

variable {K : Type*} [Field K] [CharZero K] {t : Kˣ} (ht : Admissible t)

/-- Elements on the first `k` bundles of sizes `b`, side by side, multiplied from the left. -/
def bundleTuple (N : ℕ) (b : ℕ → ℕ) (x : ∀ j, HeckeAlgebraB K ((t : K) - 1) t (b j)) (k : ℕ) :
    HeckeAlgebraB K ((t : K) - 1) t N :=
  ((List.range k).map fun j => slot _ _ N (Cable.offset b j) (x j)).prod

omit [CharZero K] in
/-- One bundle more. -/
theorem bundleTuple_succ (N : ℕ) (b : ℕ → ℕ) (x : ∀ j, HeckeAlgebraB K ((t : K) - 1) t (b j))
    (k : ℕ) :
    bundleTuple N b x (k + 1) = bundleTuple N b x k * slot _ _ N (Cable.offset b k) (x k) := by
  simp [bundleTuple, List.range_succ]

omit [CharZero K] in
/-- Bundles side by side in a larger algebra. -/
theorem incl_bundleTuple (b : ℕ → ℕ) (x : ∀ j, HeckeAlgebraB K ((t : K) - 1) t (b j)) :
    ∀ (k : ℕ) {n N : ℕ} (h : n ≤ N), Cable.offset b k ≤ n →
      incl _ _ h (bundleTuple n b x k) = bundleTuple N b x k
  | 0, _, _, h, _ => by simp [bundleTuple]
  | k + 1, n, N, h, hk => by
    have hs : Cable.offset b (k + 1) = Cable.offset b k + b k := by
      simp [Cable.offset, sum_range_succ]
    rw [bundleTuple_succ, bundleTuple_succ, map_mul, incl_bundleTuple b x k h (by omega),
      slot_of_le _ _ (show Cable.offset b k + b k ≤ n by omega),
      slot_of_le _ _ (show Cable.offset b k + b k ≤ N by omega), incl_incl]

/-- **The block traces of elements side by side.** When on every bundle the block traces are a
scalar times the characters at a type, on the product they are the product of the scalars times
the characters at the sum of the types. -/
theorem blockTrace_bundleTuple [DecidableEq YoungDiagram] (b : ℕ → ℕ)
    (x : ∀ j, HeckeAlgebraB K ((t : K) - 1) t (b j)) (c : ℕ → K) (μ : ℕ → ℕ →₀ ℕ) :
    ∀ (k : ℕ), (∀ j < k, Finsupp.weight partWeight (μ j) = b j) →
      (∀ j < k, ∀ A : YoungDiagram, A.card = b j →
        Matrix.blockTrace (seminormalRep ht (b j) (x j)) Std.shape A =
          c j * (symmetricCharacter A (μ j) : K)) →
      ∀ {N : ℕ}, Cable.offset b k = N → ∀ A : YoungDiagram, A.card = N →
        Matrix.blockTrace (seminormalRep ht N (bundleTuple N b x k)) Std.shape A =
          (∏ j ∈ range k, c j) * (symmetricCharacter A (∑ j ∈ range k, μ j) : K)
  | 0, _, _, N, hN, A, hA => by
    subst hN
    have hbot : A = ⊥ := card_eq_zero_iff.1 hA
    subst hbot
    have hchar : symmetricCharacter ⊥ 0 = 1 := by
      simp [symmetricCharacter, cycleTypeCentralizer, powerSumExpansion, SmallDiagrams.schur_bot]
    rw [range_zero, prod_empty, sum_empty, hchar, Rat.cast_one, one_mul, bundleTuple,
      List.range_zero, List.map_nil, List.prod_nil, map_one, Matrix.blockTrace]
    have h1 : ((Finset.univ : Finset (Std (Cable.offset b 0))).filter fun U => U.shape = ⊥) =
        Finset.univ := by
      exact filter_true_of_mem fun U _ => card_eq_zero_iff.1
        ((Std.card_shape U).trans rfl : U.shape.cells.card = 0)
    obtain ⟨U, -, -⟩ := exists_std_rowReading (m := Cable.offset b 0) (⊥ : YoungDiagram) rfl
    rw [h1, Fintype.sum_eq_single U fun W hW => absurd (Std.ext fun i => Fin.elim0 i) hW,
      Matrix.one_apply_eq]
  | k + 1, hμ, hx, N, hN, A, hA => by
    have hs : Cable.offset b (k + 1) = Cable.offset b k + b k := by
      simp [Cable.offset, sum_range_succ]
    subst hN
    revert A
    rw [bundleTuple_succ, hs]
    intro A hA
    rw [← incl_bundleTuple b x k (Nat.le_add_right (Cable.offset b k) (b k)) le_rfl,
      slot_of_le _ _ (le_refl (Cable.offset b k + b k)), incl_refl_apply,
      blockTrace_incl_mul_shift, prod_range_succ, sum_range_succ,
      ← sum_symmetricCharacter_mul_lrNumber (μ := ∑ j ∈ range k, μ j) (k := Cable.offset b k)
        (by rw [map_sum]; exact sum_congr rfl fun j hj => hμ j (by rw [mem_range] at hj; omega))
        (hμ k k.lt_succ_self) hA, Rat.cast_sum, mul_sum]
    refine sum_congr rfl fun α hα => ?_
    rw [Rat.cast_sum, mul_sum]
    refine sum_congr rfl fun β hβ => ?_
    rw [blockTrace_bundleTuple b x c μ k (fun j hj => hμ j (hj.trans k.lt_succ_self))
        (fun j hj => hx j (hj.trans k.lt_succ_self)) rfl α (mem_diagramsOfSize.1 hα),
      hx k k.lt_succ_self β (mem_diagramsOfSize.1 hβ)]
    push_cast
    ring

end Tuple

end Congruence

end LMOV
