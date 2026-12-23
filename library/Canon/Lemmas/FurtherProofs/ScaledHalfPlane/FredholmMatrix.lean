/-
Fredholm operators that isomorphisms between sums of Banach spaces relate to each other.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmCompression

/-!
# Matrices of operators

Excision in its general form: two finite families of operators, and two matrices of operators that
are isomorphisms between the sums of their sources and of their targets, and intertwine the families
up to compact operators.  Then the ones are Fredholm when the others are, and the sums of the
indices agree.

## Main definitions

* `FloerAnalysis.IsLeftInverse`: matrices of operators inverse to each other from one side.
* `FloerAnalysis.matrixEquiv`: the isomorphism of two matrices inverse to each other.

## Main results

* `FloerAnalysis.isFredholm_index_eq_of_matrix`: the comparison of the families.
* `FloerAnalysis.isFredholm_index_of_bijective`: a bijective operator has index zero.
-/

open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis

/-- A bijective operator is Fredholm of index zero. -/
theorem isFredholm_index_of_bijective {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {u : V →L[𝕜] W} (h : Function.Bijective u) : IsFredholm u ∧ u.toLinearMap.index = 0 := by
  let e := ContinuousLinearEquiv.ofBijective u (LinearMap.ker_eq_bot.2 h.1)
    (LinearMap.range_eq_top.2 h.2)
  refine ⟨ContinuousLinearEquiv.coe_ofBijective u _ _ ▸ isFredholm_equiv e, ?_⟩
  refine (LinearMap.index_of_injective (f := u.toLinearMap) h.1).trans ?_
  rw [LinearMap.range_eq_top.2 h.2, Module.finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero]

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B : ι → Type*} {A' B' : κ → Type*}
  [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]
  [∀ j, NormedAddCommGroup (A' j)] [∀ j, NormedSpace 𝕜 (A' j)]
  [∀ j, NormedAddCommGroup (B' j)] [∀ j, NormedSpace 𝕜 (B' j)]

/-- The matrices `m` and `m'` of operators are inverse to each other from the one side. -/
def IsLeftInverse (m : ∀ i j, A i →L[𝕜] A' j) (m' : ∀ j i, A' j →L[𝕜] A i) : Prop :=
  ∀ k (x : A k) i, ∑ j, m' j i (m k j x) = Pi.single k x i

omit [DecidableEq κ] in
theorem IsLeftInverse.sum_apply {m : ∀ i j, A i →L[𝕜] A' j}
    {m' : ∀ j i, A' j →L[𝕜] A i} (h : IsLeftInverse m m') (x : ∀ i, A i) (i : ι) :
    ∑ j, m' j i (∑ k, m k j (x k)) = x i := by
  simp only [map_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => h k (x k) i, Finset.sum_pi_single]
  simp

/-- The isomorphism of products with inverse matrices `m`, `m'`. -/
def matrixEquiv {m : ∀ i j, A i →L[𝕜] A' j} {m' : ∀ j i, A' j →L[𝕜] A i}
    (h : IsLeftInverse m m') (h' : IsLeftInverse m' m) : (∀ i, A i) ≃L[𝕜] ∀ j, A' j :=
  .equivOfInverse (.pi fun j => ∑ i, m i j ∘L .proj i) (.pi fun i => ∑ j, m' j i ∘L .proj j)
    (fun x => funext fun i => by simpa using h.sum_apply x i)
    fun y => funext fun j => by simpa using h'.sum_apply y j

theorem matrixEquiv_apply {m : ∀ i j, A i →L[𝕜] A' j} {m' : ∀ j i, A' j →L[𝕜] A i}
    (h : IsLeftInverse m m') (h' : IsLeftInverse m' m) (x : ∀ i, A i) (j : κ) :
    matrixEquiv h h' x j = ∑ i, m i j (x i) := by
  simp [matrixEquiv]

variable [∀ i, CompleteSpace (A i)] [∀ i, CompleteSpace (B i)]
  [∀ j, CompleteSpace (A' j)] [∀ j, CompleteSpace (B' j)]

/-- **Excision.**  If two families of operators are intertwined, up to compact operators, by
isomorphisms between the sums of the spaces, one consists of Fredholm operators when the other does,
and the sums of the indices agree. -/
theorem isFredholm_index_eq_of_matrix {u : ∀ i, A i →L[𝕜] B i} {u' : ∀ j, A' j →L[𝕜] B' j}
    (hu : ∀ i, IsFredholm (u i)) {m : ∀ i j, A i →L[𝕜] A' j} {m' : ∀ j i, A' j →L[𝕜] A i}
    {n : ∀ i j, B i →L[𝕜] B' j} {n' : ∀ j i, B' j →L[𝕜] B i}
    (hm : IsLeftInverse m m') (hm' : IsLeftInverse m' m)
    (hn : IsLeftInverse n n') (hn' : IsLeftInverse n' n)
    (h : ∀ i j, IsCompactOperator (u' j ∘L m i j - n i j ∘L u i)) :
    (∀ j, IsFredholm (u' j)) ∧
      ∑ j, (u' j).toLinearMap.index = ∑ i, (u i).toLinearMap.index := by
  obtain ⟨h1, h2⟩ := isFredholm_piMap u hu
  have h3 : IsCompactOperator (ContinuousLinearMap.piMap u' ∘L
      (matrixEquiv hm hm' : (∀ i, A i) →L[𝕜] ∀ j, A' j) -
      (matrixEquiv hn hn' : (∀ i, B i) →L[𝕜] ∀ j, B' j) ∘L ContinuousLinearMap.piMap u) := by
    have h4 : (ContinuousLinearMap.piMap u' ∘L
        (matrixEquiv hm hm' : (∀ i, A i) →L[𝕜] ∀ j, A' j) -
        (matrixEquiv hn hn' : (∀ i, B i) →L[𝕜] ∀ j, B' j) ∘L ContinuousLinearMap.piMap u) =
        ∑ j, ∑ i, ContinuousLinearMap.single 𝕜 B' j ∘L (u' j ∘L m i j - n i j ∘L u i) ∘L
          .proj i := by
      refine ContinuousLinearMap.ext fun x => funext fun j => ?_
      have h5 : ∀ g : ∀ k, ι → B' k, ∑ k, ∑ i, Pi.single k (g k i) j = ∑ i, g j i := fun g => by
        rw [Finset.sum_comm]
        simp [Finset.sum_pi_single]
      simp [matrixEquiv_apply, Finset.sum_sub_distrib, h5]
    rw [h4]
    refine Submodule.sum_mem (compactOperator (RingHom.id 𝕜) _ _) fun j _ =>
      Submodule.sum_mem (compactOperator (RingHom.id 𝕜) _ _) fun i _ => ?_
    exact ((h i j).comp_clm (.proj i)).clm_comp (.single 𝕜 B' j)
  obtain ⟨h5, h6⟩ := isFredholm_index_eq_of_intertwine h1 _ _ h3
  have h7 : ∀ j, IsFredholm (u' j) := fun j => by
    let P : (∀ j, A' j) →L[𝕜] A' j := .proj j
    let Q : (∀ j, B' j) →L[𝕜] B' j := .proj j
    refine isFredholm_of_retraction h5 (A := P) (B := .single 𝕜 A' j) (A' := Q)
      (B' := .single 𝕜 B' j) (ContinuousLinearMap.ext fun x => Pi.single_eq_same j x)
      (ContinuousLinearMap.ext fun x => Pi.single_eq_same j x) ?_ ?_
    · have h8 : u' j ∘L P - Q ∘L ContinuousLinearMap.piMap u' = 0 :=
        ContinuousLinearMap.ext fun x => sub_self (u' j (x j))
      rw [h8]
      exact isCompactOperator_zero
    · have h8 : ContinuousLinearMap.piMap u' ∘L .single 𝕜 A' j - .single 𝕜 B' j ∘L u' j = 0 := by
        refine ContinuousLinearMap.ext fun x => sub_eq_zero.2 (funext fun k => ?_)
        obtain rfl | hk := eq_or_ne k j
        · simp
        · simp [hk]
      rw [h8]
      exact isCompactOperator_zero
  exact ⟨h7, (isFredholm_piMap u' h7).2.symm.trans (h6.trans h2)⟩

end FloerAnalysis

end
