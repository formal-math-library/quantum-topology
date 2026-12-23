/-
The sign of a pair of bases of two Lagrangian subspaces.
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# The sign of bases of two Lagrangian subspaces

Let `x` and `y` be bases of two Lagrangian subspaces `L` and `L'` of a real symplectic space, and
let `N` be the matrix of the products `x i · y j`. If the subspaces are transverse, the sign of the
pair is that of `det N`.  In general one passes to bases of `L` and `L'` which share a basis of
`L ∩ L'`, and takes the determinant of the products of the other vectors.

This sign does not depend on the choices: for every inner product of the space and every small
`t > 0` it is the sign of the determinant of the matrix `x i · y j + t ⟪x i, y j⟫`.

## Main definitions

* `Supplements.SignOrdering.HasLagrangianSign x y N σ`: the pair of bases has the sign of the
  number `σ`.

## Main results

* `Supplements.SignOrdering.hasLagrangianSign_neg_one_iff`: every pair has exactly one of the two
  signs.
* `Supplements.SignOrdering.hasLagrangianSign_mul_iff`: the sign changes with the determinants of
  changes of bases.
-/

open Filter Topology Matrix Module
open scoped InnerProductSpace

namespace Supplements.SignOrdering

section Extension

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Linearly independent vectors are rows of an invertible matrix. -/
theorem exists_det_ne_zero_of_linearIndependent {K : Finset n} {w : {i // i ∈ K} → n → ℝ}
    (hw : LinearIndependent ℝ w) :
    ∃ V : Matrix n n ℝ, V.det ≠ 0 ∧ ∀ i : {i // i ∈ K}, V i = w i := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range w))
  have hcard : finrank ℝ T = Fintype.card {i // i ∉ K} := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hT
    rw [finrank_span_eq_card hw, finrank_fintype_fun_eq_card] at h1
    have h2 := Fintype.card_subtype_compl (· ∈ K)
    have h3 := Fintype.card_subtype_le (· ∈ K)
    omega
  let b : Basis {i // i ∉ K} ℝ T :=
    (finBasisOfFinrankEq ℝ T hcard).reindex (Fintype.equivFin _).symm
  have hli : LinearIndependent ℝ (Sum.elim w fun i => (b i : n → ℝ)) := by
    refine hw.sum_type (b.linearIndependent.map' T.subtype T.ker_subtype) ?_
    refine hT.disjoint.mono_right (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact (b i).2
  let e : {i // i ∈ K} ⊕ {i // i ∉ K} ≃ n := Equiv.sumCompl (· ∈ K)
  refine ⟨fun i => Sum.elim w (fun i => (b i : n → ℝ)) (e.symm i), ?_, fun i => ?_⟩
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1
      (hli.comp _ e.symm.injective))).ne_zero
  · beta_reduce
    rw [show e.symm i = Sum.inl i from e.symm_apply_eq.2 rfl, Sum.elim_inl]

end Extension

variable {n W : Type*} [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℝ W] {x y : n → W}
  {N : Matrix n n ℝ} {σ : ℝ}

/-- The bases `x` and `y` of two Lagrangian subspaces, with the matrix `N` of products, have the
sign of the number `σ`: for bases `∑ U i j • x j` and `∑ V i j • y j` with common vectors in the
places of `K`, the product of `det U * det V` with the determinant of the products of the other
vectors has that sign. -/
def HasLagrangianSign (x y : n → W) (N : Matrix n n ℝ) (σ : ℝ) : Prop :=
  ∃ (K : Finset n) (U V : Matrix n n ℝ), 0 < σ * (U.det * V.det) ∧
    (∀ i ∈ K, ∑ j, U i j • x j = ∑ j, V i j • y j) ∧
    0 < ((U * N * Vᵀ).toSquareBlockProp (· ∉ K)).det

section Existence

/-- The two subspaces have bases which share a basis of their intersection. -/
theorem exists_common_basis (hx : LinearIndependent ℝ x)
    (hN : ∀ r s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j → r ᵥ* N = 0 ∧ N *ᵥ s = 0)
    (hL : ∀ r : n → ℝ, r ᵥ* N = 0 → ∃ s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j) :
    ∃ (K : Finset n) (U V : Matrix n n ℝ), U.det ≠ 0 ∧ V.det ≠ 0 ∧
      (∀ i ∈ K, ∑ j, U i j • x j = ∑ j, V i j • y j) ∧
      ((U * N * Vᵀ).toSquareBlockProp (· ∉ K)).det ≠ 0 := by
  let X : Submodule ℝ (n → ℝ) := LinearMap.ker N.vecMulLinear
  obtain ⟨K, -, hK⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
    (n := finrank ℝ X) (by simpa using X.finrank_le)
  have hK' : finrank ℝ X = Fintype.card {i // i ∈ K} := by simpa using hK.symm
  let b : Basis {i // i ∈ K} ℝ X :=
    (finBasisOfFinrankEq ℝ X hK').reindex (Fintype.equivFin _).symm
  obtain ⟨U, hU, hUb⟩ := exists_det_ne_zero_of_linearIndependent
    (b.linearIndependent.map' X.subtype X.ker_subtype)
  have hb : ∀ i, (b i : n → ℝ) ᵥ* N = 0 := fun i => (b i).2
  choose s hs using fun i => hL _ (hb i)
  have hli : LinearIndependent ℝ s := by
    refine LinearIndependent.of_comp (Fintype.linearCombination ℝ y) ?_
    have h1 : Fintype.linearCombination ℝ y ∘ s = fun i => Fintype.linearCombination ℝ x (b i) :=
      funext fun i => (hs i).symm
    rw [h1]
    exact (b.linearIndependent.map' X.subtype X.ker_subtype).map' (Fintype.linearCombination ℝ x)
      (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hx))
  obtain ⟨V, hV, hVs⟩ := exists_det_ne_zero_of_linearIndependent hli
  have hUV : ∀ i ∈ K, ∑ j, U i j • x j = ∑ j, V i j • y j := fun i hi => by
    rw [hUb ⟨i, hi⟩, hVs ⟨i, hi⟩]
    exact hs ⟨i, hi⟩
  refine ⟨K, U, V, hU, hV, hUV, fun hd => ?_⟩
  obtain ⟨r, hr0, hr⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  have hcol : ∀ j ∈ K, ∀ i, (U * N * Vᵀ) i j = 0 := fun j hj i => by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show (N * Vᵀ) k j = (N *ᵥ V j) k from rfl, (hN _ _ (hUV j hj)).2, Pi.zero_apply, mul_zero]
  have hUli := Matrix.linearIndependent_rows_of_det_ne_zero hU
  -- a combination of the vectors off `K` with no products lies in the intersection
  set w : n → ℝ := ∑ i, r i • U i with hw
  have h1 : (w ᵥ* N) ᵥ* Vᵀ = 0 := funext fun j => by
    have h2 : ((w ᵥ* N) ᵥ* Vᵀ) j = ∑ i, r i * (U * N * Vᵀ) i j := by
      rw [Matrix.vecMul_vecMul, hw, Matrix.sum_vecMul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      rfl
    rw [h2]
    by_cases hj : j ∈ K
    · exact Finset.sum_eq_zero fun i _ => by rw [hcol j hj, mul_zero]
    · exact congrFun hr ⟨j, hj⟩
  have h2 : w ∈ X := Matrix.eq_zero_of_vecMul_eq_zero (by rwa [Matrix.det_transpose]) h1
  have h3 : w ∈ Submodule.span ℝ (U '' K) := by
    have h4 := congrArg X.subtype (b.sum_repr ⟨w, h2⟩)
    rw [map_sum] at h4
    rw [show w = _ from h4.symm]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i.2, hUb i⟩)
  have h4 : w ∈ Submodule.span ℝ (U '' (K : Set n)ᶜ) := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i.2, rfl⟩)
  have h5 : w = 0 := (Submodule.disjoint_def.1
    (hUli.disjoint_span_image disjoint_compl_right)) w h3 h4
  exact hr0 (funext (Fintype.linearIndependent_iff.1 (hUli.comp _ Subtype.val_injective) r h5))

/-- One of the vectors which are not common can be replaced by its negative. -/
theorem exists_det_eq_neg {K : Finset n} {U V : Matrix n n ℝ}
    (hK : ∀ i ∈ K, ∑ j, U i j • x j = ∑ j, V i j • y j)
    (hd : ((U * N * Vᵀ).toSquareBlockProp (· ∉ K)).det < 0) :
    ∃ U' : Matrix n n ℝ, U'.det = -U.det ∧ (∀ i ∈ K, ∑ j, U' i j • x j = ∑ j, V i j • y j) ∧
      0 < ((U' * N * Vᵀ).toSquareBlockProp (· ∉ K)).det := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ K := by
    by_contra! h
    have : IsEmpty {i // i ∉ K} := ⟨fun i => i.2 (h i)⟩
    rw [Matrix.det_isEmpty] at hd
    linarith
  let d : n → ℝ := Function.update 1 i₀ (-1)
  have hd' : ∏ i, d i = -1 := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  refine ⟨Matrix.diagonal d * U, ?_, fun i hi => ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal, hd', neg_one_mul]
  · rw [← hK i hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [d, Function.update_of_ne (show i ≠ i₀ from fun h => hi₀ (h ▸ hi))]
  · have h1 : (Matrix.diagonal d * U * N * Vᵀ).toSquareBlockProp (· ∉ K) =
        Matrix.diagonal (fun i : {i // i ∉ K} => d i) *
          (U * N * Vᵀ).toSquareBlockProp (· ∉ K) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U]
      exact Matrix.diagonal_mul ..
    have h2 : ∏ i : {i // i ∉ K}, d i = -1 := by
      rw [Finset.prod_eq_single ⟨i₀, hi₀⟩ (fun i _ hi => ?_) (by simp)]
      · simp [d]
      · simp [d, Function.update_of_ne (show (i : n) ≠ i₀ from fun h => hi (Subtype.ext h))]
    rw [h1, Matrix.det_mul, Matrix.det_diagonal, h2]
    linarith

end Existence

section Uniqueness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ℓ : W →ₗ[ℝ] F)

/-- The matrix of the inner products of two families of vectors. -/
def innerMatrix (x y : n → W) : Matrix n n ℝ :=
  Matrix.of fun i j => ⟪ℓ (x i), ℓ (y j)⟫_ℝ

omit [DecidableEq n] in
/-- The inner products after changes of both families. -/
theorem mul_innerMatrix_mul (U V : Matrix n n ℝ) :
    U * innerMatrix ℓ x y * Vᵀ =
      innerMatrix ℓ (fun i => ∑ j, U i j • x j) (fun i => ∑ j, V i j • y j) := by
  ext i j
  simp only [innerMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, map_sum,
    map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The sign of a pair of bases is read from the products and the inner products, the latter times a
small number. Only the inner products of common vectors have to be definite. -/
theorem HasLagrangianSign.eventually
    (hℓ : ∀ r s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j → ℓ (∑ i, r i • x i) = 0 → r = 0)
    (hN : ∀ r s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j → r ᵥ* N = 0 ∧ N *ᵥ s = 0)
    (h : HasLagrangianSign x y N σ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < σ * (N + t • innerMatrix ℓ x y).det := by
  obtain ⟨K, U, V, hUV, hK, hd⟩ := h
  have hU : U.det ≠ 0 := fun h0 => by simp [h0] at hUV
  have hV : V.det ≠ 0 := fun h0 => by simp [h0] at hUV
  set u : n → W := fun i => ∑ j, U i j • x j with hu
  set v : n → W := fun i => ∑ j, V i j • y j with hv
  set D := U * N * Vᵀ with hD
  have hrow : ∀ i ∈ K, ∀ j, D i j = 0 := fun i hi j => by
    rw [hD, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show (U * N) i k = (U i ᵥ* N) k from rfl, (hN _ _ (hK i hi)).1, Pi.zero_apply, zero_mul]
  have hcol : ∀ j ∈ K, ∀ i, D i j = 0 := fun j hj i => by
    rw [hD, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show (N * Vᵀ) k j = (N *ᵥ V j) k from rfl, (hN _ _ (hK j hj)).2, Pi.zero_apply, mul_zero]
  -- the matrix in the new bases, with the rows in `K` divided by `t`
  let M : ℝ → Matrix n n ℝ := fun t =>
    Matrix.of fun i j => if i ∈ K then ⟪ℓ (u i), ℓ (v j)⟫_ℝ else D i j + t * ⟪ℓ (u i), ℓ (v j)⟫_ℝ
  have hM : ∀ t : ℝ, U.det * V.det * (N + t • innerMatrix ℓ x y).det = t ^ K.card * (M t).det := by
    intro t
    have h1 : U * (N + t • innerMatrix ℓ x y) * Vᵀ =
        Matrix.of fun i j => (if i ∈ K then t else 1) * M t i j := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_innerMatrix_mul]
      ext i j
      by_cases hi : i ∈ K
      · simp [M, hi, ← hD, hrow i hi, innerMatrix, hu, hv]
      · simp [M, hi, ← hD, innerMatrix, hu, hv]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul_column,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at h2
    linarith
  have hcont : Continuous fun t => (M t).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    by_cases hi : i ∈ K
    · simp only [M, Matrix.of_apply, hi, if_true]
      fun_prop
    · simp only [M, Matrix.of_apply, hi, if_false]
      fun_prop
  have h0 : 0 < (M 0).det := by
    have h1 : (M 0).toSquareBlockProp (· ∈ K) = gram ℝ fun i : {i // i ∈ K} => ℓ (u i) := by
      ext i j
      simp [M, Matrix.toSquareBlockProp, i.2, show v j = u j from (hK j j.2).symm]
    have h2 : (M 0).toSquareBlockProp (· ∉ K) = D.toSquareBlockProp (· ∉ K) := by
      ext i j
      simp [M, Matrix.toSquareBlockProp, i.2]
    have h3 : LinearIndependent ℝ fun i : {i // i ∈ K} => ℓ (u i) := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      have hcomb : ∀ (z : n → W) (A : Matrix n n ℝ), ∑ j, (∑ i : {i // i ∈ K}, c i • A i) j • z j =
          ∑ i : {i // i ∈ K}, c i • ∑ j, A i j • z j := fun z A => by
        simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
        exact Finset.sum_comm
      have h4 : ∑ i : {i // i ∈ K}, c i • u i = ∑ i : {i // i ∈ K}, c i • v i :=
        Finset.sum_congr rfl fun i _ => congrArg _ (hK i i.2)
      refine Fintype.linearIndependent_iff.1 ((Matrix.linearIndependent_rows_of_det_ne_zero hU).comp
        _ Subtype.val_injective) c (hℓ _ (∑ i : {i // i ∈ K}, c i • V i)
          ((hcomb x U).trans (h4.trans (hcomb y V).symm)) ((congrArg ℓ (hcomb x U)).trans ?_))
      simpa [hu] using hc
    rw [(M 0).twoBlockTriangular_det (· ∈ K) fun i hi j hj => by simp [M, hi, hcol j hj], h1, h2]
    refine mul_pos ?_ hd
    convert! (posDef_gram_of_linearIndependent h3).det_pos
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hlim.eventually_const_lt h0, self_mem_nhdsWithin] with t ht ht0
  have h3 : 0 < U.det * V.det * (N + t • innerMatrix ℓ x y).det := by
    rw [hM]
    exact mul_pos (pow_pos ht0 _) ht
  have h4 := mul_pos hUV h3
  have h5 : 0 < (U.det * V.det) ^ 2 * (σ * (N + t • innerMatrix ℓ x y).det) := by linarith
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h5

end Uniqueness

/-- The sign of a number is all that counts. -/
theorem HasLagrangianSign.of_mul_pos {τ : ℝ} (h : HasLagrangianSign x y N σ) (hστ : 0 < σ * τ) :
    HasLagrangianSign x y N τ := by
  obtain ⟨K, U, V, hUV, h⟩ := h
  refine ⟨K, U, V, ?_, h⟩
  have hσ : σ ≠ 0 := left_ne_zero_of_mul hστ.ne'
  have h1 : 0 < σ ^ 2 * (τ * (U.det * V.det)) := by
    calc 0 < σ * τ * (σ * (U.det * V.det)) := mul_pos hστ hUV
      _ = _ := by ring
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h1

/-- Every pair of bases of Lagrangian subspaces has exactly one of the two signs. -/
theorem hasLagrangianSign_neg_one_iff (hx : LinearIndependent ℝ x)
    (hN : ∀ r s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j → r ᵥ* N = 0 ∧ N *ᵥ s = 0)
    (hL : ∀ r : n → ℝ, r ᵥ* N = 0 → ∃ s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j) :
    HasLagrangianSign x y N (-1) ↔ ¬HasLagrangianSign x y N 1 := by
  constructor
  · intro h h'
    have hinj := linearIndependent_iff_injective_fintypeLinearCombination.1 hx
    obtain ⟨f, hf⟩ := (Fintype.linearCombination ℝ x).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hinj)
    let ℓ : W →ₗ[ℝ] EuclideanSpace ℝ n := (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm ∘ₗ f
    have hℓ : ∀ r s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j → ℓ (∑ i, r i • x i) = 0 → r = 0 :=
      fun r _ _ hr => (LinearMap.congr_fun hf r).symm.trans (WithLp.toLp_injective 2 hr)
    obtain ⟨t, h1, h2⟩ := ((h.eventually ℓ hℓ hN).and (h'.eventually ℓ hℓ hN)).exists
    linarith
  · intro h
    obtain ⟨K, U, V, hU, hV, hK, hd⟩ := exists_common_basis hx hN hL
    rcases lt_or_gt_of_ne hd with hd | hd
    · obtain ⟨U', hU', hK', hd'⟩ := exists_det_eq_neg hK hd
      refine ⟨K, U', V, ?_, hK', hd'⟩
      by_contra! h1
      refine h ⟨K, U', V, ?_, hK', hd'⟩
      have h2 := mul_ne_zero hU hV
      rw [hU'] at h1 ⊢
      refine lt_of_le_of_ne (by linarith) fun h3 => h2 (by linarith)
    · refine ⟨K, U, V, ?_, hK, hd⟩
      by_contra! h1
      exact h ⟨K, U, V, lt_of_le_of_ne (by linarith) fun h3 => mul_ne_zero hU hV (by linarith),
        hK, hd⟩

/-- The sign changes with the determinants of changes of the bases. -/
theorem hasLagrangianSign_mul_iff (hx : LinearIndependent ℝ x)
    (hN : ∀ r s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j → r ᵥ* N = 0 ∧ N *ᵥ s = 0)
    (hL : ∀ r : n → ℝ, r ᵥ* N = 0 → ∃ s : n → ℝ, ∑ i, r i • x i = ∑ j, s j • y j)
    {A B : Matrix n n ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    HasLagrangianSign (fun i => ∑ j, A i j • x j) (fun i => ∑ j, B i j • y j) (A * N * Bᵀ) 1 ↔
      (HasLagrangianSign x y N 1 ↔ 0 < A.det * B.det) := by
  have hcomb : ∀ (z : n → W) (U C : Matrix n n ℝ) (i : n),
      ∑ j, U i j • ∑ k, C j k • z k = ∑ k, (U * C) i k • z k := fun z U C i => by
    simp only [Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  have key : HasLagrangianSign (fun i => ∑ j, A i j • x j) (fun i => ∑ j, B i j • y j)
      (A * N * Bᵀ) 1 ↔ HasLagrangianSign x y N (A.det * B.det) := by
    constructor
    · rintro ⟨K, U, V, hUV, hK, hd⟩
      refine ⟨K, U * A, V * B, ?_, fun i hi => ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul]
        calc 0 < (A.det * B.det) ^ 2 * (1 * (U.det * V.det)) := by positivity
          _ = _ := by ring
      · rw [← hcomb, ← hcomb]
        exact hK i hi
      · rwa [Matrix.transpose_mul, show U * A * N * (Bᵀ * Vᵀ) = U * (A * N * Bᵀ) * Vᵀ by
          simp only [Matrix.mul_assoc]]
    · rintro ⟨K, U, V, hUV, hK, hd⟩
      have hA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)
      have hB' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB)
      have hdA := congrArg Matrix.det hA'
      have hdB := congrArg Matrix.det hB'
      rw [Matrix.det_mul, Matrix.det_one] at hdA hdB
      refine ⟨K, U * A⁻¹, V * B⁻¹, ?_, fun i hi => ?_, ?_⟩
      · have h1 : A⁻¹.det * B⁻¹.det ≠ 0 := fun h0 => by
          rcases mul_eq_zero.1 h0 with h0 | h0 <;> simp [h0] at hdA hdB
        rw [Matrix.det_mul, Matrix.det_mul]
        calc 0 < (A⁻¹.det * B⁻¹.det) ^ 2 * (A.det * B.det * (U.det * V.det)) := by positivity
          _ = (A⁻¹.det * A.det) * (B⁻¹.det * B.det) *
              (A⁻¹.det * B⁻¹.det * (U.det * V.det)) := by ring
          _ = _ := by rw [hdA, hdB]; ring
      · rw [hcomb, hcomb, Matrix.mul_assoc, Matrix.mul_assoc, hA', hB', Matrix.mul_one,
          Matrix.mul_one]
        exact hK i hi
      · have h1 : U * A⁻¹ * (A * N * Bᵀ) * (V * B⁻¹)ᵀ = U * (A⁻¹ * A) * N * (B⁻¹ * B)ᵀ * Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rwa [h1, hA', hB', Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
  rw [key]
  rcases lt_or_gt_of_ne (mul_ne_zero hA hB) with h | h
  · have h1 : HasLagrangianSign x y N (A.det * B.det) ↔ HasLagrangianSign x y N (-1) :=
      ⟨fun h' => h'.of_mul_pos (by linarith), fun h' => h'.of_mul_pos (by linarith)⟩
    rw [h1, hasLagrangianSign_neg_one_iff hx hN hL, iff_false_right h.not_gt]
  · have h1 : HasLagrangianSign x y N (A.det * B.det) ↔ HasLagrangianSign x y N 1 :=
      ⟨fun h' => h'.of_mul_pos (by linarith), fun h' => h'.of_mul_pos (by linarith)⟩
    rw [h1, iff_true_right h]

end Supplements.SignOrdering
