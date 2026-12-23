/-
The universal R-matrix of a sequence of primitive elements of a commutative topological Hopf
algebra, and its clasp element.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.AbelianEnveloping
import Canon.Lemmas.Hadic.BalancedRibbon
import Canon.Lemmas.Hadic.ExpMultinomial

/-!
# The universal R-matrix of a sequence of primitive elements

Let `A` be a commutative and cocommutative topological Hopf algebra over `k⟦X⟧`, for a
`ℚ`-algebra `k`, and let `w₀, w₁, …` be primitive elements of `A` such that `wₙ` is a multiple of
`h^(n + 1)`.  The sum `κ = ∑ wₙ ⊗̂ wₙ` converges in `A ⊗̂ A`, and `R = exp(-κ / 2)` is a universal
R-matrix.  Its clasp element `(S ⊗̂ id)(R₂₁ R)` is `exp κ`, the sum of the tensors
`(w ^ α / α!) ⊗̂ w ^ α` over all multi-indices `α`.

The monomials `w ^ α` are given as a multiplicative family `W` indexed by the multi-indices.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

section Primitive

variable (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- Combinations of primitive elements are primitive. -/
theorem comul_smul_sub_smul {a b : A} (ha : Δ a = tmul k a 1 + tmul k 1 a)
    (hb : Δ b = tmul k b 1 + tmul k 1 b) (r s : k⟦X⟧) :
    Δ (r • a - s • b) = tmul k (r • a - s • b) 1 + tmul k 1 (r • a - s • b) := by
  rw [map_sub, map_smul, map_smul, ha, hb, sub_tmul, tmul_sub, smul_tmul, smul_tmul, tmul_smul,
    tmul_smul, smul_add, smul_add, add_sub_add_comm]

/-- `(Δ ⊗̂ id)(a ⊗̂ b) = (a ⊗̂ 1) ⊗̂ b + (1 ⊗̂ a) ⊗̂ b` for a primitive element `a`. -/
theorem completedTensorMap_comul_id_tmul {a : A} (ha : Δ a = tmul k a 1 + tmul k 1 a) (b : A) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (tmul k a b) =
      completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (tmul k a b) +
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (tmul k a b) :=
  (completedTensorMap_tmul k Δ (AlgHom.id k⟦X⟧ A) a b).trans
    ((congrArg (fun z => tmul k z b) ha).trans
      ((add_tmul k (tmul k a (1 : A)) (tmul k (1 : A) a) b).trans
        (congrArg₂ (· + ·)
          ((congrArg (fun z => tmul k z b) (inl_apply k a).symm).trans
            (completedTensorMap_tmul k (inl k A A) (AlgHom.id k⟦X⟧ A) a b).symm)
          ((congrArg (fun z => tmul k z b) (inr_apply k a).symm).trans
            (completedTensorMap_tmul k (inr k A A) (AlgHom.id k⟦X⟧ A) a b).symm))))

/-- `(id ⊗̂ Δ)(a ⊗̂ b) = a ⊗̂ (1 ⊗̂ b) + a ⊗̂ (b ⊗̂ 1)` for a primitive element `b`. -/
theorem completedTensorMap_id_comul_tmul (a : A) {b : A} (hb : Δ b = tmul k b 1 + tmul k 1 b) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (tmul k a b) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (tmul k a b) +
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (tmul k a b) :=
  (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) Δ a b).trans
    ((congrArg (fun z => tmul k a z) (hb.trans (add_comm _ _))).trans
      ((tmul_add k a (tmul k (1 : A) b) (tmul k b (1 : A))).trans
        (congrArg₂ (· + ·)
          ((congrArg (fun z => tmul k a z) (inr_apply k b).symm).trans
            (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) (inr k A A) a b).symm)
          ((congrArg (fun z => tmul k a z) (inl_apply k b).symm).trans
            (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) (inl k A A) a b).symm))))

end Primitive

section Sum

variable {W : (ℕ →₀ ℕ) → A}

/-- The sum `κ = ∑ wₙ ⊗̂ wₙ` in the completed tensor square, for the elements
`wₙ = W (single n 1)`. -/
noncomputable def tensorSum (W : (ℕ →₀ ℕ) → A) : completedTensor k A A :=
  tsum k fun n : ℕ => tmul k (W (Finsupp.single n 1)) (W (Finsupp.single n 1))

/-- The sum in the definition of `tensorSum` converges. -/
theorem hasSum_tensorSum
    (hW : ∀ n, ∃ y : A, W (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y) :
    HasSum k (fun n : ℕ => tmul k (W (Finsupp.single n 1)) (W (Finsupp.single n 1)))
      (tensorSum k W) := by
  refine IsZeroConvergent.hasSum_tsum k ((isZeroConvergent_iff k).2 fun M =>
    ⟨Finset.range M, fun n hn => ?_⟩)
  obtain ⟨y, hy⟩ := exists_eq_smul_of_le k
    (Nat.le_succ_of_le (not_lt.1 fun h => hn (Finset.mem_range.2 h))) (hW n)
  exact ⟨tmul k y (W (Finsupp.single n 1)), by rw [← smul_tmul, ← hy]⟩

/-- The multiples of `κ = ∑ wₙ ⊗̂ wₙ` are multiples of `h`. -/
theorem exists_smul_tensorSum_eq
    (hW : ∀ n, ∃ y : A, W (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y) (c : k⟦X⟧) :
    ∃ y : completedTensor k A A, c • tensorSum k W = (X : k⟦X⟧) • y := by
  obtain ⟨F, hF⟩ := hasSum_tensorSum k hW 1
  obtain ⟨y, hy⟩ := hF F subset_rfl
  obtain ⟨y', hy'⟩ := exists_sum_eq_smul k (n := 1) F
    (x := fun n : ℕ => tmul k (W (Finsupp.single n 1)) (W (Finsupp.single n 1))) fun n _ => by
      obtain ⟨z, hz⟩ := exists_eq_smul_of_le k (Nat.succ_le_succ (Nat.zero_le n)) (hW n)
      exact ⟨tmul k z (W (Finsupp.single n 1)), by rw [← smul_tmul, ← hz]⟩
  rw [hy', sub_eq_iff_eq_add, ← smul_add, pow_one] at hy
  exact ⟨c • (y + y'), by rw [hy, smul_comm]⟩

variable [Algebra ℚ k]

/-- The exponential of `c κ`, for `κ = ∑ wₙ ⊗̂ wₙ`, is the sum of the tensors
`(c ^ |α| / α!) w ^ α ⊗̂ w ^ α` over all multi-indices `α`. -/
theorem hasSum_exp_smul_tensorSum (h0 : W 0 = 1) (hadd : ∀ α β, W (α + β) = W α * W β)
    (hW : ∀ n, ∃ y : A, W (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y) (c : k⟦X⟧) :
    HasSum k (fun α => invFactorial k α • c ^ α.degree • tmul k (W α) (W α))
      (exp k (c • tensorSum k W)) := by
  refine hasSum_exp_of_mul k (Z := fun α => c ^ α.degree • tmul k (W α) (W α)) ?_ ?_ ?_ ?_
  · simp only [map_zero, pow_zero, one_smul, h0, tmul_one_one]
  · intro α β
    simp only [map_add, pow_add, hadd, smul_mul_smul_comm, tmul_mul_tmul]
  · intro n
    obtain ⟨y, hy⟩ := hW n
    have e : tmul k (W (Finsupp.single n 1)) (W (Finsupp.single n 1)) =
        (X ^ (n + 1) : k⟦X⟧) • tmul k y (W (Finsupp.single n 1)) := by rw [← smul_tmul, ← hy]
    refine ⟨c • tmul k y (W (Finsupp.single n 1)), ?_⟩
    simp only [Finsupp.degree_single, pow_one]
    rw [e, smul_comm]
  · simp only [Finsupp.degree_single, pow_one]
    exact (hasSum_tensorSum k hW).smul k c

end Sum

section RMatrix

variable [Algebra ℚ k]

/-- Let `φ`, `φ₁`, `φ₂` be maps of algebras between complete algebras and `x` a multiple of `h`
with `φ x = φ₁ x + φ₂ x`, where `φ₁ x` and `φ₂ x` commute.  Then `φ` sends `exp x` to the product
of its images under `φ₁` and `φ₂`. -/
theorem map_exp_eq_mul {C D : Type*} [Ring C] [Algebra k⟦X⟧ C]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) C] [Ring D] [Algebra k⟦X⟧ D]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) D] (φ φ₁ φ₂ : C →ₐ[k⟦X⟧] D) {x : C}
    (hx : ∃ y : C, x = (X : k⟦X⟧) • y) (h : φ x = φ₁ x + φ₂ x) (hc : Commute (φ₁ x) (φ₂ x)) :
    φ (exp k x) = φ₁ (exp k x) * φ₂ (exp k x) := by
  have hφ : ∀ ψ : C →ₐ[k⟦X⟧] D, ∃ y : D, ψ x = (X : k⟦X⟧) • y := fun ψ => by
    obtain ⟨y, hy⟩ := hx
    exact ⟨ψ y, by rw [hy, map_smul]⟩
  rw [map_exp k φ hx, map_exp k φ₁ hx, map_exp k φ₂ hx, h, exp_add k (hφ φ₁) (hφ φ₂) hc]

/-- The two-tensor `R = exp(-κ / 2)`, for `κ = ∑ wₙ ⊗̂ wₙ`. -/
noncomputable def primitiveRMatrix (W : (ℕ →₀ ℕ) → A) : completedTensor k A A :=
  exp k ((C (algebraMap ℚ k (-1 / 2)) : k⟦X⟧) • tensorSum k W)

variable {W : (ℕ →₀ ℕ) → A}
  (hW : ∀ n, ∃ y : A, W (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y)

include hW

/-- The two-tensor `R = exp(-κ / 2)` is equal to its flip. -/
theorem completedTensorComm_primitiveRMatrix :
    completedTensorComm k A A (primitiveRMatrix k W) = primitiveRMatrix k W := by
  have h : completedTensorComm k A A (tensorSum k W) = tensorSum k W :=
    ((hasSum_tensorSum k hW).map k (completedTensorComm k A A).toLinearMap).unique k
      (hasSum_tensorSum k hW)
  rw [primitiveRMatrix, map_exp k _ (exists_smul_tensorSum_eq k hW _), map_smul, h]

/-- In a commutative and cocommutative topological Hopf algebra, the two-tensor `exp(-κ / 2)` is
a universal R-matrix when the elements `wₙ` are primitive. -/
theorem isUniversalRMatrix_primitiveRMatrix {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    (hA : ∀ a b : A, Commute a b) (hΔ : ∀ a : A, completedTensorComm k A A (Δ a) = Δ a)
    (hprim : ∀ n : ℕ, Δ (W (Finsupp.single n 1)) =
      tmul k (W (Finsupp.single n 1)) 1 + tmul k 1 (W (Finsupp.single n 1))) :
    IsUniversalRMatrix k Δ (primitiveRMatrix k W) := by
  have key : ∀ {D : Type _} [Ring D] [Algebra k⟦X⟧ D] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) D]
      (φ φ₁ φ₂ : completedTensor k A A →ₐ[k⟦X⟧] D), (∀ x y : D, Commute x y) →
      (∀ n : ℕ, φ (tmul k (W (Finsupp.single n 1)) (W (Finsupp.single n 1))) =
        φ₁ (tmul k (W (Finsupp.single n 1)) (W (Finsupp.single n 1))) +
          φ₂ (tmul k (W (Finsupp.single n 1)) (W (Finsupp.single n 1)))) →
      φ (primitiveRMatrix k W) = φ₁ (primitiveRMatrix k W) * φ₂ (primitiveRMatrix k W) := by
    intro D _ _ _ φ φ₁ φ₂ hD h
    refine map_exp_eq_mul k φ φ₁ φ₂ (exists_smul_tensorSum_eq k hW _) ?_ (hD _ _)
    have hκ := hasSum_tensorSum k hW
    have h1 := (hκ.map k φ₁.toLinearMap).add k (hκ.map k φ₂.toLinearMap)
    have h2 : φ (tensorSum k W) = φ₁ (tensorSum k W) + φ₂ (tensorSum k W) :=
      (hκ.map k φ.toLinearMap).unique k
        ((congrArg (fun x => HasSum k x _) (funext fun n => (h n).symm)).mp h1)
    rw [map_smul, map_smul, map_smul, h2, smul_add]
  obtain ⟨y, hy⟩ := exists_smul_tensorSum_eq k hW (C (algebraMap ℚ k (-1 / 2)))
  exact ⟨by
      rw [primitiveRMatrix, hy]
      exact isUnit_exp_smul k y,
    fun c => (completedTensor_commute k hA hA _ _).eq.trans
      (congrArg (fun z => z * primitiveRMatrix k W) (hΔ c).symm),
    key _ _ _ (completedTensor_commute k (completedTensor_commute k hA hA) hA)
      fun n => completedTensorMap_comul_id_tmul k Δ (hprim n) _,
    key _ _ _ (completedTensor_commute k hA (completedTensor_commute k hA hA))
      fun n => completedTensorMap_id_comul_tmul k Δ _ (hprim n)⟩

/-- The clasp element `(S ⊗̂ id)(R₂₁ R)` of `R = exp(-κ / 2)` is `exp κ` when `S` is a map of
algebras that changes the signs of the `wₙ`. -/
theorem claspElement_primitiveRMatrix (S : A →ₐ[k⟦X⟧] A)
    (hS : ∀ n : ℕ, S (W (Finsupp.single n 1)) = -W (Finsupp.single n 1)) :
    claspElement k S.toLinearMap (primitiveRMatrix k W) = exp k (tensorSum k W) := by
  have hmap : completionLinearMap k (TensorProduct.map S.toLinearMap LinearMap.id) =
      (completedTensorMap k S (AlgHom.id k⟦X⟧ A)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => completionLinearMap_map_tmul k _ _ a b
  have hκ := hasSum_tensorSum k hW
  have h1 : completedTensorMap k S (AlgHom.id k⟦X⟧ A) (tensorSum k W) = -tensorSum k W := by
    refine (hκ.map k (completedTensorMap k S (AlgHom.id k⟦X⟧ A)).toLinearMap).unique k
      ((congrArg (fun x => HasSum k x _) (funext fun n => ?_)).mp (hκ.neg k))
    rw [Pi.neg_apply, AlgHom.toLinearMap_apply, completedTensorMap_tmul, hS, AlgHom.id_apply,
      ← neg_one_smul k⟦X⟧ (W _), smul_tmul, neg_one_smul]
  have hc : (C (algebraMap ℚ k (-1 / 2)) : k⟦X⟧) + C (algebraMap ℚ k (-1 / 2)) = -1 := by
    rw [← map_add, ← map_add]
    norm_num
  have hR : primitiveRMatrix k W * primitiveRMatrix k W = exp k ((-1 : k⟦X⟧) • tensorSum k W) := by
    rw [← hc, add_smul]
    exact (exp_add k (exists_smul_tensorSum_eq k hW _) (exists_smul_tensorSum_eq k hW _)
      (Commute.refl _)).symm
  rw [claspElement, completedTensorComm_primitiveRMatrix k hW, hR, hmap, AlgHom.toLinearMap_apply,
    map_exp k _ (exists_smul_tensorSum_eq k hW _), map_smul, h1, neg_one_smul, neg_neg]

/-- The clasp element of `R = exp(-κ / 2)` is the sum of the tensors `(w ^ α / α!) ⊗̂ w ^ α` over
all multi-indices `α`. -/
theorem hasSum_claspElement_primitiveRMatrix (h0 : W 0 = 1)
    (hadd : ∀ α β, W (α + β) = W α * W β) (S : A →ₐ[k⟦X⟧] A)
    (hS : ∀ n : ℕ, S (W (Finsupp.single n 1)) = -W (Finsupp.single n 1)) :
    HasSum k (fun α => tmul k (invFactorial k α • W α) (W α))
      (claspElement k S.toLinearMap (primitiveRMatrix k W)) := by
  have h := hasSum_exp_smul_tensorSum k h0 hadd hW 1
  simp only [one_pow, one_smul, ← smul_tmul] at h
  rw [claspElement_primitiveRMatrix k hW S hS]
  exact h

/-- The two-tensor `R = exp(-κ / 2)` lies in the closure of the span of the tensors of elements of
a subalgebra `B` that contains the `wₙ`. -/
theorem primitiveRMatrix_mem_closure (h0 : W 0 = 1) (hadd : ∀ α β, W (α + β) = W α * W β)
    {B : Subalgebra k⟦X⟧ A} (hB : ∀ α, W α ∈ B) :
    primitiveRMatrix k W ∈
      closure k (Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z}) := by
  intro n
  obtain ⟨F, hF⟩ := hasSum_exp_smul_tensorSum k h0 hadd hW (C (algebraMap ℚ k (-1 / 2))) n
  exact ⟨_, Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hB α, _, hB α, rfl⟩)), hF F subset_rfl⟩

/-- In a commutative and cocommutative topological Hopf algebra whose antipode is an involution,
the Drinfeld element of `R = exp(-κ / 2)` is a ribbon element, with balanced element `1`. -/
theorem isRibbonElement_primitiveRMatrix {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₐ[k⟦X⟧] A}
    (h : IsAntipode k Δ ε S.toLinearMap) (hA : ∀ a b : A, Commute a b)
    (hΔ : ∀ a : A, completedTensorComm k A A (Δ a) = Δ a) (hSS : ∀ a : A, S (S a) = a)
    (hprim : ∀ n : ℕ, Δ (W (Finsupp.single n 1)) =
      tmul k (W (Finsupp.single n 1)) 1 + tmul k 1 (W (Finsupp.single n 1))) :
    IsRibbonElement k Δ ε S.toLinearMap (primitiveRMatrix k W)
      (drinfeldElement k S.toLinearMap (primitiveRMatrix k W)) := by
  have hu : S (drinfeldElement k S.toLinearMap (primitiveRMatrix k W)) =
      drinfeldElement k S.toLinearMap (primitiveRMatrix k W) := by
    let D : completedTensor k A A →ₗ[k⟦X⟧] A := completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id S.toLinearMap))
    have hD : S.toLinearMap ∘ₗ D = D ∘ₗ (completedTensorComm k A A).toLinearMap :=
      completedTensor_linearMap_ext k fun a b => by
        have h1 : D (tmul k a b) = S b * a := drinfeldElement_tmul k S.toLinearMap a b
        have h2 : D (tmul k b a) = S a * b := drinfeldElement_tmul k S.toLinearMap b a
        rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, completedTensorComm_tmul, h1, h2, map_mul, hSS]
        exact hA _ _
    exact (LinearMap.congr_fun hD (primitiveRMatrix k W)).trans
      (congrArg D (completedTensorComm_primitiveRMatrix k hW))
  have key := (isUniversalRMatrix_primitiveRMatrix k hW hA hΔ hprim
    ).isRibbonElement_antipode_drinfeldElement_mul k h (g := 1) isUnit_one
    (by rw [map_one, tmul_one_one]) (fun x => by
      rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hSS, one_mul, mul_one])
    (by rw [one_mul, one_mul]; exact hu)
  rwa [mul_one, AlgHom.toLinearMap_apply, hu] at key

end RMatrix

section Core

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₐ[k⟦X⟧] A}

/-- In a commutative topological Hopf algebra the adjoint action is `a ▷ x = ε(a) x`. -/
theorem adjoint_of_commute (h : IsAntipode k Δ ε S.toLinearMap) (hA : ∀ a b : A, Commute a b)
    (a x : A) : adjoint k Δ S.toLinearMap a x = ε a • x := by
  have e : completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
      (LinearMap.mulRight k⟦X⟧ x) S.toLinearMap)) =
      LinearMap.mulRight k⟦X⟧ x ∘ₗ mulMap k LinearMap.id S.toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [completionLinearLift_lift_tmul, LinearMap.comp_apply, mulMap, tmul,
        completionLinearLift_toCompletion]
      change a * x * S b = a * S b * x
      rw [mul_assoc, (hA x (S b)).eq, mul_assoc]
  exact (LinearMap.congr_fun e (Δ a)).trans ((congrArg (· * x) (h.mul_comul a).2).trans
    (Algebra.smul_def _ _).symm)

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The range of a map `f` of algebras that is compatible with the coproduct and with a surjective
antipode is a topological Hopf subalgebra, when it is topologically free. -/
theorem isTopologicalHopfSubalgebra_range {S : A →ₗ[k⟦X⟧] A} {f : A →ₐ[k⟦X⟧] A}
    (hfree : IsTopologicallyFree k f.range)
    (hΔ : ∀ x, Δ (f x) = completedTensorMap k f f (Δ x)) (hS : ∀ x, S (f x) = f (S x))
    (hsurj : Function.Surjective S) : IsTopologicalHopfSubalgebra k Δ S f.range where
  isTopologicallyFree := hfree
  comul_mem := by
    rintro _ ⟨x, rfl⟩
    refine ⟨completedTensorMap k f.rangeRestrict f.rangeRestrict (Δ x), ?_⟩
    exact (AlgHom.congr_fun (completedTensorMap_comp k f.range.val f.rangeRestrict f.range.val
      f.rangeRestrict) (Δ x)).symm.trans (hΔ x).symm
  antipode_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨S x, (hS x).symm⟩
  exists_antipode_eq := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨f y, ⟨y, rfl⟩, hS y⟩

end Core

end Hadic
