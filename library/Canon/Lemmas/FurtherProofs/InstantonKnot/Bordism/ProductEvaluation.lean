/-
Evaluation of products of matrices on tensor products of complexes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Evaluation

/-!
# Evaluation of products

Two bordisms which meet at some of their ends have the product of their matrices.  Its values are
sums over the generators at these ends.

## Main results

* `FurtherProofs.InstantonKnot.evaluation_eq_sum_inr`: the evaluation of some of the cochains
  after the others.
* `FurtherProofs.InstantonKnot.IsChainMap.signedSum_inr_eq_zero`: what is left of a chain map
  after cycles and cocycles is closed.
* `FurtherProofs.InstantonKnot.evaluation_mul_evaluation`: the values of a product.
-/

open Function Finset Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {S : ι → Type*}
  [∀ i, Fintype (S i)] {d : ∀ i, S i → ZMod 2} {a : ∀ i, S i → ℂ} {p : ι → ZMod 2}

section Sum

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
  {R : κ₁ ⊕ κ₂ → Type*} [∀ k, Fintype (R k)]

theorem sum_pi_sum {M : Type*} [AddCommMonoid M] (F : (∀ k, R k) → M) :
    ∑ y, F y = ∑ s : ∀ k, R (.inr k), ∑ y : ∀ k, R (.inl k), F (Sum.rec y s) := by
  rw [← (Equiv.sumPiEquivProdPi R).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The evaluation of some of the cochains after the others. -/
theorem evaluation_eq_sum_inr (c : (∀ i, S i) → (∀ k, R k) → ℂ) (a : ∀ i, S i → ℂ)
    (φ : ∀ k, R k → ℂ) : evaluation c a φ = ∑ s : ∀ k, R (.inr k),
      evaluation (fun x y => c x (Sum.rec y s)) a (fun k => φ (.inl k)) *
        ∏ k, φ (.inr k) (s k) := by
  simp only [evaluation_apply, sum_pi_sum (R := R), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum_type]
  ring

theorem signedSum_sumRec {T' : ∀ k, Matrix (R k) (R k) ℂ} {r' : κ₁ ⊕ κ₂ → ℕ}
    (hr : ∀ k j, r' (.inl k) < r' (.inr j)) (d' : ∀ k, R k → ZMod 2) (f : (∀ k, R k) → ℂ)
    (y : ∀ k, R (.inl k)) (s : ∀ k, R (.inr k)) :
    signedSum T' f (Sum.rec y s) r' d' =
      ∑ k, degreeSign (∑ l with r' (.inl k) < r' l, d' l (Sum.rec y s l)) *
          ∑ t, T' (.inl k) (y k) t * f (Sum.rec (update y k t) s) +
        signedSum (fun k => T' (.inr k)) (fun s => f (Sum.rec y s)) s (fun k => r' (.inr k))
          fun k => d' (.inr k) := by
  rw [signedSum, Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun k _ => by simp only [Sum.rec_update_left]
  · refine sum_congr rfl fun k _ => ?_
    congr 2
    · rw [sum_filter, Fintype.sum_sum_type, sum_filter]
      simp [(hr _ _).not_gt]
    · exact funext fun t => by simp only [Sum.rec_update_right]

/-- What is left of a chain map after closed chains and cochains is closed. -/
theorem IsChainMap.signedSum_inr_eq_zero {r : ι → ℕ} {T : ∀ i, Matrix (S i) (S i) ℂ}
    {T' : ∀ k, Matrix (R k) (R k) ℂ} {r' : κ₁ ⊕ κ₂ → ℕ} {d' : ∀ k, R k → ZMod 2}
    {c : (∀ i, S i) → (∀ k, R k) → ℂ} (h : IsChainMap r r' d d' T T' c)
    (hr : ∀ k j, r' (.inl k) < r' (.inr j)) {φ : ∀ k, R (.inl k) → ℂ} {q : κ₁ → ZMod 2}
    (ha : ∀ i, IsInDegree (d i) (p i) (a i)) (hφ : ∀ k, IsInDegree (d' (.inl k)) (q k) (φ k))
    (ha' : ∀ i, a i ᵥ* T i = 0) (hφ' : ∀ k, φ k ᵥ* T' (.inl k) = 0) (s : ∀ k, R (.inr k)) :
    signedSum (fun k => T' (.inr k)) (fun s => evaluation (fun x y => c x (Sum.rec y s)) a φ) s
      (fun k => r' (.inr k)) (fun k => d' (.inr k)) = 0 := by
  obtain ⟨σ, hσ, h⟩ := h
  have h1 : ∀ (y : ∀ k, R (.inl k)), (fun l => d' l (Sum.rec y s l)) =
      (Sum.rec (fun k => d' (.inl k) (y k)) (fun k => d' (.inr k) (s k)) : κ₁ ⊕ κ₂ → ZMod 2) :=
    fun y => by ext (k | k) <;> rfl
  have h2 := evaluation_signedSum r (fun x y => c x (Sum.rec y s)) T ha hφ
  simp only [ha', MultilinearMap.map_update_zero, _root_.zero_apply, mul_zero,
    sum_const_zero, h, h1] at h2
  rw [evaluation_degree (d' := fun k => d' (.inl k))
    (fun p q => σ p (Sum.rec q fun k => d' (.inr k) (s k))) _ ha hφ] at h2
  replace h2 := (mul_eq_zero.1 h2).resolve_left (hσ _ _)
  simp only [signedSum_sumRec hr, evaluation_add, evaluation_sum] at h2
  rw [sum_eq_zero fun k _ => ?_, zero_add] at h2
  · simpa only [signedSum, evaluation_sum, evaluation_mul] using h2
  · have h3 : ∀ y : ∀ k, R (.inl k), ∑ l with r' (.inl k) < r' l, d' l (Sum.rec y s l) =
        ∑ l with r' (.inl k) < r' l, (Sum.rec (fun k => d' (.inl k) (y k))
          (fun k => d' (.inr k) (s k)) : κ₁ ⊕ κ₂ → ZMod 2) l := fun y =>
      sum_congr rfl fun l _ => congrFun (h1 y) l
    simp only [h3]
    rw [evaluation_degree (d' := fun k => d' (.inl k)) (fun _ q => degreeSign
      (∑ l with r' (.inl k) < r' l, (Sum.rec q (fun k => d' (.inr k) (s k)) :
        κ₁ ⊕ κ₂ → ZMod 2) l)) _ ha hφ, ← evaluation_swap,
      evaluation_factor (fun y x => c x (Sum.rec y s)), hφ', MultilinearMap.map_update_zero]
    simp

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {Q : ι₁ ⊕ ι₂ → Type*} [∀ i, Fintype (Q i)]

/-- The evaluation of a product. -/
theorem evaluation_mul_evaluation (A : (∀ i, Q (.inl i)) → (∀ k, R (.inl k)) → ℂ)
    (B : (∀ i, Q (.inr i)) → (∀ k, R (.inr k)) → ℂ) (a : ∀ i, Q i → ℂ) (φ : ∀ k, R k → ℂ) :
    evaluation (fun x y => A (fun i => x (.inl i)) (fun k => y (.inl k)) *
      B (fun i => x (.inr i)) fun k => y (.inr k)) a φ =
        evaluation A (fun i => a (.inl i)) (fun k => φ (.inl k)) *
          evaluation B (fun i => a (.inr i)) fun k => φ (.inr k) := by
  simp only [evaluation_apply, sum_pi_sum (R := R), sum_pi_sum (R := Q), Fintype.prod_sum_type]
  rw [mul_comm, sum_mul]
  refine sum_congr rfl fun x₂ _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y₂ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x₁ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y₁ _ => by ring

/-- No chains are left out if there are none. -/
theorem evaluation_eq_of_isEmpty [IsEmpty ι₂] (c : (∀ i, Q i) → (∀ i, S i) → ℂ)
    (b : ∀ i, Q i → ℂ) (a : ∀ i, S i → ℂ) : evaluation c b a =
      evaluation (fun x y => c (Sum.rec x isEmptyElim) y) (fun i => b (.inl i)) a := by
  rw [← evaluation_swap, evaluation_eq_sum_inr, Fintype.sum_subsingleton _ isEmptyElim,
    ← evaluation_swap fun x y => c (Sum.rec x isEmptyElim) y]
  simp

end Sum

/-- A pairing with a matrix of finite rank in each factor. -/
theorem sum_mul_prod_mul {S : ι → Type*} [∀ i, Fintype (S i)] {β : ι → Type*} [∀ i, Fintype (β i)]
    {P : ∀ i, Matrix (S i) (S i) ℂ} {u v : ∀ i, β i → S i → ℂ}
    (hP : ∀ i s t, P i s t = ∑ b, u i b s * v i b t) (f g : (∀ i, S i) → ℂ) :
    ∑ x, ∑ y, f x * (∏ i, P i (x i) (y i)) * g y = ∑ b : ∀ i, β i,
      (∑ x, f x * ∏ i, u i (b i) (x i)) * ∑ y, g y * ∏ i, v i (b i) (y i) := by
  simp only [hP, Finset.prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, sum_mul, mul_sum]
  refine ((sum_congr rfl fun x _ => sum_comm).trans sum_comm).trans
    (sum_congr rfl fun b _ => sum_comm.trans ?_)
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

theorem signedSum_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    {r r' : ι → ℕ} (h : ∀ i j, r i < r j ↔ r' i < r' j) (T : ∀ i, Matrix (S i) (S i) ℂ)
    (f : (∀ i, S i) → ℂ) (x : ∀ i, S i) (d : ∀ i, S i → ZMod 2) :
    signedSum T f x r d = signedSum T f x r' d := by
  simp only [signedSum, h]

end FurtherProofs.InstantonKnot
