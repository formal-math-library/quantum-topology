/-
Evaluation of the matrices of bordisms on chains and cochains.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Numbers

/-!
# Evaluation of matrices of bordisms

The matrix of a bordism is a map between tensor products of complexes.  It has a value for each
family of chains at the incoming ends and each family of cochains at the outgoing ones.

If the matrix commutes with the differentials up to signs, then cycles and cocycles which differ by
boundaries have the same values; if it is homotopic to zero, then these values are zero.

## Main definitions

* `FurtherProofs.InstantonKnot.evaluation`: the values.
* `FurtherProofs.InstantonKnot.IsInDegree`: chains in one degree.
* `FurtherProofs.InstantonKnot.IsChainMap`: matrices which commute with the differentials up to
  signs.

## Main results

* `FurtherProofs.InstantonKnot.IsChainMap.evaluation_eq_zero`: boundaries are not seen.
* `FurtherProofs.InstantonKnot.evaluation_eq_zero_of_forall_eq`: matrices which are homotopic to
  zero.
-/

open Function Finset Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {S : ι → Type*}
  {S' : κ → Type*} [∀ i, Fintype (S i)] [∀ k, Fintype (S' k)]

/-- The number of the matrix `c` for chains at the incoming ends and cochains at the outgoing
ones. -/
def evaluation (c : (∀ i, S i) → (∀ k, S' k) → ℂ) : MultilinearMap ℂ (fun i => S i → ℂ)
    (MultilinearMap ℂ (fun k => S' k → ℂ) ℂ) :=
  ∑ x, ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap fun i => LinearMap.proj (x i)).smulRight
    (∑ y, c x y • (MultilinearMap.mkPiAlgebra ℂ κ ℂ).compLinearMap fun k => LinearMap.proj (y k))

theorem evaluation_apply (c : (∀ i, S i) → (∀ k, S' k) → ℂ) (a : ∀ i, S i → ℂ)
    (φ : ∀ k, S' k → ℂ) :
    evaluation c a φ = ∑ x, ∑ y, c x y * (∏ i, a i (x i)) * ∏ k, φ k (y k) := by
  simp [evaluation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem evaluation_swap (c : (∀ i, S i) → (∀ k, S' k) → ℂ) (a : ∀ i, S i → ℂ)
    (φ : ∀ k, S' k → ℂ) : evaluation (fun y x => c x y) φ a = evaluation c a φ := by
  rw [evaluation_apply, evaluation_apply, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem evaluation_sum {α : Type*} (A : Finset α) (c : α → (∀ i, S i) → (∀ k, S' k) → ℂ)
    (a : ∀ i, S i → ℂ) (φ : ∀ k, S' k → ℂ) :
    evaluation (fun x y => ∑ j ∈ A, c j x y) a φ = ∑ j ∈ A, evaluation (c j) a φ := by
  simp only [evaluation_apply, sum_mul]
  exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm

theorem evaluation_add (c c' : (∀ i, S i) → (∀ k, S' k) → ℂ) (a : ∀ i, S i → ℂ)
    (φ : ∀ k, S' k → ℂ) : evaluation (fun x y => c x y + c' x y) a φ =
      evaluation c a φ + evaluation c' a φ := by
  simp only [evaluation_apply, add_mul, sum_add_distrib]

theorem evaluation_sub (c c' : (∀ i, S i) → (∀ k, S' k) → ℂ) (a : ∀ i, S i → ℂ)
    (φ : ∀ k, S' k → ℂ) : evaluation (fun x y => c x y - c' x y) a φ =
      evaluation c a φ - evaluation c' a φ := by
  simp only [evaluation_apply, sub_mul, sum_sub_distrib]

theorem evaluation_mul (z : ℂ) (c : (∀ i, S i) → (∀ k, S' k) → ℂ) (a : ∀ i, S i → ℂ)
    (φ : ∀ k, S' k → ℂ) : evaluation (fun x y => z * c x y) a φ = z * evaluation c a φ := by
  simp only [evaluation_apply, mul_sum, mul_assoc]

/-- The map `T` of one factor is applied to the chain of this factor. -/
theorem evaluation_factor (c : (∀ i, S i) → (∀ k, S' k) → ℂ) (a : ∀ i, S i → ℂ)
    (φ : ∀ k, S' k → ℂ) (i : ι) (T : Matrix (S i) (S i) ℂ) :
    evaluation (fun x y => ∑ s, T (x i) s * c (update x i s) y) a φ =
      evaluation c (update a i (a i ᵥ* T)) φ := by
  let e : (∀ i, S i) × S i ≃ (∀ i, S i) × S i :=
    { toFun := fun q => (update q.1 i q.2, q.1 i)
      invFun := fun q => (update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : ∀ (b : S i → ℂ) (x : ∀ i, S i), ∏ j, update a i b j (x j) =
      b (x i) * ∏ j ∈ {i}ᶜ, a j (x j) := fun b x => by
    rw [Fintype.prod_eq_mul_prod_compl i, update_self]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [update_of_ne (by simpa using hj)])
  have h2 : ∀ x : ∀ i, S i, ∏ j, a j (x j) = a i (x i) * ∏ j ∈ {i}ᶜ, a j (x j) := fun x => by
    simpa using h1 (a i) x
  rw [evaluation_apply, evaluation_apply]
  refine sum_comm.trans ((sum_congr rfl fun y _ => ?_).trans sum_comm)
  simp only [h1, h2, sum_mul, vecMul, dotProduct, mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← e.sum_comp]
  refine sum_congr rfl fun q _ => ?_
  have h3 : ∏ j ∈ {i}ᶜ, a j (update q.1 i q.2 j) = ∏ j ∈ {i}ᶜ, a j (q.1 j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (by simpa using hj)]
  simp only [e, Equiv.coe_fn_mk, h3, update_self, update_idem, update_eq_self]
  ring

theorem evaluation_reindex {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι']
    [DecidableEq κ'] (e : ι' ≃ ι) (e' : κ' ≃ κ) (c : (∀ i, S (e i)) → (∀ k, S' (e' k)) → ℂ)
    (a : ∀ i, S i → ℂ) (φ : ∀ k, S' k → ℂ) :
    evaluation (fun x y => c (fun i => x (e i)) fun k => y (e' k)) a φ =
      evaluation c (fun i => a (e i)) fun k => φ (e' k) := by
  rw [evaluation_apply, evaluation_apply, ← (Equiv.piCongrLeft S e).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Equiv.piCongrLeft S' e').sum_comp]
  refine sum_congr rfl fun y _ => ?_
  rw [← e.prod_comp, ← e'.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]

variable {d : ∀ i, S i → ZMod 2} {d' : ∀ k, S' k → ZMod 2} {a : ∀ i, S i → ℂ}
  {φ : ∀ k, S' k → ℂ} {p : ι → ZMod 2} {q : κ → ZMod 2}

/-- The function `a` is different from zero only at generators of degree `p`. -/
def IsInDegree {S : Type*} (d : S → ZMod 2) (p : ZMod 2) (a : S → ℂ) : Prop :=
  ∀ s, a s ≠ 0 → d s = p

/-- A factor which depends on the degrees is a constant on chains and cochains with degrees. -/
theorem evaluation_degree (σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ)
    (c : (∀ i, S i) → (∀ k, S' k) → ℂ) (ha : ∀ i, IsInDegree (d i) (p i) (a i))
    (hφ : ∀ k, IsInDegree (d' k) (q k) (φ k)) :
    evaluation (fun x y => σ (fun i => d i (x i)) (fun k => d' k (y k)) * c x y) a φ =
      σ p q * evaluation c a φ := by
  rw [evaluation_apply, evaluation_apply, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : ∀ i, a i (x i) ≠ 0
  · by_cases hy : ∀ k, φ k (y k) ≠ 0
    · rw [funext fun i => ha i _ (hx i), funext fun k => hφ k _ (hy k)]
      ring
    · obtain ⟨k, hk⟩ := not_forall.1 hy
      rw [prod_eq_zero (mem_univ k) (not_not.1 hk)]
      simp
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [prod_eq_zero (mem_univ i) (not_not.1 hi)]
    simp

/-- Maps of odd degree are applied to the chains. -/
theorem evaluation_signedSum (r : ι → ℕ) (c : (∀ i, S i) → (∀ k, S' k) → ℂ)
    (T : ∀ i, Matrix (S i) (S i) ℂ) (ha : ∀ i, IsInDegree (d i) (p i) (a i))
    (hφ : ∀ k, IsInDegree (d' k) (q k) (φ k)) :
    evaluation (fun x y => signedSum T (fun x => c x y) x r d) a φ =
      ∑ i, degreeSign (∑ j with r i < r j, p j) *
        evaluation c (update a i (a i ᵥ* T i)) φ := by
  rw [show (fun x y => signedSum T (fun x => c x y) x r d) = fun x y => ∑ i,
    degreeSign (∑ j with r i < r j, d j (x j)) * ∑ s, T i (x i) s * c (update x i s) y from rfl,
    evaluation_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [evaluation_degree (fun p _ => degreeSign (∑ j with r i < r j, p j)) _ ha hφ,
    evaluation_factor]

theorem degreeSign_ne_zero (p : ZMod 2) : degreeSign p ≠ 0 := by
  unfold degreeSign
  split <;> simp

section Closed

variable {r : ι → ℕ} {r' : κ → ℕ} {c : (∀ i, S i) → (∀ k, S' k) → ℂ}
  {T : ∀ i, Matrix (S i) (S i) ℂ} {T' : ∀ k, Matrix (S' k) (S' k) ℂ}

/-- The part of a chain in one degree. -/
def degreePart {S : Type*} (d : S → ZMod 2) (p : ZMod 2) (a : S → ℂ) : S → ℂ :=
  fun s => if d s = p then a s else 0

theorem isInDegree_degreePart {S : Type*} (d : S → ZMod 2) (p : ZMod 2) (a : S → ℂ) :
    IsInDegree d p (degreePart d p a) := fun s hs => by
  by_contra h
  exact hs (if_neg h)

theorem sum_degreePart {S : Type*} (d : S → ZMod 2) (a : S → ℂ) : ∑ p, degreePart d p a = a := by
  ext s
  simp [degreePart]

theorem degreePart_vecMul {S : Type*} [Fintype S] {d : S → ZMod 2} {T : Matrix S S ℂ}
    (hT : ∀ s t, T s t ≠ 0 → d t = d s + 1) (p : ZMod 2) (a : S → ℂ) :
    degreePart d p (a ᵥ* T) = degreePart d (p + 1) a ᵥ* T := by
  ext t
  have h1 : ∀ u v : ZMod 2, u = v + 1 ↔ u + 1 = v := by decide
  have h2 : ∀ s, degreePart d (p + 1) a s * T s t = if d t = p then a s * T s t else 0 :=
      fun s => by
    by_cases hs : T s t = 0
    · simp [hs]
    · simp only [degreePart, hT s t hs, h1, ite_mul, zero_mul]
  calc degreePart d p (a ᵥ* T) t = if d t = p then ∑ s, a s * T s t else 0 := rfl
    _ = ∑ s, if d t = p then a s * T s t else 0 := by split <;> simp
    _ = (degreePart d (p + 1) a ᵥ* T) t := sum_congr rfl fun s _ => (h2 s).symm

theorem degreePart_vecMul_eq_zero {S : Type*} [Fintype S] {d : S → ZMod 2} {T : Matrix S S ℂ}
    (hT : ∀ s t, T s t ≠ 0 → d t = d s + 1) {a : S → ℂ} (ha : a ᵥ* T = 0) (p : ZMod 2) :
    degreePart d p a ᵥ* T = 0 := by
  have h1 : p + 1 + 1 = p := by revert p; decide
  rw [← h1, ← degreePart_vecMul hT, ha]
  ext s
  simp [degreePart]

/-- Chains and cochains are sums of chains and cochains in one degree. -/
theorem evaluation_eq_sum_degreePart (d : ∀ i, S i → ZMod 2) (d' : ∀ k, S' k → ZMod 2)
    (c : (∀ i, S i) → (∀ k, S' k) → ℂ) (a : ∀ i, S i → ℂ) (φ : ∀ k, S' k → ℂ) :
    evaluation c a φ = ∑ p : ι → ZMod 2, ∑ q : κ → ZMod 2,
      evaluation c (fun i => degreePart (d i) (p i) (a i))
        fun k => degreePart (d' k) (q k) (φ k) := by
  conv_lhs => rw [← funext fun i => sum_degreePart (d i) (a i),
    ← funext fun k => sum_degreePart (d' k) (φ k), MultilinearMap.map_sum]
  simp only [MultilinearMap.map_sum, _root_.sum_apply]
  exact sum_comm

/-- The matrix `c` is a chain map up to signs. -/
def IsChainMap (r : ι → ℕ) (r' : κ → ℕ) (d : ∀ i, S i → ZMod 2) (d' : ∀ k, S' k → ZMod 2)
    (T : ∀ i, Matrix (S i) (S i) ℂ) (T' : ∀ k, Matrix (S' k) (S' k) ℂ)
    (c : (∀ i, S i) → (∀ k, S' k) → ℂ) : Prop :=
  ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧ ∀ x y,
    signedSum T (fun x => c x y) x r d =
      σ (fun i => d i (x i)) (fun k => d' k (y k)) * signedSum T' (c x) y r' d'

theorem IsChainMap.swap (h : IsChainMap r r' d d' T T' c) :
    IsChainMap r' r d' d T' T fun y x => c x y := by
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨fun q p => (σ p q)⁻¹, fun q p => inv_ne_zero (hσ p q), fun y x => ?_⟩
  rw [h x y, inv_mul_cancel_left₀ (hσ _ _)]

/-- Boundaries are not seen. -/
theorem IsChainMap.evaluation_eq_zero_of_isInDegree (h : IsChainMap r r' d d' T T' c)
    (ha : ∀ i, IsInDegree (d i) (p i) (a i)) (hφ : ∀ k, IsInDegree (d' k) (q k) (φ k)) {i : ι}
    (ha' : ∀ j ≠ i, a j ᵥ* T j = 0) (hφ' : ∀ k, φ k ᵥ* T' k = 0) :
    evaluation c (update a i (a i ᵥ* T i)) φ = 0 := by
  obtain ⟨σ, hσ, h⟩ := h
  have h1 := evaluation_signedSum r c T ha hφ
  rw [sum_eq_single i (fun j _ hj => by rw [ha' j hj, MultilinearMap.map_update_zero]; simp)
    (fun hi => absurd (mem_univ i) hi)] at h1
  have h2 : evaluation (fun x y => signedSum T (fun x => c x y) x r d) a φ = 0 := by
    simp only [h]
    rw [evaluation_degree σ _ ha hφ, ← evaluation_swap,
      evaluation_signedSum r' (fun y x => c x y) T' hφ ha]
    simp [hφ']
  exact (mul_eq_zero.1 (h1.symm.trans h2)).resolve_left (degreeSign_ne_zero _)

theorem IsChainMap.evaluation_eq_zero (h : IsChainMap r r' d d' T T' c)
    (hT : ∀ i s t, T i s t ≠ 0 → d i t = d i s + 1)
    (hT' : ∀ k s t, T' k s t ≠ 0 → d' k t = d' k s + 1) {i : ι} (b : S i → ℂ)
    (ha : ∀ j ≠ i, a j ᵥ* T j = 0) (hφ : ∀ k, φ k ᵥ* T' k = 0) :
    evaluation c (update a i (b ᵥ* T i)) φ = 0 := by
  rw [evaluation_eq_sum_degreePart d d']
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  convert h.evaluation_eq_zero_of_isInDegree (i := i) (p := update p i (p i + 1))
    (a := update (fun j => degreePart (d j) (p j) (a j)) i (degreePart (d i) (p i + 1) b))
    (fun j => ?_) (fun k => isInDegree_degreePart (d' k) (q k) (φ k)) (fun j hj => ?_)
    (fun k => degreePart_vecMul_eq_zero (hT' k) (hφ k) _) using 3
  · ext1 j
    rcases eq_or_ne j i with rfl | hj
    · simp [degreePart_vecMul (hT j)]
    · simp [hj]
  · rcases eq_or_ne j i with rfl | hj
    · simpa using isInDegree_degreePart (d j) (p j + 1) b
    · simpa [hj] using isInDegree_degreePart (d j) (p j) (a j)
  · simpa [hj] using degreePart_vecMul_eq_zero (hT j) (ha j hj) (p j)

/-- Matrices which are homotopic to zero vanish on cycles and cocycles. -/
theorem evaluation_eq_zero_of_forall_eq (hT : ∀ i s t, T i s t ≠ 0 → d i t = d i s + 1)
    (hT' : ∀ k s t, T' k s t ≠ 0 → d' k t = d' k s + 1) (h : (∀ i, S i) → (∀ k, S' k) → ℂ)
    (σ σ' : (ι → ZMod 2) → (κ → ZMod 2) → ℂ) (hc : ∀ x y, c x y =
      σ (fun i => d i (x i)) (fun k => d' k (y k)) * signedSum T (fun x => h x y) x r d +
        σ' (fun i => d i (x i)) (fun k => d' k (y k)) * signedSum T' (h x) y r' d')
    (ha : ∀ i, a i ᵥ* T i = 0) (hφ : ∀ k, φ k ᵥ* T' k = 0) : evaluation c a φ = 0 := by
  rw [evaluation_eq_sum_degreePart d d']
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  have h1 := fun i => isInDegree_degreePart (d i) (p i) (a i)
  have h2 := fun k => isInDegree_degreePart (d' k) (q k) (φ k)
  have h3 := fun i => degreePart_vecMul_eq_zero (hT i) (ha i) (p i)
  have h4 := fun k => degreePart_vecMul_eq_zero (hT' k) (hφ k) (q k)
  rw [show c = fun x y => _ from funext fun x => funext (hc x), evaluation_add,
    evaluation_degree σ _ h1 h2,
    evaluation_degree σ' _ h1 h2, evaluation_signedSum r h T h1 h2, ← evaluation_swap,
    evaluation_signedSum r' (fun y x => h x y) T' h2 h1]
  simp [h3, h4]

end Closed

end FurtherProofs.InstantonKnot
