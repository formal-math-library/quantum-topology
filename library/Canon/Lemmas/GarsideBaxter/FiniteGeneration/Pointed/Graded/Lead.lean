/-
Leading parts of linear maps between spaces with weighted bases.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Leading parts of linear maps

A weighted basis filters a space by the spans of the vectors of weight at least `n`.  A filtered
linear map has a leading part, which keeps between basis vectors the entries of equal weight.
Taking leading parts commutes with composition and with tensor products, so it carries every
identity between filtered maps to their associated graded.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.WeightedBasis`: a basis with natural weights.
* `GarsideBaxter.FiniteGeneration.Pointed.WeightedBasis.lead`: the leading part of a map.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.WeightedBasis.lead_comp`,
  `GarsideBaxter.FiniteGeneration.Pointed.WeightedBasis.lead_map`: functoriality.
-/

noncomputable section

open TensorProduct Module

namespace GarsideBaxter.FiniteGeneration.Pointed

/-- A basis with natural weights. -/
structure WeightedBasis (k M σ : Type*) [Field k] [AddCommGroup M] [Module k M] where
  /-- The basis. -/
  basis : Basis σ k M
  /-- The weights. -/
  weight : σ → ℕ

namespace WeightedBasis

variable {k M N P M' N' σ τ υ σ' τ' : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] [AddCommGroup M'] [Module k M']
  [AddCommGroup N'] [Module k N']
  (B : WeightedBasis k M σ) (C : WeightedBasis k N τ) (D : WeightedBasis k P υ)
  (B' : WeightedBasis k M' σ') (C' : WeightedBasis k N' τ')

/-- The part of weight `n`. -/
def part (n : ℕ) : M →ₗ[k] M :=
  B.basis.constr k fun i => if B.weight i = n then B.basis i else 0

/-- The span of the vectors of weight at least `n`. -/
def above (n : ℕ) : Submodule k M := Submodule.span k (B.basis '' {i | n ≤ B.weight i})

/-- The part of a basis vector. -/
theorem part_basis (n : ℕ) (i : σ) :
    B.part n (B.basis i) = if B.weight i = n then B.basis i else 0 :=
  Basis.constr_basis ..

/-- The coordinates of a part. -/
theorem repr_part (n : ℕ) (x : M) (i : σ) :
    B.basis.repr (B.part n x) i = if B.weight i = n then B.basis.repr x i else 0 := by
  have h : (Finsupp.lapply i : (σ →₀ k) →ₗ[k] k) ∘ₗ B.basis.repr.toLinearMap ∘ₗ B.part n =
      if B.weight i = n then (Finsupp.lapply i : (σ →₀ k) →ₗ[k] k) ∘ₗ B.basis.repr.toLinearMap
        else 0 := B.basis.ext fun j => by
    by_cases hij : j = i
    · subst hij
      by_cases hj : B.weight j = n <;> simp [part_basis, hj]
    · by_cases hj : B.weight j = n <;> by_cases hi : B.weight i = n <;>
        simp [part_basis, hj, hi, hij]
  have := LinearMap.congr_fun h x
  split_ifs at this ⊢ <;> simpa using this

/-- The filtration, by coordinates. -/
theorem mem_above {n : ℕ} {x : M} :
    x ∈ B.above n ↔ ∀ i, B.weight i < n → B.basis.repr x i = 0 := by
  rw [above, Basis.mem_span_image, Set.subset_def]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, not_imp_comm, Set.mem_ofPred_eq, not_le]

/-- The filtration starts with the whole space. -/
theorem above_zero : B.above 0 = ⊤ :=
  eq_top_iff.2 fun _ _ => B.mem_above.2 fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- The filtration decreases. -/
theorem above_antitone {m n : ℕ} (h : m ≤ n) : B.above n ≤ B.above m :=
  fun _ hx => B.mem_above.2 fun i hi => B.mem_above.1 hx i (hi.trans_le h)

/-- A basis vector lies as deep as its weight. -/
theorem basis_mem_above {n : ℕ} {i : σ} (h : n ≤ B.weight i) : B.basis i ∈ B.above n :=
  Submodule.subset_span ⟨i, h, rfl⟩

/-- A part lies as deep as its weight. -/
theorem part_mem_above (n : ℕ) (x : M) : B.part n x ∈ B.above n :=
  B.mem_above.2 fun i hi => by rw [B.repr_part, if_neg hi.ne]

/-- The parts below the depth of a vector vanish. -/
theorem part_eq_zero {m n : ℕ} (h : m < n) {x : M} (hx : x ∈ B.above n) : B.part m x = 0 := by
  refine B.basis.repr.injective (Finsupp.ext fun i => ?_)
  rw [B.repr_part, map_zero, Finsupp.zero_apply]
  split_ifs with hi
  · exact B.mem_above.1 hx i (hi ▸ h)
  · rfl

/-- An element differs from its part by a higher term. -/
theorem sub_part_mem_above {n : ℕ} {x : M} (hx : x ∈ B.above n) :
    x - B.part n x ∈ B.above (n + 1) := B.mem_above.2 fun i hi => by
  rw [map_sub, Finsupp.sub_apply, B.repr_part]
  split_ifs with h
  · exact sub_self _
  · rw [B.mem_above.1 hx i (by omega), sub_zero]

/-- Taking a part is idempotent. -/
theorem part_part (n : ℕ) (x : M) : B.part n (B.part n x) = B.part n x := by
  refine B.basis.repr.injective (Finsupp.ext fun i => ?_)
  simp only [B.repr_part]
  split_ifs <;> rfl

/-- A map is filtered when it does not lower the weights. -/
def IsFiltered (f : M →ₗ[k] N) : Prop := ∀ i, f (B.basis i) ∈ C.above (B.weight i)

/-- A map is homogeneous when it keeps the weights. -/
def IsHomogeneous (f : M →ₗ[k] N) : Prop :=
  ∀ i, C.part (B.weight i) (f (B.basis i)) = f (B.basis i)

/-- The leading part of a map: the entries of equal weight. -/
def lead (f : M →ₗ[k] N) : M →ₗ[k] N :=
  B.basis.constr k fun i => C.part (B.weight i) (f (B.basis i))

variable {B C D B' C'}

/-- The leading part on a basis vector. -/
theorem lead_basis (f : M →ₗ[k] N) (i : σ) :
    B.lead C f (B.basis i) = C.part (B.weight i) (f (B.basis i)) :=
  Basis.constr_basis ..

/-- A filtered map respects the filtrations. -/
theorem IsFiltered.apply_mem {f : M →ₗ[k] N} (hf : B.IsFiltered C f) {n : ℕ} {x : M}
    (hx : x ∈ B.above n) : f x ∈ C.above n := by
  refine (Submodule.span_le.2 ?_ : B.above n ≤ (C.above n).comap f) hx
  rintro _ ⟨i, hi, rfl⟩
  exact C.above_antitone hi (hf i)

/-- The leading part of a filtered map on the leading part of a vector. -/
theorem IsFiltered.lead_part {f : M →ₗ[k] N} (hf : B.IsFiltered C f) {n : ℕ} {x : M}
    (hx : x ∈ B.above n) : B.lead C f (B.part n x) = C.part n (f x) := by
  have h : B.lead C f ∘ₗ B.part n = C.part n ∘ₗ f ∘ₗ B.part n := B.basis.ext fun i => by
    simp only [LinearMap.comp_apply, part_basis]
    split_ifs with hi
    · rw [lead_basis, hi]
    · simp
  have h' := C.part_eq_zero n.lt_succ_self (hf.apply_mem (B.sub_part_mem_above hx))
  rw [map_sub, map_sub, sub_eq_zero] at h'
  exact (LinearMap.congr_fun h x).trans h'.symm

/-- Filtered maps compose. -/
theorem IsFiltered.comp {g : N →ₗ[k] P} (hg : C.IsFiltered D g) {f : M →ₗ[k] N}
    (hf : B.IsFiltered C f) : B.IsFiltered D (g ∘ₗ f) :=
  fun i => hg.apply_mem (hf i)

/-- **The leading part of a composite.** -/
theorem lead_comp {g : N →ₗ[k] P} (hg : C.IsFiltered D g) {f : M →ₗ[k] N}
    (hf : B.IsFiltered C f) : B.lead D (g ∘ₗ f) = C.lead D g ∘ₗ B.lead C f :=
  B.basis.ext fun i => by
    rw [LinearMap.comp_apply, lead_basis, lead_basis, hg.lead_part (hf i), LinearMap.comp_apply]

/-- A homogeneous map is filtered. -/
theorem IsHomogeneous.isFiltered {f : M →ₗ[k] N} (hf : B.IsHomogeneous C f) :
    B.IsFiltered C f := fun i => hf i ▸ C.part_mem_above _ _

/-- A homogeneous map is its own leading part. -/
theorem IsHomogeneous.lead_eq {f : M →ₗ[k] N} (hf : B.IsHomogeneous C f) : B.lead C f = f :=
  B.basis.ext fun i => by rw [lead_basis, hf i]

/-- The identity is homogeneous. -/
theorem isHomogeneous_id : B.IsHomogeneous B LinearMap.id :=
  fun i => by simp [part_basis]

/-- A map carrying basis vectors to basis vectors of the same weight is homogeneous. -/
theorem isHomogeneous_of_basis {f : M →ₗ[k] N} (e : σ → τ)
    (h : ∀ i, f (B.basis i) = C.basis (e i)) (hw : ∀ i, C.weight (e i) = B.weight i) :
    B.IsHomogeneous C f := fun i => by rw [h, part_basis, if_pos (hw i)]

variable (B B')

/-- The weighted basis of a tensor product. -/
def tensor : WeightedBasis k (M ⊗[k] M') (σ × σ') where
  basis := B.basis.tensorProduct B'.basis
  weight p := B.weight p.1 + B'.weight p.2

variable (k) in
/-- The weighted basis of the scalars. -/
def scalar : WeightedBasis k k Unit where
  basis := Basis.singleton Unit k
  weight _ := 0

variable {B B'}

/-- The part of a tensor is the tensor of the parts. -/
theorem part_tmul {m n : ℕ} {x : M} {y : M'} (hx : x ∈ B.above m) (hy : y ∈ B'.above n) :
    (B.tensor B').part (m + n) (x ⊗ₜ y) = B.part m x ⊗ₜ B'.part n y := by
  refine (B.tensor B').basis.repr.injective (Finsupp.ext fun p => ?_)
  obtain ⟨i, j⟩ := p
  rw [repr_part]
  simp only [tensor, Basis.tensorProduct_repr_tmul_apply, repr_part, smul_eq_mul]
  rcases lt_trichotomy (B.weight i) m with hi | hi | hi
  · simp [B.mem_above.1 hx i hi]
  · rcases lt_trichotomy (B'.weight j) n with hj | hj | hj
    · simp [B'.mem_above.1 hy j hj]
    · simp [hi, hj]
    · rw [if_neg (by omega), if_neg (show B'.weight j ≠ n by omega), zero_mul]
  · rcases lt_or_ge (B'.weight j) n with hj | hj
    · simp [B'.mem_above.1 hy j hj]
    · rw [if_neg (by omega), if_neg (show B.weight i ≠ m by omega), mul_zero]

/-- Depths add under tensor products. -/
theorem tmul_mem_above {m n : ℕ} {x : M} {y : M'} (hx : x ∈ B.above m) (hy : y ∈ B'.above n) :
    x ⊗ₜ y ∈ (B.tensor B').above (m + n) := by
  refine mem_above _ |>.2 fun ⟨i, j⟩ h => ?_
  simp only [tensor] at h
  simp only [tensor, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
  rcases lt_or_ge (B.weight i) m with hi | hi
  · simp [B.mem_above.1 hx i hi]
  · simp [B'.mem_above.1 hy j (by omega)]

/-- The basis of a tensor product. -/
theorem tensor_basis (i : σ) (j : σ') :
    (B.tensor B').basis (i, j) = B.basis i ⊗ₜ B'.basis j :=
  Basis.tensorProduct_apply ..

/-- Tensor products of filtered maps are filtered. -/
theorem IsFiltered.map {f : M →ₗ[k] N} (hf : B.IsFiltered C f) {g : M' →ₗ[k] N'}
    (hg : B'.IsFiltered C' g) :
    (B.tensor B').IsFiltered (C.tensor C') (TensorProduct.map f g) := fun ⟨i, j⟩ => by
  rw [tensor_basis, TensorProduct.map_tmul]
  exact tmul_mem_above (hf i) (hg j)

/-- **The leading part of a tensor product.** -/
theorem lead_map {f : M →ₗ[k] N} (hf : B.IsFiltered C f) {g : M' →ₗ[k] N'}
    (hg : B'.IsFiltered C' g) :
    (B.tensor B').lead (C.tensor C') (TensorProduct.map f g) =
      TensorProduct.map (B.lead C f) (B'.lead C' g) :=
  (B.tensor B').basis.ext fun ⟨i, j⟩ => by
    rw [lead_basis, tensor_basis, TensorProduct.map_tmul, TensorProduct.map_tmul, lead_basis,
      lead_basis]
    exact part_tmul (hf i) (hg j)

end WeightedBasis

end GarsideBaxter.FiniteGeneration.Pointed
