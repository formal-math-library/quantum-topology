/-
Comatrices over a Hopf algebra and their invariant vectors.
-/
import Canon.Lemmas.Hopf.Antipode
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Comatrices over a Hopf algebra

A comatrix over a coalgebra `H` is a square matrix `M` with `Δ Mᵢⱼ = ∑ Mᵢₗ ⊗ Mₗⱼ` and
`ε Mᵢⱼ = δᵢⱼ`: a comodule with a chosen basis. A vector `c` of scalars is invariant under `M`
when `∑ⱼ cⱼ Mᵢⱼ = cᵢ 1`.

* `Hopf.IsComatrix`, `Hopf.comatrixProd`, `Hopf.invariantVectors`: comatrices, the comatrix of
  a tensor product of comodules and the space of invariant vectors.
* `Hopf.regularComatrix`: the comatrix of the regular comodule in a basis.
* `Hopf.mem_invariantVectors_swap`: for an involutive antipode, interchanging the two factors
  of a tensor product preserves invariant vectors.
* `Hopf.invariantVectorsEquiv`: the invariant vectors of a tensor product of any comodule with
  the regular one are a copy of that comodule.
-/

open HopfAlgebra TensorProduct Module
open Coalgebra (comul counit rTensor_counit_comul lTensor_counit_comul coassoc_apply)

namespace Hopf

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (k) in
/-- A matrix of elements of a coalgebra with `Δ Mᵢⱼ = ∑ Mᵢₗ ⊗ Mₗⱼ` and `ε Mᵢⱼ = δᵢⱼ`. -/
structure IsComatrix (M : Matrix ι ι H) : Prop where
  /-- The coproduct of an entry is a matrix product. -/
  comul_eq : ∀ i j, comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j
  /-- The counit of the matrix is the identity matrix. -/
  counit_eq : ∀ i j, counit (R := k) (M i j) = if i = j then 1 else 0

/-- The comatrix of a tensor product of two comodules: the entry at `((i, a), (j, b))` is
`M i j * N a b`. -/
def comatrixProd (M : Matrix ι ι H) (N : Matrix κ κ H) : Matrix (ι × κ) (ι × κ) H :=
  Matrix.of fun x y => M x.1 y.1 * N x.2 y.2

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- An entry of the comatrix of a tensor product. -/
@[simp]
theorem comatrixProd_apply (M : Matrix ι ι H) (N : Matrix κ κ H) (x y : ι × κ) :
    comatrixProd M N x y = M x.1 y.1 * N x.2 y.2 := rfl

namespace IsComatrix

variable {M : Matrix ι ι H} {N : Matrix κ κ H}

/-- The entries of `S M` are a left inverse of `M`. -/
theorem sum_antipode_mul (hM : IsComatrix k M) (i j : ι) :
    ∑ l, antipode k (M i l) * M l j = if i = j then 1 else 0 := by
  have h := sum_antipode_mul_eq_algebraMap_counit (R := k) (a := M i j)
    ⟨(Finset.univ : Finset ι), fun l => M i l, fun l => M l j, (hM.comul_eq i j).symm⟩
  simpa [hM.counit_eq, apply_ite (algebraMap k H)] using h

/-- The entries of `S M` are a right inverse of `M`. -/
theorem sum_mul_antipode (hM : IsComatrix k M) (i j : ι) :
    ∑ l, M i l * antipode k (M l j) = if i = j then 1 else 0 := by
  have h := sum_mul_antipode_eq_algebraMap_counit (R := k) (a := M i j)
    ⟨(Finset.univ : Finset ι), fun l => M i l, fun l => M l j, (hM.comul_eq i j).symm⟩
  simpa [hM.counit_eq, apply_ite (algebraMap k H)] using h

/-- For an involutive antipode also the reversed products of `M` and `S M` are trivial. -/
theorem sum_antipode_mul_transpose (hM : IsComatrix k M)
    (hS : ∀ x : H, antipode k (antipode k x) = x) (i j : ι) :
    ∑ l, antipode k (M l j) * M i l = if i = j then 1 else 0 := by
  calc ∑ l, antipode k (M l j) * M i l
      = antipode k (∑ l, antipode k (M i l) * M l j) := by
        rw [map_sum]
        simp [antipode_mul_antidistrib, hS]
    _ = if i = j then 1 else 0 := by
        rw [hM.sum_antipode_mul, apply_ite (antipode k (A := H)), antipode_one, map_zero]

/-- The tensor product of two comodules is a comodule. -/
theorem prod (hM : IsComatrix k M) (hN : IsComatrix k N) :
    IsComatrix k (comatrixProd M N) where
  comul_eq x y := by
    rw [comatrixProd_apply, Bialgebra.comul_mul, hM.comul_eq, hN.comul_eq, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    simp
  counit_eq x y := by
    rw [comatrixProd_apply, Bialgebra.counit_mul, hM.counit_eq, hN.counit_eq,
      ite_zero_mul_ite_zero, mul_one]
    exact if_congr Prod.ext_iff.symm rfl rfl

/-- A comatrix may be reindexed. -/
theorem reindex (hM : IsComatrix k M) (e : κ ≃ ι) : IsComatrix k (M.submatrix e e) where
  comul_eq a b := by
    simp only [Matrix.submatrix_apply, hM.comul_eq]
    exact (e.sum_comp fun l => M (e a) l ⊗ₜ[k] M l (e b)).symm
  counit_eq a b := by simp [hM.counit_eq]

end IsComatrix

variable (k) in
/-- The vectors `c` with `∑ⱼ cⱼ Mᵢⱼ = cᵢ 1` for every `i`. -/
def invariantVectors (M : Matrix ι ι H) : Submodule k (ι → k) where
  carrier := {c | ∀ i, ∑ j, c j • M i j = c i • (1 : H)}
  zero_mem' i := by simp
  add_mem' := fun {c d} hc hd i => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc i, hd i]
  smul_mem' a c hc i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hc i]

omit [DecidableEq ι] in
/-- Membership in the invariant vectors. -/
theorem mem_invariantVectors {M : Matrix ι ι H} {c : ι → k} :
    c ∈ invariantVectors k M ↔ ∀ i, ∑ j, c j • M i j = c i • (1 : H) := Iff.rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reindexing carries invariant vectors to invariant vectors. -/
theorem mem_invariantVectors_submatrix {M : Matrix ι ι H} (e : κ ≃ ι) {c : κ → k} :
    c ∈ invariantVectors k (M.submatrix e e) ↔ c ∘ e.symm ∈ invariantVectors k M := by
  simp only [mem_invariantVectors, Matrix.submatrix_apply, Function.comp_apply]
  constructor <;> intro h i
  · have := h (e.symm i)
    rw [← e.sum_comp]
    simpa using this
  · have := h (e i)
    rw [← e.sum_comp] at this
    simpa using this

omit [DecidableEq κ] in
/-- For an involutive antipode the flip of two tensor factors preserves invariant vectors. -/
theorem mem_invariantVectors_swap {M : Matrix ι ι H} {N : Matrix κ κ H} (hM : IsComatrix k M)
    (hS : ∀ x : H, antipode k (antipode k x) = x) {c : ι × κ → k}
    (hc : c ∈ invariantVectors k (comatrixProd M N)) :
    c ∘ Prod.swap ∈ invariantVectors k (comatrixProd N M) := by
  classical
  have h1 : ∀ a j, ∑ b, c (a, b) • N j b = ∑ i, c (i, j) • antipode k (M a i) := by
    intro a j
    calc ∑ b, c (a, b) • N j b
        = ∑ x, ∑ b, c (x, b) • ((if a = x then (1 : H) else 0) * N j b) := by simp
      _ = ∑ x, ∑ b, ∑ i, antipode k (M a i) * (c (x, b) • (M i x * N j b)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← hM.sum_antipode_mul a x, Finset.sum_mul, Finset.smul_sum]
          simp only [mul_smul_comm, mul_assoc]
      _ = ∑ i, antipode k (M a i) * ∑ y : ι × κ, c y • comatrixProd M N (i, j) y := by
          simp only [Fintype.sum_prod_type, comatrixProd_apply, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      _ = ∑ i, c (i, j) • antipode k (M a i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mem_invariantVectors.1 hc (i, j), mul_smul_comm, mul_one]
  intro x
  obtain ⟨j, i⟩ := x
  simp only [Fintype.sum_prod_type, Function.comp_apply, Prod.swap_prod_mk, comatrixProd_apply]
  calc ∑ b, ∑ a, c (a, b) • (N j b * M i a)
      = ∑ a, (∑ b, c (a, b) • N j b) * M i a := by
        rw [Finset.sum_comm]
        simp [Finset.sum_mul]
    _ = ∑ i', c (i', j) • ∑ a, antipode k (M a i') * M i a := by
        simp only [h1, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
        rw [Finset.sum_comm]
    _ = c (i, j) • 1 := by simp [hM.sum_antipode_mul_transpose hS]

variable (b : Basis ι k H)

/-- The comatrix of the regular comodule in a basis: `Δ eⱼ = ∑ᵢ eᵢ ⊗ Mᵢⱼ`. -/
noncomputable def regularComatrix : Matrix ι ι H :=
  Matrix.of fun i j => TensorProduct.lid k H ((b.coord i).rTensor H (comul (b j)))

omit [DecidableEq ι] in
/-- `∑ᵢ eᵢ ⊗ Mᵢⱼ = Δ eⱼ`. -/
theorem sum_tmul_regularComatrix (j : ι) :
    ∑ i, b i ⊗ₜ[k] regularComatrix b i j = comul (b j) := by
  simp only [regularComatrix, Matrix.of_apply]
  induction comul (R := k) (b j) using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul, lid_tmul, Basis.coord_apply, ← smul_tmul, ← sum_tmul]
    rw [b.sum_repr]
  | add x y hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]

omit [DecidableEq ι] in
/-- `∑ᵢ ε(eᵢ) Mᵢⱼ = eⱼ`. -/
theorem sum_counit_smul_regularComatrix (j : ι) :
    ∑ i, counit (R := k) (b i) • regularComatrix b i j = b j := by
  have h := congrArg (fun t => TensorProduct.lid k H ((counit (R := k)).rTensor H t))
    (sum_tmul_regularComatrix b j)
  simpa [rTensor_counit_comul] using h

/-- The regular comodule is a comodule. -/
theorem isComatrix_regularComatrix : IsComatrix k (regularComatrix b) where
  comul_eq i j := by
    have h := congrArg
      (fun t => TensorProduct.lid k (H ⊗[k] H) ((b.coord i).rTensor (H ⊗[k] H) t))
      (coassoc_apply (R := k) (b j))
    simp only [← sum_tmul_regularComatrix b j, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul] at h
    simp only [← sum_tmul_regularComatrix b, sum_tmul, map_sum, assoc_tmul,
      LinearMap.rTensor_tmul, lid_tmul, Basis.coord_apply, b.repr_self, Finsupp.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h.symm
  counit_eq i j := by
    have h := congrArg (fun t => TensorProduct.rid k H ((counit (R := k)).lTensor H t))
      (sum_tmul_regularComatrix b j)
    simp only [map_sum, LinearMap.lTensor_tmul, rid_tmul, lTensor_counit_comul, one_smul] at h
    have h' := congrArg (b.coord i) h
    simpa [Finsupp.single_apply, eq_comm] using h'

omit [DecidableEq ι] in
/-- `Δ x = ∑ᵢ eᵢ ⊗ ∑ⱼ xⱼ Mᵢⱼ`, read through a linear form on the first leg. -/
theorem sum_coord_smul_regularComatrix (i : ι) (x : H) :
    ∑ z, b.coord z x • regularComatrix b i z =
      TensorProduct.lid k H ((b.coord i).rTensor H (comul x)) := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [regularComatrix, Matrix.of_apply, Basis.coord_apply, map_sum, map_smul]

omit [DecidableEq ι] in
/-- The vector of the tensor product with the regular comodule that is attached to a vector
`w`: its entry at `(a, z)` is `∑ₐ' wₐ' f_z(S Nₐₐ')`. -/
noncomputable def coinvariantLift (N : Matrix κ κ H) : (κ → k) →ₗ[k] κ × ι → k where
  toFun w x := ∑ a', w a' * b.coord x.2 (antipode k (N x.1 a'))
  map_add' u v := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r u := by ext x; simp [Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
/-- Lifted vectors are invariant. -/
theorem coinvariantLift_mem {N : Matrix κ κ H} (hN : IsComatrix k N) (w : κ → k) :
    coinvariantLift b N w ∈ invariantVectors k (comatrixProd N (regularComatrix b)) := by
  intro x
  obtain ⟨i, j⟩ := x
  simp only [coinvariantLift, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    comatrixProd_apply, Finset.sum_smul]
  have h : ∀ a a', ∑ z, (w a' * b.coord z (antipode k (N a a'))) • (N i a * regularComatrix b j z)
      = w a' • ∑ m, b.coord j (antipode k (N m a')) • (N i a * antipode k (N a m)) := by
    intro a a'
    simp only [mul_smul, ← Finset.smul_sum, ← mul_smul_comm, ← Finset.mul_sum,
      sum_coord_smul_regularComatrix,
      comul_antipode_eq_sum Finset.univ (fun l => N a l) (fun l => N l a') (hN.comul_eq a a'),
      map_sum, LinearMap.rTensor_tmul, lid_tmul]
  calc ∑ a, ∑ z, ∑ a', (w a' * b.coord z (antipode k (N a a'))) •
        (N i a * regularComatrix b j z)
      = ∑ a', w a' • ∑ m, b.coord j (antipode k (N m a')) •
          ∑ a, N i a * antipode k (N a m) := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
        simp only [h]
        rw [Finset.sum_comm]
        simp only [Finset.smul_sum]
        exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = ∑ a', (w a' * b.coord j (antipode k (N i a'))) • (1 : H) := by
        simp [hN.sum_mul_antipode, mul_smul]

omit [DecidableEq ι] in
/-- Contracting with the counit recovers the vector. -/
theorem sum_counit_mul_coinvariantLift {N : Matrix κ κ H} (hN : IsComatrix k N) (w : κ → k)
    (a : κ) : ∑ z, counit (R := k) (b z) * coinvariantLift b N w (a, z) = w a := by
  simp only [coinvariantLift, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ x : H, ∑ z, counit (R := k) (b z) * b.coord z x = counit (R := k) x := fun x => by
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm]
  simp only [mul_left_comm _ (w _), ← Finset.mul_sum, h, counit_antipode, hN.counit_eq]
  simp

/-- An invariant vector is the lift of its contraction. -/
theorem coinvariantLift_contract {N : Matrix κ κ H} (hN : IsComatrix k N) {c : κ × ι → k}
    (hc : c ∈ invariantVectors k (comatrixProd N (regularComatrix b))) :
    coinvariantLift b N (fun a => ∑ z, counit (R := k) (b z) * c (a, z)) = c := by
  have h1 : ∀ a j, ∑ z, c (a, z) • regularComatrix b j z =
      ∑ i, c (i, j) • antipode k (N a i) := by
    intro a j
    calc ∑ z, c (a, z) • regularComatrix b j z
        = ∑ x, ∑ z, c (x, z) • ((if a = x then (1 : H) else 0) * regularComatrix b j z) := by
          simp
      _ = ∑ x, ∑ z, ∑ i, antipode k (N a i) * (c (x, z) • (N i x * regularComatrix b j z)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          rw [← hN.sum_antipode_mul a x, Finset.sum_mul, Finset.smul_sum]
          simp only [mul_smul_comm, mul_assoc]
      _ = ∑ i, antipode k (N a i) *
            ∑ y : κ × ι, c y • comatrixProd N (regularComatrix b) (i, j) y := by
          simp only [Fintype.sum_prod_type, comatrixProd_apply, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      _ = ∑ i, c (i, j) • antipode k (N a i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mem_invariantVectors.1 hc (i, j), mul_smul_comm, mul_one]
  ext x
  obtain ⟨a, z⟩ := x
  have h2 : ∑ z', c (a, z') • b z' =
      ∑ i, (∑ j, counit (R := k) (b j) * c (i, j)) • antipode k (N a i) := by
    calc ∑ z', c (a, z') • b z'
        = ∑ j, counit (R := k) (b j) • ∑ z', c (a, z') • regularComatrix b j z' := by
          simp only [Finset.smul_sum, smul_comm (counit (R := k) (b _))]
          rw [Finset.sum_comm]
          simp only [← Finset.smul_sum, sum_counit_smul_regularComatrix]
      _ = _ := by
          simp only [h1, Finset.smul_sum, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
  have h3 := congrArg (b.coord z) h2
  simp only [map_sum, map_smul, smul_eq_mul] at h3
  simpa [coinvariantLift, Finsupp.single_apply] using h3.symm

/-- The invariant vectors of the tensor product of a comodule with the regular comodule are a
copy of the underlying space of that comodule. -/
noncomputable def invariantVectorsEquiv {N : Matrix κ κ H} (hN : IsComatrix k N) :
    (κ → k) ≃ₗ[k] invariantVectors k (comatrixProd N (regularComatrix b)) where
  toLinearMap := (coinvariantLift b N).codRestrict _ (coinvariantLift_mem b hN)
  invFun c a := ∑ z, counit (R := k) (b z) * (c : κ × ι → k) (a, z)
  left_inv w := funext fun a => sum_counit_mul_coinvariantLift b hN w a
  right_inv c := Subtype.ext (coinvariantLift_contract b hN c.2)

end Hopf
