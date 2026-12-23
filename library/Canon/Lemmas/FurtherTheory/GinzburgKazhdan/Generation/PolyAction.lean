/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Exterior
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Koszul
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.Derivation.Lie

/-!
# The action of a Lie algebra on the polynomials of a stable subspace

Let `x : J → L` be a basis of a subspace `a` of the Lie algebra `L`.  The elements `z` of `L` with
`⁅z, a⁆ ≤ a` act on the polynomials in the variables `J`, and the Koszul differential respects
their action.  A multilinear map on `L` gives a linear map on the homogeneous polynomials, which
is equivariant if the multilinear map is so on `a`.

## Main definitions

* `polyMap x n φ`: the linear map on the homogeneous polynomials of a multilinear map `φ`.

## Main statements

* `polyAction_lie`: the action respects brackets.
* `koszul_polyAction`: the Koszul differential is equivariant.
* `exists_linearMap_of_multilinear`: an equivariant multilinear map, on polynomials.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Module TensorProduct MvPolynomial

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L J : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype J]

section linearForm

variable {ξ : J → Dual K L} {x : J → L}

theorem linearForm_add (ξ : J → Dual K L) (v w : L) :
    linearForm ξ (v + w) = linearForm ξ v + linearForm ξ w := by
  simp [linearForm, add_smul, Finset.sum_add_distrib]

theorem linearForm_smul (ξ : J → Dual K L) (c : K) (v : L) :
    linearForm ξ (c • v) = c • linearForm ξ v := by
  simp [linearForm, mul_smul, Finset.smul_sum]

theorem linearForm_sum (ξ : J → Dual K L) {ι : Type*} (s : Finset ι) (v : ι → L) :
    linearForm ξ (∑ i ∈ s, v i) = ∑ i ∈ s, linearForm ξ (v i) := by
  simp only [linearForm, map_sum, Finset.sum_smul]
  exact Finset.sum_comm

theorem pderiv_linearForm (ξ : J → Dual K L) (v : L) (j : J) :
    pderiv j (linearForm ξ v) = C (ξ j v) := by
  classical
  rw [linearForm, map_sum, Finset.sum_eq_single j]
  · rw [Derivation.map_smul, pderiv_X_self, smul_eq_C_mul, mul_one]
  · intro k _ hk
    rw [Derivation.map_smul, pderiv_X_of_ne hk, smul_zero]
  · simp

variable [DecidableEq J] (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)

include hξ in
/-- A vector of the subspace is determined by its coordinates. -/
theorem sum_smul_eq_of_mem_span {v : L} (hv : v ∈ Submodule.span K (Set.range x)) :
    ∑ k, ξ k v • x k = v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    simp [hξ]
  | zero => simp
  | add v w _ _ hv hw =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, hv, hw]
  | smul c v _ hv =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum, hv]

include hξ in
/-- The derivation of `z` takes the linear polynomial of `v` to that of `⁅z, v⁆`. -/
theorem polyDerivation_linearForm (z : L) {v : L} (hv : v ∈ Submodule.span K (Set.range x)) :
    polyDerivation x ξ z (linearForm ξ v) = linearForm ξ ⁅z, v⁆ := by
  conv_rhs => rw [← sum_smul_eq_of_mem_span hξ hv, lie_sum, linearForm_sum]
  rw [linearForm, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.map_smul, polyDerivation, mkDerivation_X, lie_smul, linearForm_smul]

include hξ in
/-- The action of the elements that preserve the subspace respects brackets. -/
theorem polyAction_lie (n : ℕ) {y z : L}
    (hy : ∀ j, ⁅y, x j⁆ ∈ Submodule.span K (Set.range x))
    (hz : ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x)) :
    polyAction x ξ n ⁅y, z⁆ = ⁅polyAction x ξ n y, polyAction x ξ n z⁆ := by
  have h : polyDerivation x ξ ⁅y, z⁆ = ⁅polyDerivation x ξ y, polyDerivation x ξ z⁆ := by
    refine derivation_ext fun j => ?_
    have hX (u : L) : polyDerivation x ξ u (X j) = linearForm ξ ⁅u, x j⁆ := mkDerivation_X ..
    rw [Derivation.commutator_apply, hX, hX, hX, polyDerivation_linearForm hξ y (hz j),
      polyDerivation_linearForm hξ z (hy j), eq_sub_iff_add_eq, ← linearForm_add, lie_lie,
      sub_add_cancel]
  refine LinearMap.ext fun p => Subtype.ext ?_
  exact DFunLike.congr_fun h (p : MvPolynomial J K)

end linearForm

/-- The derivatives of the image of a polynomial under the action of `z`. -/
theorem derivPoly_polyAction (x : J → L) (ξ : J → Dual K L) (n : ℕ) (z : L) (j : J)
    (p : Poly K J (n + 1)) :
    derivPoly n j (polyAction x ξ (n + 1) z p) =
      polyAction x ξ n z (derivPoly n j p) + ∑ k, ξ j ⁅z, x k⁆ • derivPoly n k p := by
  have h : ⁅(pderiv j : Derivation K (MvPolynomial J K) _), polyDerivation x ξ z⁆ =
      ∑ k, ξ j ⁅z, x k⁆ • pderiv k := by
    refine derivation_ext fun i => ?_
    classical
    rw [Derivation.commutator_apply, polyDerivation, mkDerivation_X, pderiv_linearForm, pderiv_X,
      ← Derivation.coeFnAddMonoidHom_apply (∑ k, _), map_sum, Finset.sum_apply,
      Finset.sum_eq_single i]
    · rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, pderiv_X_self,
        smul_eq_C_mul, mul_one]
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, Derivation.map_one_eq_zero, sub_zero]
      · rw [Pi.single_eq_of_ne hij, map_zero, sub_zero]
    · intro k _ hk
      rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, pderiv_X_of_ne hk.symm,
        smul_zero]
    · simp
  refine Subtype.ext ?_
  rw [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
  change pderiv j (polyDerivation x ξ z (p : MvPolynomial J K)) =
    polyDerivation x ξ z (pderiv j (p : MvPolynomial J K)) +
      ∑ k, ξ j ⁅z, x k⁆ • pderiv k (p : MvPolynomial J K)
  rw [← sub_eq_iff_eq_add', ← Derivation.commutator_apply, h, ← Derivation.coeFnAddMonoidHom_apply,
    map_sum, Finset.sum_apply]
  rfl

section koszul

variable [DecidableEq J] {x : J → L} {ξ : J → Dual K L}

/-- The Koszul differential respects the action of the elements that preserve the subspace. -/
theorem koszul_polyAction (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0) (n : ℕ) {z : L}
    (hz : ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x)) (p : Poly K J (n + 1))
    (w : ExteriorAlgebra K L) :
    koszul x n (polyAction x ξ (n + 1) z p ⊗ₜ w + p ⊗ₜ exteriorAction z w) =
      TensorProduct.map (polyAction x ξ n z) LinearMap.id (koszul x n (p ⊗ₜ w)) +
        TensorProduct.map LinearMap.id (exteriorAction z) (koszul x n (p ⊗ₜ w)) := by
  simp only [koszul, map_add, LinearMap.sum_apply, TensorProduct.map_tmul, map_sum,
    LinearMap.mulLeft_apply, LinearMap.id_apply, exteriorAction_ι_mul, TensorProduct.tmul_add,
    Finset.sum_add_distrib, derivPoly_polyAction, TensorProduct.add_tmul, TensorProduct.sum_tmul]
  rw [add_assoc, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← sum_smul_eq_of_mem_span hξ (hz k), map_sum, Finset.sum_mul,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

end koszul

section polyMap

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The linear map on the homogeneous polynomials of a multilinear map: the derivatives of a
polynomial, applied to the values of the map on the basis. -/
def polyMap (x : J → L) : ∀ n : ℕ, MultilinearMap K (fun _ : Fin n => L) V → Poly K J n →ₗ[K] V
  | 0, φ => LinearMap.toSpanSingleton K V (φ 0) ∘ₗ (lcoeff K 0) ∘ₗ Submodule.subtype _
  | n + 1, φ => ∑ j, polyMap x n (φ.curryLeft (x j)) ∘ₗ derivPoly n j

theorem polyMap_zero (x : J → L) (φ : MultilinearMap K (fun _ : Fin 0 => L) V) (q : Poly K J 0) :
    polyMap x 0 φ q = coeff 0 (q : MvPolynomial J K) • φ 0 := rfl

theorem polyMap_succ (x : J → L) {n : ℕ} (φ : MultilinearMap K (fun _ : Fin (n + 1) => L) V)
    (q : Poly K J (n + 1)) :
    polyMap x (n + 1) φ q = ∑ j, polyMap x n (φ.curryLeft (x j)) (derivPoly n j q) := by
  rw [polyMap, LinearMap.sum_apply]
  rfl

theorem polyMap_add (x : J → L) {n : ℕ} (φ φ' : MultilinearMap K (fun _ : Fin n => L) V)
    (q : Poly K J n) : polyMap x n (φ + φ') q = polyMap x n φ q + polyMap x n φ' q := by
  induction n with
  | zero => simp only [polyMap_zero, add_apply, smul_add]
  | succ n ih =>
    simp only [polyMap_succ, ← Finset.sum_add_distrib, ← ih]
    rfl

theorem polyMap_smul (x : J → L) {n : ℕ} (c : K) (φ : MultilinearMap K (fun _ : Fin n => L) V)
    (q : Poly K J n) : polyMap x n (c • φ) q = c • polyMap x n φ q := by
  induction n with
  | zero => simp only [polyMap_zero, smul_apply, smul_comm c]
  | succ n ih =>
    simp only [polyMap_succ, Finset.smul_sum, ← ih]
    rfl

/-- The map on polynomials, as a linear function of the first argument of the multilinear map. -/
theorem polyMap_curryLeft_sum (x : J → L) {n : ℕ}
    (φ : MultilinearMap K (fun _ : Fin (n + 1) => L) V) (c : J → K) (v : J → L) (q : Poly K J n) :
    polyMap x n (φ.curryLeft (∑ j, c j • v j)) q =
      ∑ j, c j • polyMap x n (φ.curryLeft (v j)) q := by
  let F : L →ₗ[K] V :=
    { toFun := fun v => polyMap x n (φ.curryLeft v) q
      map_add' := fun v w => by rw [map_add, polyMap_add]
      map_smul' := fun c v => by rw [map_smul, polyMap_smul, RingHom.id_apply] }
  change F _ = ∑ j, c j • F (v j)
  rw [map_sum]
  simp only [map_smul]

variable [DecidableEq J] {x : J → L} {ξ : J → Dual K L}
  (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)

include hξ in
/-- The map on polynomials takes the action of an element that preserves the subspace to its
action on the values, up to the map of the defect of the multilinear map. -/
theorem lie_polyMap [LieRingModule L V] [LieModule K L V] {z : L}
    (hz : ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x)) {n : ℕ}
    (φ φ' : MultilinearMap K (fun _ : Fin n => L) V)
    (h : ∀ y : Fin n → L, (∀ i, y i ∈ Submodule.span K (Set.range x)) →
      ⁅z, φ y⁆ = ∑ i, φ (Function.update y i ⁅z, y i⁆) + φ' y) (q : Poly K J n) :
    ⁅z, polyMap x n φ q⁆ = polyMap x n φ (polyAction x ξ n z q) + polyMap x n φ' q := by
  induction n with
  | zero =>
    have h0 : ((polyAction x ξ 0 z q : Poly K J 0) : MvPolynomial J K) = 0 := by
      change polyDerivation x ξ z (q : MvPolynomial J K) = 0
      rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous J).2 q.2),
        ← algebraMap_eq, Derivation.map_algebraMap]
    rw [polyMap_zero, polyMap_zero, polyMap_zero, h0, coeff_zero, zero_smul, zero_add, lie_smul,
      h 0 fun i => i.elim0, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  | succ n ih =>
    have h1 (j : J) := ih (φ.curryLeft (x j)) (φ'.curryLeft (x j) + φ.curryLeft ⁅z, x j⁆)
      (fun y hy => by
        have h2 := h (Fin.cons (x j) y) fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · exact Submodule.subset_span ⟨j, rfl⟩
          · exact hy i
        rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.update_cons_zero] at h2
        simp only [Fin.cons_succ, ← Fin.cons_update] at h2
        rw [MultilinearMap.curryLeft_apply, h2, add_apply]
        simp only [MultilinearMap.curryLeft_apply]
        abel) (derivPoly n j q)
    rw [polyMap_succ, polyMap_succ, polyMap_succ, lie_sum]
    simp only [h1, derivPoly_polyAction, map_add, map_sum, map_smul, polyMap_add,
      Finset.sum_add_distrib]
    have h3 (k : J) : polyMap x n (φ.curryLeft ⁅z, x k⁆) (derivPoly n k q) =
        ∑ j, ξ j ⁅z, x k⁆ • polyMap x n (φ.curryLeft (x j)) (derivPoly n k q) := by
      conv_lhs => rw [← sum_smul_eq_of_mem_span hξ (hz k)]
      exact polyMap_curryLeft_sum x φ _ _ _
    simp only [h3]
    rw [Finset.sum_comm (γ := J)]
    abel

include hξ in
theorem polyMap_linearForm_pow {n : ℕ} (φ : MultilinearMap K (fun _ : Fin n => L) V) {y : L}
    (hy : y ∈ Submodule.span K (Set.range x)) {q : Poly K J n}
    (hq : (q : MvPolynomial J K) = linearForm ξ y ^ n) :
    polyMap x n φ q = n.factorial • φ fun _ => y := by
  induction n with
  | zero =>
    rw [polyMap_zero, hq, pow_zero, coeff_zero_one, one_smul, Nat.factorial_zero, one_smul]
    exact congr_arg φ (Subsingleton.elim _ _)
  | succ n ih =>
    let r : Poly K J n :=
      ⟨linearForm ξ y ^ n, by simpa using (isHomogeneous_linearForm ξ y).pow n⟩
    have h1 (j : J) : derivPoly n j q = ((n + 1 : ℕ) : K) • ξ j y • r := by
      refine Subtype.ext ?_
      change pderiv j (q : MvPolynomial J K) = ((n + 1 : ℕ) : K) • ξ j y • linearForm ξ y ^ n
      rw [hq, Derivation.leibniz_pow, pderiv_linearForm, Nat.add_sub_cancel, smul_eq_mul,
        mul_comm, ← smul_eq_C_mul, Nat.cast_smul_eq_nsmul]
    rw [polyMap_succ]
    simp only [h1, map_smul, ← Finset.smul_sum]
    rw [← polyMap_curryLeft_sum x φ (fun j => ξ j y) x r, sum_smul_eq_of_mem_span hξ hy,
      ih (φ.curryLeft y) rfl, Nat.cast_smul_eq_nsmul, ← mul_smul, Nat.factorial_succ,
      MultilinearMap.curryLeft_apply]
    congr 2
    refine funext fun i => ?_
    exact Fin.cases rfl (fun _ => rfl) i

include hξ in
/-- An equivariant multilinear map on the subspace gives an equivariant linear map on the
homogeneous polynomials, which takes a power to the value on the diagonal. -/
theorem exists_linearMap_of_multilinear {n : ℕ} [LieRingModule L V] [LieModule K L V]
    (φ : MultilinearMap K (fun _ : Fin n => L) V) (p : LieSubalgebra K L) (κ : Dual K L)
    (hp : ∀ z ∈ p, ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x))
    (hφ : ∀ z ∈ p, ∀ y : Fin n → L, (∀ i, y i ∈ Submodule.span K (Set.range x)) →
      ⁅z, φ y⁆ = ∑ i, φ (Function.update y i ⁅z, y i⁆) + κ z • φ y) :
    ∃ ψ : Poly K J n →ₗ[K] V,
      (∀ z ∈ p, ∀ q, ⁅z, ψ q⁆ = ψ (polyAction x ξ n z q) + κ z • ψ q) ∧
      ∀ y ∈ Submodule.span K (Set.range x),
        ψ ⟨linearForm ξ y ^ n, by simpa using (isHomogeneous_linearForm ξ y).pow n⟩ =
          n.factorial • φ fun _ => y := by
  refine ⟨polyMap x n φ, fun z hz q => ?_, fun y hy => polyMap_linearForm_pow hξ φ hy rfl⟩
  rw [lie_polyMap hξ (hp z hz) φ (κ z • φ) (hφ z hz) q, polyMap_smul]

end polyMap

end FurtherTheory.GinzburgKazhdan.Generation
