/-
State sums of decorated cospans for a commutative Frobenius algebra.
-/
import Canon.Frobenius.Handle
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.StateSum
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.PiTensorProduct

/-!
# State sums of decorated cospans

Let `A` be a commutative Frobenius algebra over `k` with counit `ε`, handle element `h` and
`Δ 1 = ∑ x j ⊗ y j`. A *decorated cospan* consists of maps `s : I → P`, `t : O → P` of finite
sets and genera `g : P → ℕ`; it stands for a surface with components `P` of genera `g`, incoming
boundary circles `I` and outgoing boundary circles `O`. Its state sum is the linear map from the
tensor power of `A` over `I` to the tensor power over `O` with

`⨂ a i ↦ ∑ l : O → J, (∏ p, ε (h ^ g p * ∏ a i * ∏ x (l o))) • ⨂ y (l o)`,

the inner products over the `i` and `o` in the fibre of `p`.

## Main definitions

* `FrobeniusAlgebra.cospanForm k A s t g a b`: the scalar `∏ p, ε (h ^ g p * ∏ a i * ∏ b o)`.
* `FrobeniusAlgebra.stateSum k A s t g`: the state sum of a decorated cospan.

## Main results

* `FrobeniusAlgebra.stateSum_tprod`: the formula above, for every expression of `Δ 1`.
* `FrobeniusAlgebra.counitPow_mul_stateSum`, `FrobeniusAlgebra.eq_stateSum_of_counitPow_mul`:
  the state sum is the one linear map `f` with `ε^{⊗O} (⨂ c o * f (⨂ a i))` equal to
  `cospanForm k A s t g a c` for all pure tensors.
* `FrobeniusAlgebra.stateSum_comp`: state sums compose as surfaces are glued: the components of
  the glued surface are the classes of components joined by the seam circles, and the genus of
  a class is the sum of the genera plus the number of its seam circles plus one minus the number
  of its components.
* `FrobeniusAlgebra.stateSum_sumMap`: disjoint unions go to tensor products.
* `FrobeniusAlgebra.stateSum_of_bijective`: cylinders go to reindexings, in particular to the
  identity.
* `FrobeniusAlgebra.stateSum_tprod_of_unique`, `FrobeniusAlgebra.stateSum_comul`,
  `FrobeniusAlgebra.stateSum_of_isEmpty`: the values on the pair of pants and the disc (the
  product and the unit), on the reversed pair of pants (the coproduct), on the cap (the counit),
  and on a connected surface of genus `g` with one outgoing circle (`h ^ g` times the product).

The first part of the file works with a linear form `ε` on a commutative algebra and finitely
many pairs `x j`, `y j` with `∑ j, ε (a * x j) • y j = a`, and with arbitrary weights `u p` in
place of `h ^ g p`; the composition law is then the state sum on a finite graph of
`FrobeniusAlgebra.sum_prod_counit_eq`.
-/

open scoped TensorProduct BigOperators
open Coalgebra

noncomputable section

namespace FrobeniusAlgebra

section Copairing

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

variable {I O P : Type*} [Fintype I] [Fintype O] [Fintype P] [DecidableEq P]

/-- Changing one entry `c i` to `z` changes only the factor of the block through `i`. -/
theorem prod_counit_update (ε : A →ₗ[k] k) {V : Type*} [Fintype V] [DecidableEq V] (f : V → P)
    (u : P → A) (c : V → A) (i : V) (z : A) :
    ∏ p, ε (u p * ∏ v with f v = p, Function.update c i z v) =
      ε (z * (u (f i) * ∏ v ∈ (Finset.univ.filter fun v => f v = f i).erase i, c v)) *
        ∏ p ∈ Finset.univ.erase (f i), ε (u p * ∏ v with f v = p, c v) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (f i))]
  congr 1
  · rw [Finset.prod_update_of_mem (by simp), Finset.sdiff_singleton_eq_erase]
    congr 1
    ring
  · refine Finset.prod_congr rfl fun p hp => ?_
    congr 2
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [Function.update_of_ne]
    rintro rfl
    exact (Finset.ne_of_mem_erase hp) (Finset.mem_filter.1 hv).2.symm

/-- The multilinear form of a partition `f : V → P` into blocks with weights `u`: the product
over the blocks `p` of `ε (u p * ∏ c v)`, the inner product over the `v` in the block. -/
def blockForm (ε : A →ₗ[k] k) {V : Type*} [Fintype V] (f : V → P) (u : P → A) :
    MultilinearMap k (fun _ : V => A) k where
  toFun c := ∏ p, ε (u p * ∏ v with f v = p, c v)
  map_update_add' c i x y := by
    simp only [prod_counit_update, add_mul, map_add]
  map_update_smul' c i r x := by
    simp only [prod_counit_update, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]

/-- The weight of a cospan `I → P ← O` with weights `u` on `P`: the product over `p : P` of
`ε (u p * ∏ a i * ∏ b o)`, the inner products over the fibres of `p`. -/
def cospanWeight (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (u : P → A) (a : I → A) (b : O → A) :
    k :=
  ∏ p, ε (u p * (∏ i with s i = p, a i) * ∏ o with t o = p, b o)

/-- The weight of a cospan is the block form of the partition of `O ⊕ I`. -/
theorem currySum_blockForm (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (u : P → A) (a : I → A)
    (b : O → A) :
    (blockForm ε (Sum.elim t s) u).currySum b a = cospanWeight ε s t u a b := by
  rw [MultilinearMap.currySum_apply']
  refine Finset.prod_congr rfl fun p _ => congrArg ε ?_
  rw [mul_assoc]
  congr 1
  simp only [Finset.prod_filter, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact mul_comm _ _

/-- Products over the blocks selected by `c` of weights times fibre products. -/
theorem prod_filter_mul_prod_fiber {Q V : Type*} [Fintype Q] [DecidableEq Q] [Fintype V]
    (c : Q → Prop) [DecidablePred c] (f : V → Q) (u : Q → A) (a : V → A) :
    ∏ q with c q, (u q * ∏ v with f v = q, a v) = (∏ q with c q, u q) * ∏ v with c (f v), a v := by
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ.filter c)
    (fun v hv => by simpa using hv)]
  refine Finset.prod_congr rfl fun q hq => Finset.prod_congr ?_ fun _ _ => rfl
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.1 hq).2, h⟩, fun h => h.2⟩

/-- Relabelling the middle set of a cospan by a bijection does not change its weight. -/
theorem cospanWeight_equiv (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (u : P → A) {P' : Type*}
    [Fintype P'] [DecidableEq P'] (e : P ≃ P') (u' : P' → A) (hu : ∀ p, u' (e p) = u p)
    (a : I → A) (b : O → A) :
    cospanWeight ε (fun i => e (s i)) (fun o => e (t o)) u' a b = cospanWeight ε s t u a b := by
  unfold cospanWeight
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [hu, EmbeddingLike.apply_eq_iff_eq]

/-- The weight of a disjoint union of cospans is the product of the weights. -/
theorem cospanWeight_sumMap (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (u : P → A)
    {I' O' P' : Type*} [Fintype I'] [Fintype O'] [Fintype P'] [DecidableEq P'] (s' : I' → P')
    (t' : O' → P') (u' : P' → A) (a : I ⊕ I' → A) (b : O ⊕ O' → A) :
    cospanWeight ε (Sum.map s s') (Sum.map t t') (Sum.elim u u') a b =
      cospanWeight ε s t u (fun i => a (Sum.inl i)) (fun o => b (Sum.inl o)) *
        cospanWeight ε s' t' u' (fun i => a (Sum.inr i)) (fun o => b (Sum.inr o)) := by
  unfold cospanWeight
  rw [Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun p _ => congrArg ε ?_ <;>
    simp [Finset.prod_filter, Fintype.prod_sum_type]

/-- The weight of a cospan whose two legs are bijections matching under `e : I ≃ O`. -/
theorem cospanWeight_of_bijective (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (e : I ≃ O)
    (ht : Function.Bijective t) (he : ∀ i, t (e i) = s i) (a : I → A) (b : O → A) :
    cospanWeight ε s t 1 a b = ∏ o, ε (a (e.symm o) * b o) := by
  unfold cospanWeight
  rw [← (Equiv.ofBijective t ht).prod_comp]
  refine Finset.prod_congr rfl fun o _ => congrArg ε ?_
  have h1 : (Finset.univ.filter fun i => s i = t o) = {e.symm o} := by
    ext i
    simp [← he, ht.1.eq_iff, Equiv.eq_symm_apply]
  have h2 : (Finset.univ.filter fun o' => t o' = t o) = {o} := by
    ext o'
    simp [ht.1.eq_iff]
  simp [h1, h2]

/-- The weight of a cospan with one middle point. -/
theorem cospanWeight_of_unique [Unique P] (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (u : P → A)
    (a : I → A) (b : O → A) :
    cospanWeight ε s t u a b = ε (u default * (∏ i, a i) * ∏ o, b o) := by
  unfold cospanWeight
  rw [Fintype.prod_unique]
  simp [Finset.filter_true_of_mem, Subsingleton.elim _ (default : P)]

/-- Reindexing the incoming set of a cospan. -/
theorem cospanWeight_comp_equiv_left (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (u : P → A)
    {I' : Type*} [Fintype I'] (e : I' ≃ I) (a : I' → A) (b : O → A) :
    cospanWeight ε s t u (fun i => a (e.symm i)) b = cospanWeight ε (fun i => s (e i)) t u a b := by
  unfold cospanWeight
  refine Finset.prod_congr rfl fun p _ => congrArg ε ?_
  congr 2
  simp only [Finset.prod_filter]
  rw [← Equiv.prod_comp e]
  simp

/-- Reindexing the outgoing set of a cospan. -/
theorem cospanWeight_comp_equiv_right (ε : A →ₗ[k] k) (s : I → P) (t : O → P) (u : P → A)
    {O' : Type*} [Fintype O'] (e : O ≃ O') (a : I → A) (b : O → A) :
    cospanWeight ε s (fun o => t (e.symm o)) u a (fun o => b (e.symm o)) =
      cospanWeight ε s t u a b := by
  unfold cospanWeight
  refine Finset.prod_congr rfl fun p _ => congrArg ε ?_
  congr 1
  simp only [Finset.prod_filter]
  rw [← Equiv.prod_comp e]
  simp

variable {J : Type*} [Fintype J]

/-- The second snake identity follows from the first in a commutative algebra. -/
theorem sum_counit_mul_smul_of_comm (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) (c : A) : ∑ j, ε (c * y j) • x j = c := by
  have h1 : ∀ i, ε ((∑ j, ε (c * y j) • x j) * x i) = ε (c * x i) := by
    intro i
    rw [Finset.sum_mul, map_sum, mul_comm c (x i), ← sum_counit_mul_counit ε x y hxy (x i) c]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (x j) (x i), mul_comm]
  calc ∑ j, ε (c * y j) • x j = ∑ i, ε ((∑ j, ε (c * y j) • x j) * x i) • y i := (hxy _).symm
    _ = ∑ i, ε (c * x i) • y i := by simp only [h1]
    _ = c := hxy c

variable [DecidableEq O]

/-- Expansion of the outgoing entries of the weight of a cospan in the copairing. -/
theorem sum_prod_counit_mul_cospanWeight (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) (s : I → P) (t : O → P) (u : P → A)
    (a : I → A) (c : O → A) :
    ∑ l : O → J, (∏ o, ε (c o * y (l o))) * cospanWeight ε s t u a (fun o => x (l o)) =
      cospanWeight ε s t u a c := by
  have h := (blockForm ε (Sum.elim t s) u).currySum.map_sum
    (fun (o : O) (j : J) => ε (c o * y j) • x j)
  simp only [sum_counit_mul_smul_of_comm ε x y hxy] at h
  rw [← currySum_blockForm, h, sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_apply, currySum_blockForm, smul_eq_mul]

/-- Expansion of a pure tensor in the copairing. -/
theorem sum_prod_counit_smul_tprod (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) (c : O → A) :
    ∑ l : O → J, (∏ o, ε (c o * x (l o))) • PiTensorProduct.tprod k (fun o => y (l o)) =
      PiTensorProduct.tprod k c := by
  have h := (PiTensorProduct.tprod k (s := fun _ : O => A)).map_sum
    (fun (o : O) (j : J) => ε (c o * x j) • y j)
  simp only [hxy] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MultilinearMap.map_smul_univ]

/-- The state sum of a cospan `I → P ← O` with weights `u`, for a linear form `ε` and a family
of pairs `x j`, `y j`. -/
def stateSumOfCopairing (ε : A →ₗ[k] k) (x y : J → A) (s : I → P) (t : O → P) (u : P → A) :
    (⨂[k] _ : I, A) →ₗ[k] ⨂[k] _ : O, A :=
  PiTensorProduct.lift (∑ l : O → J,
    ((blockForm ε (Sum.elim t s) u).currySum fun o => x (l o)).smulRight
      (PiTensorProduct.tprod k fun o => y (l o)))

/-- The state sum of a copairing on a pure tensor. -/
theorem stateSumOfCopairing_tprod (ε : A →ₗ[k] k) (x y : J → A) (s : I → P) (t : O → P)
    (u : P → A) (a : I → A) :
    stateSumOfCopairing ε x y s t u (PiTensorProduct.tprod k a) =
      ∑ l : O → J, cospanWeight ε s t u a (fun o => x (l o)) •
        PiTensorProduct.tprod k fun o => y (l o) := by
  rw [stateSumOfCopairing, PiTensorProduct.lift.tprod, sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MultilinearMap.smulRight_apply, currySum_blockForm]

/-- The state sum does not depend on the pairs `x j`, `y j`. -/
theorem stateSumOfCopairing_eq (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) {J' : Type*} [Fintype J'] (x' y' : J' → A)
    (hxy' : ∀ a : A, ∑ j, ε (a * x' j) • y' j = a) (s : I → P) (t : O → P) (u : P → A) :
    stateSumOfCopairing ε x y s t u = stateSumOfCopairing ε x' y' s t u := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, stateSumOfCopairing_tprod]
  have h1 : ∀ l : O → J, PiTensorProduct.tprod k (fun o => y (l o)) =
      ∑ l' : O → J', (∏ o, ε (y (l o) * x' (l' o))) • PiTensorProduct.tprod k fun o => y' (l' o) :=
    fun l => (sum_prod_counit_smul_tprod ε x' y' hxy' _).symm
  rw [Finset.sum_congr rfl fun l _ => by rw [h1 l, Finset.smul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  rw [← sum_prod_counit_mul_cospanWeight ε x y hxy s t u a fun o => x' (l' o)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun o _ => by rw [mul_comm]

/-- **Composition of state sums.** The composite of the state sums of two cospans
`I → P₁ ← N` and `N → P₂ ← O` is the state sum of the cospan `I → P ← O`, where `κ` maps
`P₁ ⊕ P₂` onto `P` with fibres joined by the edges `n ↦ (t₁ n, s₂ n)`; the weight of `p : P` is
the product of the weights in its fibre times `(∑ j, x j * y j) ^ (edges + 1 - vertices)`. -/
theorem stateSumOfCopairing_comp (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a)
    {N P₁ P₂ : Type*} [Fintype N] [DecidableEq N] [Fintype P₁] [DecidableEq P₁] [Fintype P₂]
    [DecidableEq P₂] (s₁ : I → P₁) (t₁ : N → P₁) (u₁ : P₁ → A) (s₂ : N → P₂) (t₂ : O → P₂)
    (u₂ : P₂ → A) (κ : P₁ ⊕ P₂ → P) (hκ : ∀ n, κ (Sum.inl (t₁ n)) = κ (Sum.inr (s₂ n)))
    (hsurj : Function.Surjective κ)
    (hconn : ∀ β β', κ β = κ β' →
      Relation.EqvGen (fun a b => ∃ n, Sum.inl (t₁ n) = a ∧ Sum.inr (s₂ n) = b) β β') :
    stateSumOfCopairing ε x y s₂ t₂ u₂ ∘ₗ stateSumOfCopairing ε x y s₁ t₁ u₁ =
      stateSumOfCopairing ε x y (fun i => κ (Sum.inl (s₁ i))) (fun o => κ (Sum.inr (t₂ o)))
        fun p => (∑ j, x j * y j) ^ (Fintype.card {n // κ (Sum.inl (t₁ n)) = p} + 1 -
          Fintype.card {β // κ β = p}) * ∏ β with κ β = p, Sum.elim u₁ u₂ β := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, stateSumOfCopairing_tprod,
    map_sum, map_smul]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  congr 1
  have h := sum_prod_counit_eq ε x y hxy
    (Sum.elim (fun p => u₁ p * ∏ i with s₁ i = p, a i)
      (fun q => u₂ q * ∏ o with t₂ o = q, x (l₂ o)))
    (fun n => Sum.inl (t₁ n)) (fun n => Sum.inr (s₂ n)) κ hκ hsurj hconn
  unfold cospanWeight
  refine Eq.trans (Finset.sum_congr rfl fun l₁ _ => ?_) (h.trans ?_)
  · rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun p _ => congrArg ε ?_
      simp
    · refine Finset.prod_congr rfl fun q _ => congrArg ε ?_
      simp
      ring
  · refine Finset.prod_congr rfl fun p _ => congrArg ε ?_
    have hU : ∀ β : P₁ ⊕ P₂, Sum.elim (fun p => u₁ p * ∏ i with s₁ i = p, a i)
        (fun q => u₂ q * ∏ o with t₂ o = q, x (l₂ o)) β =
        Sum.elim u₁ u₂ β * ∏ v with Sum.map s₁ t₂ v = β, Sum.elim a (fun o => x (l₂ o)) v := by
      rintro (p' | q) <;> simp [Finset.prod_filter, Fintype.prod_sum_type]
    have hV : ∏ v with κ (Sum.map s₁ t₂ v) = p, Sum.elim a (fun o => x (l₂ o)) v =
        (∏ i with κ (Sum.inl (s₁ i)) = p, a i) * ∏ o with κ (Sum.inr (t₂ o)) = p, x (l₂ o) := by
      simp only [Finset.prod_filter, Fintype.prod_sum_type, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
        Sum.elim_inr]
      rfl
    rw [Finset.prod_congr rfl fun β _ => hU β, prod_filter_mul_prod_fiber (fun β => κ β = p), hV]
    ring

/-- Relabelling the middle set of a cospan by a bijection does not change its state sum. -/
theorem stateSumOfCopairing_equiv (ε : A →ₗ[k] k) (x y : J → A) (s : I → P) (t : O → P)
    (u : P → A) {P' : Type*} [Fintype P'] [DecidableEq P'] (e : P ≃ P') (u' : P' → A)
    (hu : ∀ p, u' (e p) = u p) :
    stateSumOfCopairing ε x y (fun i => e (s i)) (fun o => e (t o)) u' =
      stateSumOfCopairing ε x y s t u := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, stateSumOfCopairing_tprod,
    cospanWeight_equiv ε s t u e u' hu]

/-- The state sum of a disjoint union of cospans is the tensor product of the state sums. -/
theorem stateSumOfCopairing_sumMap (ε : A →ₗ[k] k) (x y : J → A) (s : I → P) (t : O → P)
    (u : P → A) {I' O' P' : Type*} [Fintype I'] [Fintype O'] [DecidableEq O'] [Fintype P']
    [DecidableEq P'] (s' : I' → P') (t' : O' → P') (u' : P' → A) :
    stateSumOfCopairing ε x y (Sum.map s s') (Sum.map t t') (Sum.elim u u') ∘ₗ
        (PiTensorProduct.tmulEquiv k A).toLinearMap =
      (PiTensorProduct.tmulEquiv k A).toLinearMap ∘ₗ
        TensorProduct.map (stateSumOfCopairing ε x y s t u)
          (stateSumOfCopairing ε x y s' t' u') := by
  have key : stateSumOfCopairing ε x y (Sum.map s s') (Sum.map t t') (Sum.elim u u') =
      (PiTensorProduct.tmulEquiv k A).toLinearMap ∘ₗ
        TensorProduct.map (stateSumOfCopairing ε x y s t u)
          (stateSumOfCopairing ε x y s' t' u') ∘ₗ
            (PiTensorProduct.tmulEquiv k A).symm.toLinearMap := by
    have h2 : ∀ (c₁ c₂ : k) (f : O → A) (g : O' → A),
        PiTensorProduct.tmulEquiv k A
            ((c₁ • PiTensorProduct.tprod k f) ⊗ₜ[k] (c₂ • PiTensorProduct.tprod k g)) =
          (c₁ * c₂) • PiTensorProduct.tprod k (Sum.elim f g) := by
      intro c₁ c₂ f g
      rw [TensorProduct.smul_tmul_smul, map_smul, PiTensorProduct.tmulEquiv_apply]
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.map_tmul, stateSumOfCopairing_tprod,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, h2]
    rw [Finset.sum_comm]
    refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow O O' J) _ _ fun l => ?_).trans
      (Fintype.sum_prod_type' _)
    rw [cospanWeight_sumMap]
    congr 2
    funext o
    cases o <;> rfl
  rw [key]
  ext z
  simp

/-- The state sum of a cospan whose two legs are bijections is a reindexing. -/
theorem stateSumOfCopairing_of_bijective (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) (s : I → P) (t : O → P) (e : I ≃ O)
    (ht : Function.Bijective t) (he : ∀ i, t (e i) = s i) :
    stateSumOfCopairing ε x y s t 1 =
      (PiTensorProduct.reindex k (fun _ : I => A) e).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, stateSumOfCopairing_tprod,
    cospanWeight_of_bijective ε s t e ht he, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  exact sum_prod_counit_smul_tprod ε x y hxy fun o => a (e.symm o)

/-- The state sum of a cospan with one middle point and one outgoing point. -/
theorem stateSumOfCopairing_tprod_of_unique [Unique O] [Unique P] (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) (s : I → P) (t : O → P) (u : P → A)
    (a : I → A) :
    stateSumOfCopairing ε x y s t u (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k fun _ => u default * ∏ i, a i := by
  rw [stateSumOfCopairing_tprod,
    ← sum_prod_counit_smul_tprod ε x y hxy fun _ : O => u default * ∏ i, a i]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cospanWeight_of_unique]
  simp only [Fintype.prod_unique]

/-- The state sum of a cospan with one middle point and no outgoing point. -/
theorem stateSumOfCopairing_of_isEmpty [IsEmpty O] [Unique P] (ε : A →ₗ[k] k) (x y : J → A)
    (s : I → P) (t : O → P) (u : P → A) (a : I → A) :
    PiTensorProduct.isEmptyEquiv O (stateSumOfCopairing ε x y s t u (PiTensorProduct.tprod k a)) =
      ε (u default * ∏ i, a i) := by
  rw [stateSumOfCopairing_tprod, Fintype.sum_unique, map_smul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, cospanWeight_of_unique]
  simp

/-- Reindexing the incoming set of a state sum. -/
theorem stateSumOfCopairing_comp_reindex (ε : A →ₗ[k] k) (x y : J → A) (s : I → P) (t : O → P)
    (u : P → A) {I' : Type*} [Fintype I'] (e : I' ≃ I) :
    stateSumOfCopairing ε x y s t u ∘ₗ
        (PiTensorProduct.reindex k (fun _ : I' => A) e).toLinearMap =
      stateSumOfCopairing ε x y (fun i => s (e i)) t u := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, stateSumOfCopairing_tprod, cospanWeight_comp_equiv_left]

/-- Reindexing the outgoing set of a state sum. -/
theorem reindex_comp_stateSumOfCopairing (ε : A →ₗ[k] k) (x y : J → A) (s : I → P) (t : O → P)
    (u : P → A) {O' : Type*} [Fintype O'] [DecidableEq O'] (e : O ≃ O') :
    (PiTensorProduct.reindex k (fun _ : O => A) e).toLinearMap ∘ₗ
        stateSumOfCopairing ε x y s t u =
      stateSumOfCopairing ε x y s (fun o => t (e.symm o)) u := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    stateSumOfCopairing_tprod, map_sum, map_smul, PiTensorProduct.reindex_tprod]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl J)) _ _ fun l => ?_
  rw [← cospanWeight_comp_equiv_right ε s t u e a fun o => x (l o)]
  rfl

/-- The tensor power of a linear form `ε`: the linear form on the tensor power of `A` over `O`
with `⨂ c o ↦ ∏ o, ε (c o)`. -/
def counitPow (ε : A →ₗ[k] k) (O : Type*) [Fintype O] : (⨂[k] _ : O, A) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k O k).compLinearMap fun _ => ε)

omit [DecidableEq O] in
/-- The tensor power of a linear form on a pure tensor. -/
theorem counitPow_tprod (ε : A →ₗ[k] k) (c : O → A) :
    counitPow ε O (PiTensorProduct.tprod k c) = ∏ o, ε (c o) := by
  rw [counitPow, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

/-- Every element `T` of a tensor power is the sum of the pure tensors of the `y j` with the
pairings of `T` with the pure tensors of the `x j` as coefficients. -/
theorem sum_counitPow_mul_smul_tprod (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) (T : ⨂[k] _ : O, A) :
    ∑ l : O → J, counitPow ε O (PiTensorProduct.tprod k (fun o => x (l o)) * T) •
      PiTensorProduct.tprod k (fun o => y (l o)) = T := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r c =>
    simp only [mul_smul_comm, map_smul, PiTensorProduct.tprod_mul_tprod, counitPow_tprod,
      smul_assoc]
    rw [← Finset.smul_sum]
    congr 1
    rw [← sum_prod_counit_smul_tprod ε x y hxy c]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [Pi.mul_apply, mul_comm]
  | add T₁ T₂ h₁ h₂ =>
    simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, h₁, h₂]

/-- Two elements of a tensor power that have the same pairings with all pure tensors are
equal. -/
theorem eq_of_counitPow_mul_eq (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) {T₁ T₂ : ⨂[k] _ : O, A}
    (h : ∀ c : O → A, counitPow ε O (PiTensorProduct.tprod k c * T₁) =
      counitPow ε O (PiTensorProduct.tprod k c * T₂)) : T₁ = T₂ := by
  rw [← sum_counitPow_mul_smul_tprod ε x y hxy T₁, ← sum_counitPow_mul_smul_tprod ε x y hxy T₂]
  simp only [h]

/-- The pairing of a value of the state sum of a cospan with a pure tensor is the weight of the
cospan. -/
theorem counitPow_mul_stateSumOfCopairing (ε : A →ₗ[k] k) (x y : J → A)
    (hxy : ∀ a : A, ∑ j, ε (a * x j) • y j = a) (s : I → P) (t : O → P) (u : P → A)
    (a : I → A) (c : O → A) :
    counitPow ε O (PiTensorProduct.tprod k c *
        stateSumOfCopairing ε x y s t u (PiTensorProduct.tprod k a)) =
      cospanWeight ε s t u a c := by
  rw [stateSumOfCopairing_tprod, Finset.mul_sum, map_sum,
    ← sum_prod_counit_mul_cospanWeight ε x y hxy s t u a c]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, map_smul, PiTensorProduct.tprod_mul_tprod, counitPow_tprod, smul_eq_mul,
    mul_comm]
  rfl

end Copairing

section Coalgebra

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] [Coalgebra k A]
  [FrobeniusAlgebra k A]

variable {I O P P' I' O' : Type*} [Fintype I] [Fintype O] [Fintype P] [Fintype P'] [Fintype I']
  [Fintype O'] [DecidableEq P] [DecidableEq P'] [DecidableEq O] [DecidableEq O']

/-- The form of a decorated cospan `I → P ← O` with genera `g`: the product over `p : P` of
`ε (h ^ g p * ∏ a i * ∏ b o)`, the products over the fibres of `p`, with `h` the handle
element. -/
def cospanForm (s : I → P) (t : O → P) (g : P → ℕ) (a : I → A) (b : O → A) : k :=
  ∏ p, counit (handleElement k A ^ g p * (∏ i with s i = p, a i) * ∏ o with t o = p, b o)

/-- The state sum of a decorated cospan `I → P ← O` with genera `g`: the linear map from the
tensor power of `A` over `I` to the tensor power over `O` that sends a pure tensor `⨂ a i` to
`∑ cospanForm a (x ∘ l) • ⨂ y (l o)`, the sum over all labellings `l` of `O` by the terms of an
expression `Δ 1 = ∑ x j ⊗ y j`. -/
def stateSum (s : I → P) (t : O → P) (g : P → ℕ) : (⨂[k] _ : I, A) →ₗ[k] ⨂[k] _ : O, A :=
  stateSumOfCopairing (counit : A →ₗ[k] k)
    (fun j : (exists_comul_one_eq_sum k A).choose => (j : A × A).1) (fun j => (j : A × A).2)
    s t fun p => handleElement k A ^ g p

omit [FrobeniusAlgebra k A] in
/-- The chosen expression of `Δ 1` as a sum of pure tensors indexed by a finite type. -/
theorem sum_choose_tmul_eq_comul_one :
    ∑ j : (exists_comul_one_eq_sum k A).choose, (j : A × A).1 ⊗ₜ[k] (j : A × A).2 =
      comul (1 : A) := by
  rw [Finset.sum_coe_sort (exists_comul_one_eq_sum k A).choose fun i => i.1 ⊗ₜ[k] i.2]
  exact (exists_comul_one_eq_sum k A).choose_spec

/-- The handle element is `∑ x j * y j` for any expression `Δ 1 = ∑ x j ⊗ y j`. -/
theorem handleElement_eq_sum_mul_of_comul_one {J : Type*} [Fintype J] (x y : J → A)
    (hxy : ∑ j, x j ⊗ₜ[k] y j = comul (1 : A)) : handleElement k A = ∑ j, x j * y j := by
  rw [handleElement, ← hxy, map_sum]
  simp

/-- Relabelling the middle set of a decorated cospan by a bijection does not change the state
sum. -/
theorem stateSum_congr (s : I → P) (t : O → P) (g : P → ℕ) (e : P ≃ P') (g' : P' → ℕ)
    (hg : ∀ p, g' (e p) = g p) :
    stateSum k A (fun i => e (s i)) (fun o => e (t o)) g' = stateSum k A s t g :=
  stateSumOfCopairing_equiv _ _ _ s t _ e _ fun p => by rw [hg]

/-- The state sum of a disjoint union of decorated cospans is the tensor product of the state
sums, under the identification of a tensor power over a disjoint union with the tensor product
of the tensor powers. -/
theorem stateSum_sumMap (s : I → P) (t : O → P) (g : P → ℕ) (s' : I' → P') (t' : O' → P')
    (g' : P' → ℕ) :
    stateSum k A (Sum.map s s') (Sum.map t t') (Sum.elim g g') ∘ₗ
        (PiTensorProduct.tmulEquiv k A).toLinearMap =
      (PiTensorProduct.tmulEquiv k A).toLinearMap ∘ₗ
        TensorProduct.map (stateSum k A s t g) (stateSum k A s' t' g') := by
  have h1 : (fun p : P ⊕ P' => handleElement k A ^ Sum.elim g g' p) =
      Sum.elim (fun p => handleElement k A ^ g p) (fun p => handleElement k A ^ g' p) := by
    funext p
    cases p <;> rfl
  unfold stateSum
  rw [h1]
  exact stateSumOfCopairing_sumMap _ _ _ s t _ s' t' _

/-- The state sum of a cospan with one middle point of genus `g` and no outgoing point sends
`⨂ a i` to `ε (h ^ g * ∏ a i)`. -/
theorem stateSum_of_isEmpty (s : I → P) (t : O → P) (g : P → ℕ) [IsEmpty O] [Unique P]
    (a : I → A) :
    PiTensorProduct.isEmptyEquiv O (stateSum k A s t g (PiTensorProduct.tprod k a)) =
      counit (handleElement k A ^ g default * ∏ i, a i) :=
  stateSumOfCopairing_of_isEmpty _ _ _ s t _ a

/-- Reindexing the incoming set of a state sum. -/
theorem stateSum_comp_reindex (s : I → P) (t : O → P) (g : P → ℕ) (e : I' ≃ I) :
    stateSum k A s t g ∘ₗ (PiTensorProduct.reindex k (fun _ : I' => A) e).toLinearMap =
      stateSum k A (fun i => s (e i)) t g :=
  stateSumOfCopairing_comp_reindex _ _ _ s t _ e

/-- Reindexing the outgoing set of a state sum. -/
theorem reindex_comp_stateSum (s : I → P) (t : O → P) (g : P → ℕ) (e : O ≃ O') :
    (PiTensorProduct.reindex k (fun _ : O => A) e).toLinearMap ∘ₗ stateSum k A s t g =
      stateSum k A s (fun o => t (e.symm o)) g :=
  reindex_comp_stateSumOfCopairing _ _ _ s t _ e

end Coalgebra

section Frobenius

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] [Coalgebra k A]
  [FrobeniusAlgebra k A]

variable {I O E P P' P'' : Type*} [Fintype I] [Fintype O] [Fintype E] [Fintype P] [Fintype P']
  [Fintype P''] [DecidableEq P] [DecidableEq P'] [DecidableEq P''] [DecidableEq O] [DecidableEq E]

/-- The state sum, computed with any expression `Δ 1 = ∑ x j ⊗ y j`. -/
theorem stateSum_eq_stateSumOfCopairing {J : Type*} [Fintype J] (x y : J → A)
    (hxy : ∑ j, x j ⊗ₜ[k] y j = comul (1 : A)) (s : I → P) (t : O → P) (g : P → ℕ) :
    stateSum k A s t g =
      stateSumOfCopairing (counit : A →ₗ[k] k) x y s t fun p => handleElement k A ^ g p :=
  stateSumOfCopairing_eq _ _ _
    (sum_counit_mul_smul Finset.univ _ _ (sum_choose_tmul_eq_comul_one k A)) x y
    (sum_counit_mul_smul Finset.univ x y hxy) s t _

/-- The value of the state sum on pure tensors, for any expression `Δ 1 = ∑ x j ⊗ y j`. -/
theorem stateSum_tprod {J : Type*} [Fintype J] (x y : J → A)
    (hxy : ∑ j, x j ⊗ₜ[k] y j = comul (1 : A)) (s : I → P) (t : O → P) (g : P → ℕ) (a : I → A) :
    stateSum k A s t g (PiTensorProduct.tprod k a) =
      ∑ l : O → J, cospanForm k A s t g a (fun o => x (l o)) •
        PiTensorProduct.tprod k fun o => y (l o) := by
  rw [stateSum_eq_stateSumOfCopairing k A x y hxy, stateSumOfCopairing_tprod]
  rfl

/-- The pairing of a value of the state sum with a pure tensor is the form of the cospan. -/
theorem counitPow_mul_stateSum (s : I → P) (t : O → P) (g : P → ℕ) (a : I → A) (c : O → A) :
    counitPow (counit : A →ₗ[k] k) O
        (PiTensorProduct.tprod k c * stateSum k A s t g (PiTensorProduct.tprod k a)) =
      cospanForm k A s t g a c :=
  counitPow_mul_stateSumOfCopairing _ _ _
    (sum_counit_mul_smul Finset.univ _ _ (sum_choose_tmul_eq_comul_one k A)) s t _ a c

/-- **The state sum is determined by the form of its cospan**: a linear map whose values on pure
tensors pair with the pure tensors to the form of a decorated cospan is its state sum. -/
theorem eq_stateSum_of_counitPow_mul (s : I → P) (t : O → P) (g : P → ℕ)
    (f : (⨂[k] _ : I, A) →ₗ[k] ⨂[k] _ : O, A)
    (h : ∀ (a : I → A) (c : O → A), counitPow (counit : A →ₗ[k] k) O
      (PiTensorProduct.tprod k c * f (PiTensorProduct.tprod k a)) = cospanForm k A s t g a c) :
    f = stateSum k A s t g := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply]
  refine eq_of_counitPow_mul_eq (counit : A →ₗ[k] k) _ _
    (sum_counit_mul_smul Finset.univ _ _ (sum_choose_tmul_eq_comul_one k A)) fun c => ?_
  rw [h, counitPow_mul_stateSum]

/-- **Composition of state sums.** For cospans `I → P ← E` and `E → P' ← O` with genera `g`,
`g'`, and a map `κ` of `P ⊕ P'` onto `P''` whose fibres are joined by the edges
`e ↦ (t e, s' e)`, the composite of the state sums is the state sum of `I → P'' ← O` with genera
`g''`, where `g'' c` is the sum of the genera in the fibre of `c` plus the number of its edges
plus one minus the number of its points. -/
theorem stateSum_comp (s : I → P) (t : E → P) (g : P → ℕ) (s' : E → P') (t' : O → P')
    (g' : P' → ℕ) (κ : P ⊕ P' → P'') (g'' : P'' → ℕ)
    (hκ : ∀ e, κ (Sum.inl (t e)) = κ (Sum.inr (s' e))) (hsurj : Function.Surjective κ)
    (hconn : ∀ a b, κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (t e) ∧ b = Sum.inr (s' e)) a b)
    (hg : ∀ c, g'' c + Fintype.card {v // κ v = c} =
      ∑ v with κ v = c, Sum.elim g g' v + Fintype.card {e // κ (Sum.inl (t e)) = c} + 1) :
    stateSum k A s' t' g' ∘ₗ stateSum k A s t g =
      stateSum k A (fun i => κ (Sum.inl (s i))) (fun o => κ (Sum.inr (t' o))) g'' := by
  have hconn' : ∀ β β', κ β = κ β' →
      Relation.EqvGen (fun a b => ∃ n, Sum.inl (t n) = a ∧ Sum.inr (s' n) = b) β β' :=
    fun β β' h => Relation.EqvGen.mono (fun a b ⟨e, h1, h2⟩ => ⟨e, h1.symm, h2.symm⟩) _ _
      (hconn β β' h)
  have h1 : ∀ β : P ⊕ P', Sum.elim (fun p => handleElement k A ^ g p)
      (fun p => handleElement k A ^ g' p) β = handleElement k A ^ Sum.elim g g' β := by
    rintro (p | p) <;> rfl
  unfold stateSum
  rw [stateSumOfCopairing_comp _ _ _
    (sum_counit_mul_smul Finset.univ _ _ (sum_choose_tmul_eq_comul_one k A)) s t _ s' t' _ κ hκ
    hsurj hconn']
  congr 1
  funext c
  rw [← handleElement_eq_sum_mul_of_comul_one k A _ _ (sum_choose_tmul_eq_comul_one k A)]
  simp only [h1]
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 1
  have h2 := card_fiber_le_card_fiber_add_one (fun n => Sum.inl (t n)) (fun n => Sum.inr (s' n))
    κ hκ hconn' c
  have h3 := hg c
  omega

/-- The state sum of a cospan of genus `0` whose two legs are bijections, matching under
`e : I ≃ O`, is the reindexing along `e`. -/
theorem stateSum_of_bijective (s : I → P) (t : O → P) (e : I ≃ O) (ht : Function.Bijective t)
    (he : ∀ i, t (e i) = s i) :
    stateSum k A s t 0 = (PiTensorProduct.reindex k (fun _ : I => A) e).toLinearMap := by
  have h1 : (fun p : P => handleElement k A ^ (0 : P → ℕ) p) = 1 := by
    funext p
    simp
  unfold stateSum
  rw [h1]
  exact stateSumOfCopairing_of_bijective _ _ _
    (sum_counit_mul_smul Finset.univ _ _ (sum_choose_tmul_eq_comul_one k A)) s t e ht he

/-- The state sum of a cospan with one middle point of genus `g` and one outgoing point sends
`⨂ a i` to `h ^ g * ∏ a i`. -/
theorem stateSum_tprod_of_unique (s : I → P) (t : O → P) (g : P → ℕ) [Unique O] [Unique P]
    (a : I → A) :
    stateSum k A s t g (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k fun _ => handleElement k A ^ g default * ∏ i, a i :=
  stateSumOfCopairing_tprod_of_unique _ _ _
    (sum_counit_mul_smul Finset.univ _ _ (sum_choose_tmul_eq_comul_one k A)) s t _ a

/-- The state sum of a cospan of genus `0` with one incoming, one middle and two outgoing points
is the coproduct. -/
theorem stateSum_comul {O₁ O₂ : Type*} [Unique O₁] [Unique O₂] [Unique I] [Unique P] (s : I → P)
    (t : O₁ ⊕ O₂ → P) (a : I → A) :
    (PiTensorProduct.tmulEquiv k A).symm (stateSum k A s t 0 (PiTensorProduct.tprod k a)) =
      TensorProduct.map
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : O₁ => A) default).symm.toLinearMap
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : O₂ => A) default).symm.toLinearMap
        (comul (a default)) := by
  obtain ⟨S, hS'⟩ := exists_comul_one_eq_sum k A
  have hS : ∑ j : S, (j : A × A).1 ⊗ₜ[k] (j : A × A).2 = comul (1 : A) := by
    rw [Finset.sum_coe_sort S fun i => i.1 ⊗ₜ[k] i.2]
    exact hS'
  have hxy := sum_counit_mul_smul Finset.univ _ _ hS
  rw [stateSum_tprod k A _ _ hS, map_sum, comul_eq_sum_mul_tmul Finset.univ _ _ hS, map_sum]
  have h1 : ∀ j : S,
      TensorProduct.map
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : O₁ => A) default).symm.toLinearMap
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : O₂ => A) default).symm.toLinearMap
        ((a default * (j : A × A).1) ⊗ₜ[k] (j : A × A).2) =
      ∑ j' : S, (counit (a default * (j : A × A).1 * (j' : A × A).1) : k) •
        ((PiTensorProduct.tprod k fun _ : O₁ => (j' : A × A).2) ⊗ₜ[k]
          PiTensorProduct.tprod k fun _ : O₂ => (j : A × A).2) := by
    intro j
    conv_lhs => rw [← hxy (a default * (j : A × A).1)]
    simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul', map_sum, map_smul,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_symm_apply']
  simp only [h1]
  rw [Finset.sum_comm]
  refine (Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow O₁ O₂ _).trans
    ((Equiv.funUnique O₁ _).prodCongr (Equiv.funUnique O₂ _))) _ _ fun l => ?_).trans
    (Fintype.sum_prod_type' _)
  rw [map_smul, PiTensorProduct.tmulEquiv_symm_apply]
  have h2 : (fun o : O₁ => ((l (Sum.inl o) : S) : A × A).2) =
      fun _ => ((l (Sum.inl default) : S) : A × A).2 := by
    funext o
    rw [Unique.eq_default o]
  have h3 : (fun o : O₂ => ((l (Sum.inr o) : S) : A × A).2) =
      fun _ => ((l (Sum.inr default) : S) : A × A).2 := by
    funext o
    rw [Unique.eq_default o]
  rw [h2, h3]
  congr 1
  change cospanWeight _ s t _ a _ = _
  rw [cospanWeight_of_unique, Fintype.prod_unique, Fintype.prod_sum_type, Fintype.prod_unique,
    Fintype.prod_unique]
  simp [mul_comm, mul_left_comm]

end Frobenius

end FrobeniusAlgebra
