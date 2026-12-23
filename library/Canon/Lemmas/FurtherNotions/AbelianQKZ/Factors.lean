/-
Operators on one factor and on two factors of the tensor product of a family of modules.
-/
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements.TensorFactors
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Operators on factors of a tensor product

For a family of modules `V k` over a commutative semiring, an endomorphism of `V i` acts on the
`i`-th factor of `⨂ V k`, and an endomorphism of `V i ⊗ V j`, `i ≠ j`, acts on the factors `i` and
`j`.  Both actions are homomorphisms of algebras.  Operators on different factors commute, and so
do operators on two factors that are built from commuting operators on the single factors, also
when the pairs of factors overlap.

## Main definitions

* `AbelianQKZ.slot i`: the action of endomorphisms of `V i` on the `i`-th factor.
* `AbelianQKZ.pairSlot hij`: the action of endomorphisms of `V i ⊗ V j` on the factors `i`, `j`.

## Main results

* `AbelianQKZ.pairSlot_map`: a tensor product of two operators acts as the product of the actions.
* `AbelianQKZ.pairSlot_comm`: the order of the two factors does not matter.
* `AbelianQKZ.commute_of_mem_slotAlgebra`: operators that are built from commuting operators on
  single factors commute.
-/

open Function PiTensorProduct TensorProduct

noncomputable section

namespace FurtherNotions.AbelianQKZ

variable {ι R : Type*} [DecidableEq ι] [CommSemiring R] {V : ι → Type*}
  [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)]

/-- The action of the endomorphisms of `V i` on the `i`-th factor of the tensor product. -/
def slot (i : ι) : Module.End R (V i) →ₐ[R] Module.End R (⨂[R] k, V k) :=
  AlgHom.ofLinearMap
    { toFun := fun A => PiTensorProduct.map (update (fun _ => LinearMap.id) i A)
      map_add' := fun A B => PiTensorProduct.map_update_add _ i A B
      map_smul' := fun c A => PiTensorProduct.map_update_smul _ i c A }
    (by
      change PiTensorProduct.map (update (fun _ => LinearMap.id) i LinearMap.id) = LinearMap.id
      rw [update_eq_self_iff.2 rfl, PiTensorProduct.map_id])
    (fun A B => by
      change PiTensorProduct.map _ = PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _
      rw [← PiTensorProduct.map_comp]
      congr 1
      funext k
      by_cases h : k = i
      · subst h
        simp only [update_self]
        rfl
      · simp only [update_of_ne h, LinearMap.comp_id])

/-- On a pure tensor the action on the `i`-th factor changes the `i`-th vector alone. -/
theorem slot_tprod (i : ι) (A : Module.End R (V i)) (v : ∀ k, V k) :
    slot i A (tprod R v) = tprod R (update v i (A (v i))) := by
  change PiTensorProduct.map _ (tprod R v) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext k
  by_cases h : k = i
  · subst h
    simp
  · simp [update_of_ne h]

/-- Operators on different factors commute. -/
theorem commute_slot {i j : ι} (hij : i ≠ j) (A : Module.End R (V i)) (B : Module.End R (V j)) :
    Commute (slot i A) (slot j B) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change slot i A (slot j B (tprod R v)) = slot j B (slot i A (tprod R v))
  rw [slot_tprod, slot_tprod, slot_tprod, slot_tprod, update_of_ne hij, update_of_ne hij.symm,
    update_comm hij]

/-- Putting the vectors of the factors `i` and `j` back into their places gives the same pure
tensor. -/
theorem replacePair_self {i j : ι} (hij : i ≠ j) (v : ∀ k, V k) :
    replacePair (R := R) hij v (v i ⊗ₜ v j) = tprod R v := by
  simp [replacePair_tmul]

/-- The value at a pure tensor of an operator on the factors `i` and `j`. -/
theorem onFactors_tprod {i j : ι} (hij : i ≠ j) (T : Module.End R (V i ⊗[R] V j)) (v : ∀ k, V k) :
    onFactors hij T (tprod R v) = replacePair hij v (T (v i ⊗ₜ v j)) :=
  PiTensorProduct.lift.tprod v

/-- An operator on the factors `i` and `j` acts on the tensor that stands in these places. -/
theorem onFactors_replacePair {i j : ι} (hij : i ≠ j) (T : Module.End R (V i ⊗[R] V j))
    (v : ∀ k, V k) (t : V i ⊗[R] V j) :
    onFactors hij T (replacePair hij v t) = replacePair hij v (T t) := by
  refine LinearMap.congr_fun (f := onFactors hij T ∘ₗ replacePair hij v)
    (g := replacePair hij v ∘ₗ T) (TensorProduct.ext' fun x y => ?_) t
  rw [LinearMap.comp_apply, replacePair_tmul, onFactors_tprod, replacePair_update_right,
    replacePair_update_left, update_of_ne hij, update_self, update_self, LinearMap.comp_apply]

/-- The action of the endomorphisms of `V i ⊗ V j` on the factors `i` and `j` of the tensor
product. -/
def pairSlot {i j : ι} (hij : i ≠ j) :
    Module.End R (V i ⊗[R] V j) →ₐ[R] Module.End R (⨂[R] k, V k) :=
  AlgHom.ofLinearMap
    { toFun := onFactors hij
      map_add' := fun S T => PiTensorProduct.ext (MultilinearMap.ext fun v => by
        simp [onFactors_tprod])
      map_smul' := fun c T => PiTensorProduct.ext (MultilinearMap.ext fun v => by
        simp [onFactors_tprod]) }
    (PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp [onFactors_tprod, replacePair_self]))
    (fun S T => PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp [onFactors_tprod, onFactors_replacePair]))

/-- The value at a pure tensor of the action on two factors. -/
theorem pairSlot_tprod {i j : ι} (hij : i ≠ j) (T : Module.End R (V i ⊗[R] V j)) (v : ∀ k, V k) :
    pairSlot hij T (tprod R v) = replacePair hij v (T (v i ⊗ₜ v j)) :=
  onFactors_tprod hij T v

/-- The tensor product of two operators acts as the product of their actions on the factors. -/
theorem pairSlot_map {i j : ι} (hij : i ≠ j) (A : Module.End R (V i)) (B : Module.End R (V j)) :
    pairSlot hij (TensorProduct.map A B) = slot i A * slot j B := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change pairSlot hij (TensorProduct.map A B) (tprod R v) = slot i A (slot j B (tprod R v))
  rw [pairSlot_tprod, slot_tprod, slot_tprod, TensorProduct.map_tmul, replacePair_tmul,
    update_of_ne hij, update_comm hij]

/-- The order of the two factors does not matter. -/
theorem pairSlot_comm {i j : ι} (hij : i ≠ j) (T : Module.End R (V i ⊗[R] V j)) :
    pairSlot hij.symm ((TensorProduct.comm R (V i) (V j)).conj T) = pairSlot hij T := by
  have h : ∀ v : ∀ k, V k,
      replacePair hij.symm v ∘ₗ (TensorProduct.comm R (V i) (V j)).toLinearMap =
        replacePair hij v := fun v => TensorProduct.ext' fun x y => by
    simp [replacePair_tmul, update_comm hij]
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change pairSlot hij.symm ((TensorProduct.comm R (V i) (V j)).conj T) (tprod R v) =
    pairSlot hij T (tprod R v)
  rw [pairSlot_tprod, pairSlot_tprod, ← h v]
  simp [LinearEquiv.conj_apply]

/-- An operator on the first of two factors acts on the factor `i`. -/
theorem pairSlot_map_one {i j : ι} (hij : i ≠ j) (A : Module.End R (V i)) :
    pairSlot hij (TensorProduct.map A LinearMap.id) = slot i A := by
  rw [pairSlot_map, show slot j (LinearMap.id : V j →ₗ[R] V j) = 1 from map_one (slot j), mul_one]

/-- An operator on the second of two factors acts on the factor `j`. -/
theorem pairSlot_one_map {i j : ι} (hij : i ≠ j) (B : Module.End R (V j)) :
    pairSlot hij (TensorProduct.map LinearMap.id B) = slot j B := by
  rw [pairSlot_map, show slot i (LinearMap.id : V i →ₗ[R] V i) = 1 from map_one (slot i), one_mul]

section Adjoin

variable (S : ∀ k, Set (Module.End R (V k)))

/-- The operators on `V i ⊗ V j` that are built from given operators on `V i` and on `V j`. -/
def pairAlgebra (i j : ι) : Subalgebra R (Module.End R (V i ⊗[R] V j)) :=
  Algebra.adjoin R ((fun A => TensorProduct.map A LinearMap.id) '' S i ∪
    (fun B => TensorProduct.map LinearMap.id B) '' S j)

/-- The operators on the whole product that are built from given operators on the factors. -/
def slotAlgebra : Subalgebra R (Module.End R (⨂[R] k, V k)) :=
  Algebra.adjoin R (⋃ k, slot k '' S k)

variable {S}

/-- The action of a given operator on one factor belongs to the algebra of operators on the product.
-/
theorem slot_mem_slotAlgebra {k : ι} {A : Module.End R (V k)} (hA : A ∈ S k) :
    slot k A ∈ slotAlgebra S :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨k, A, hA, rfl⟩)

/-- What is built on two factors is built on the whole product. -/
theorem pairSlot_mem_slotAlgebra {i j : ι} (hij : i ≠ j) {T : Module.End R (V i ⊗[R] V j)}
    (hT : T ∈ pairAlgebra S i j) : pairSlot hij T ∈ slotAlgebra S := by
  have h : (pairAlgebra S i j).map (pairSlot hij) ≤ slotAlgebra S := by
    rw [pairAlgebra, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩, rfl⟩
    · exact (pairSlot_map_one hij A).symm ▸ slot_mem_slotAlgebra hA
    · exact (pairSlot_one_map hij B).symm ▸ slot_mem_slotAlgebra hB
  exact h ⟨T, hT, rfl⟩

/-- Commuting operators on the factors build commuting operators on the product. -/
theorem commute_of_mem_slotAlgebra (hS : ∀ k, ∀ A ∈ S k, ∀ B ∈ S k, Commute A B)
    {a b : Module.End R (⨂[R] k, V k)} (ha : a ∈ slotAlgebra S) (hb : b ∈ slotAlgebra S) :
    Commute a b := by
  have key : ∀ x ∈ ⋃ k, slot k '' S k, ∀ y ∈ ⋃ k, slot k '' S k, Commute x y := by
    intro x hx y hy
    obtain ⟨i, A, hA, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, B, hB, rfl⟩ := Set.mem_iUnion.1 hy
    by_cases hij : i = j
    · subst hij
      exact (hS i A hA B hB).map (slot i)
    · exact commute_slot hij A B
  exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb fun y hy =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha fun x hx => (key y hy x hx)).symm

end Adjoin

end FurtherNotions.AbelianQKZ
