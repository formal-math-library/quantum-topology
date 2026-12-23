/-
The tensor cube of an integral form: values in the generic algebra and action on representations.
-/
import Canon.Lemmas.Hopf.SubalgebraRep

/-!
# The tensor cube of an integral form

For a subalgebra `S` over `A` of an algebra `H` over the fraction field `K`, the map
`S ⊗ (S ⊗ S) → H ⊗ (H ⊗ H)` and the action of `S ⊗ (S ⊗ S)` on triple tensor products of
representations of `k ⊗ S` are multiplicative and commute with the embeddings of the tensor square
and with the coproduct in either factor.

## Main results

* `Subalgebra.tensorVal₃_mul`, `Subalgebra.tripleRep_mul`
* `Subalgebra.tensorVal₃_assoc_map`, `Subalgebra.tensorVal₃_map_comul`
* `Subalgebra.assoc_comp_extTensorRep`, `Subalgebra.extTensorRep_tensorRep`
-/

open TensorProduct Hopf

namespace Subalgebra

section Val

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H] (S : Subalgebra A H)

omit [IsFractionRing A K] in
/-- The map of tensor cubes is multiplicative. -/
theorem tensorVal₃_mul (x y : S ⊗[A] (S ⊗[A] S)) :
    S.tensorVal₃ (K := K) (x * y) = S.tensorVal₃ (K := K) x * S.tensorVal₃ (K := K) y :=
  map_mul ((Algebra.TensorProduct.mapOfCompatibleSMul K A A H (H ⊗[K] H)).comp
    (Algebra.TensorProduct.map S.val (S.tensorVal (K := K)))) x y

omit [IsFractionRing A K] in
/-- The outer factors. -/
theorem tensorVal₃_map_includeRight (t : S ⊗[A] S) :
    S.tensorVal₃ (K := K) (Algebra.TensorProduct.map (AlgHom.id A S)
        Algebra.TensorProduct.includeRight t) =
      Algebra.TensorProduct.map (AlgHom.id K H) Algebra.TensorProduct.includeRight
        (S.tensorVal (K := K) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add a b ha hb => simp only [map_add, ha, hb]

omit [IsFractionRing A K] in
/-- The first two factors. -/
theorem tensorVal₃_map_includeLeft (t : S ⊗[A] S) :
    S.tensorVal₃ (K := K) (Algebra.TensorProduct.map (AlgHom.id A S)
        Algebra.TensorProduct.includeLeft t) =
      Algebra.TensorProduct.map (AlgHom.id K H) Algebra.TensorProduct.includeLeft
        (S.tensorVal (K := K) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add a b ha hb => simp only [map_add, ha, hb]

variable [Module.Flat A S] (Δ : H →ₐ[K] H ⊗[K] H)
  (hΔ : ∀ x : S, Δ x ∈ (S.tensorVal (K := K)).range)

/-- The coproduct in the first factor. -/
theorem tensorVal₃_assoc_map (t : S ⊗[A] S) :
    S.tensorVal₃ (K := K) (TensorProduct.assoc A S S S
        (Algebra.TensorProduct.map (S.comulRestrict Δ hΔ) (AlgHom.id A S) t)) =
      Algebra.TensorProduct.assoc K K K H H H
        (Algebra.TensorProduct.map Δ (AlgHom.id K H) (S.tensorVal (K := K) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, S.tensorVal₃_assoc_tmul,
      S.tensorVal_comulRestrict]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The coproduct in the second factor. -/
theorem tensorVal₃_map_comul (t : S ⊗[A] S) :
    S.tensorVal₃ (K := K) (Algebra.TensorProduct.map (AlgHom.id A S) (S.comulRestrict Δ hΔ) t) =
      Algebra.TensorProduct.map (AlgHom.id K H) Δ (S.tensorVal (K := K) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [S.tensorVal_comulRestrict]
  | add a b ha hb => simp only [map_add, ha, hb]

variable {k : Type*} [CommRing k] [Algebra A k] {V W X : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  (ρ : k ⊗[A] S →ₐ[k] Module.End k V) (σ : k ⊗[A] S →ₐ[k] Module.End k W)
  (τ : k ⊗[A] S →ₐ[k] Module.End k X)

/-- The action of the tensor square through a tensor product in the first factor. -/
theorem assoc_comp_extTensorRep (t : S ⊗[A] S) :
    (TensorProduct.assoc k V W X).toLinearMap ∘ₗ
        extTensorRep (S.tensorRep Δ hΔ ρ σ) τ (S.inclTensor k t) =
      S.tripleRep ρ σ τ (TensorProduct.assoc A S S S
          (Algebra.TensorProduct.map (S.comulRestrict Δ hΔ) (AlgHom.id A S) t)) ∘ₗ
        (TensorProduct.assoc k V W X).toLinearMap := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← S.assoc_comp_map_pairRep ρ σ τ,
      ← S.tensorRep_one_tmul Δ hΔ ρ σ (S.tensorVal_comulRestrict Δ hΔ x)]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- The action of the tensor square through a tensor product in the second factor. -/
theorem extTensorRep_tensorRep (t : S ⊗[A] S) :
    extTensorRep ρ (S.tensorRep Δ hΔ σ τ) (S.inclTensor k t) =
      S.tripleRep ρ σ τ (Algebra.TensorProduct.map (AlgHom.id A S) (S.comulRestrict Δ hΔ) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, S.tripleRep_tmul,
      ← S.tensorRep_one_tmul Δ hΔ σ τ (S.tensorVal_comulRestrict Δ hΔ y)]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end Val

section Rep

variable {A H : Type*} [CommRing A] [Ring H] [Algebra A H] (S : Subalgebra A H)
  {k : Type*} [CommRing k] [Algebra A k] {V W X : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  (ρ : k ⊗[A] S →ₐ[k] Module.End k V) (σ : k ⊗[A] S →ₐ[k] Module.End k W)
  (τ : k ⊗[A] S →ₐ[k] Module.End k X)

/-- The action of the tensor cube is multiplicative. -/
theorem tripleRep_mul (x y : S ⊗[A] (S ⊗[A] S)) :
    S.tripleRep ρ σ τ (x * y) = S.tripleRep ρ σ τ x * S.tripleRep ρ σ τ y :=
  map_mul ((extTensorRep ρ (extTensorRep σ τ)).toRingHom.comp
    ((Algebra.TensorProduct.mapOfCompatibleSMul k A A (k ⊗[A] S)
      ((k ⊗[A] S) ⊗[k] (k ⊗[A] S))).comp
      (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (S.inclTensor k))).toRingHom)
    x y

/-- The action of the outer factors. -/
theorem tripleRep_map_includeRight (t : S ⊗[A] S) :
    S.tripleRep ρ σ τ (Algebra.TensorProduct.map (AlgHom.id A S)
        Algebra.TensorProduct.includeRight t) =
      extTensorRep ρ (extTensorRep σ τ) (Algebra.TensorProduct.map (AlgHom.id k (k ⊗[A] S))
        Algebra.TensorProduct.includeRight (S.inclTensor k t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The action of the first two factors. -/
theorem tripleRep_map_includeLeft (t : S ⊗[A] S) :
    S.tripleRep ρ σ τ (Algebra.TensorProduct.map (AlgHom.id A S)
        Algebra.TensorProduct.includeLeft t) =
      extTensorRep ρ (extTensorRep σ τ) (Algebra.TensorProduct.map (AlgHom.id k (k ⊗[A] S))
        Algebra.TensorProduct.includeLeft (S.inclTensor k t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end Rep

end Subalgebra
