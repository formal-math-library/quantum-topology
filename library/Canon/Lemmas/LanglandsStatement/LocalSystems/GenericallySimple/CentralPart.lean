import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# The central part of the adjoint bundle

A functional on the Lie algebra of a group that is invariant under the adjoint action sends the
adjoint rows of a torsor to functions on the base.

## Main definitions

* `HopfAlgebra.AffineTorsor.centralPart`: the function of a row.

## Main results

* `HopfAlgebra.AffineTorsor.IsConnectionOver.exists_bracket`: a connection acts on the central part
  of a row by its derivation of the base.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (PointDerivation adjointCoact antipode)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n : ℕ} {d : Fin n → Fin n → H}

/-- An invariant functional on the Lie algebra takes values in the functions on the base on adjoint
rows. -/
theorem exists_centralPart (T : AffineTorsor k H B) {v : Fin n → k}
    (hv : ∀ j, ∑ i, v i • d i j = algebraMap k H (v j)) :
    ∃ c : T.rows (fun i l ↦ antipode k (d l i)) →ₗ[B] B,
      ∀ x, algebraMap B T.A (c x) = ∑ i, v i • (x : Fin n → T.A) i := by
  have := T.isTorsor.faithfullyFlat
  have hinj : Function.Injective (algebraMap B T.A) := FaithfulSMul.algebraMap_injective B T.A
  have h : ∀ x : T.rows (fun i l ↦ antipode k (d l i)),
      ∑ i, v i • (x : Fin n → T.A) i ∈ Set.range (algebraMap B T.A) := fun x ↦ by
    refine T.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.2 ?_)
    have hx := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2
    simp only [map_sum, map_smul, hx, Finset.smul_sum, ← TensorProduct.tmul_smul]
    rw [Finset.sum_comm]
    simp only [← TensorProduct.tmul_sum, ← map_smul, ← map_sum, hv,
      Algebra.algebraMap_eq_smul_one, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [TensorProduct.smul_tmul']
  choose c hc using h
  exact ⟨{ toFun := c
           map_add' := fun x y ↦ hinj (by simp [hc, Finset.sum_add_distrib])
           map_smul' := fun b x ↦ hinj (by
             simp [hc, Finset.mul_sum, Algebra.smul_def, mul_left_comm]) }, hc⟩

/-- The value of an invariant functional on an adjoint row. -/
def centralPart (T : AffineTorsor k H B) {v : Fin n → k}
    (hv : ∀ j, ∑ i, v i • d i j = algebraMap k H (v j)) :
    T.rows (fun i l ↦ antipode k (d l i)) →ₗ[B] B :=
  (T.exists_centralPart hv).choose

variable {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} {v : Fin n → k}
  {hv : ∀ j, ∑ i, v i • d i j = algebraMap k H (v j)}

theorem algebraMap_centralPart (x : T.rows (fun i l ↦ antipode k (d l i))) :
    algebraMap B T.A (T.centralPart hv x) = ∑ i, v i • (x : Fin n → T.A) i :=
  (T.exists_centralPart hv).choose_spec x

theorem centralPart_eq {x : T.rows (fun i l ↦ antipode k (d l i))} {b : B}
    (h : ∑ i, v i • (x : Fin n → T.A) i = algebraMap B T.A b) : T.centralPart hv x = b := by
  have := T.isTorsor.faithfullyFlat
  exact FaithfulSMul.algebraMap_injective B T.A ((algebraMap_centralPart x).trans h)

/-- The central part commutes with maps of torsors. -/
theorem Hom.centralPart_mapRows {ψ : B →ₐ[k] B'} (f : Hom ψ T T')
    (x : T.rows (fun i l ↦ antipode k (d l i))) :
    T'.centralPart hv (f.mapRows x) = ψ (T.centralPart hv x) :=
  centralPart_eq (by
    rw [← f.map_algebraMap, algebraMap_centralPart, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul f.toAlgHom _ _).symm)

/-- The bracket of two connections. -/
theorem IsConnectionOver.lie {D D' : Derivation k B B} {δ δ' : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) (h' : T.IsConnectionOver D' δ') :
    T.IsConnectionOver ⁅D, D'⁆ ⁅δ, δ'⁆ where
  isEquivariant := by
    have e : (⁅δ, δ'⁆ : Derivation k T.A T.A).toLinearMap =
        δ.toLinearMap ∘ₗ δ'.toLinearMap - δ'.toLinearMap ∘ₗ δ.toLinearMap :=
      LinearMap.ext fun a ↦ Derivation.commutator_apply a
    refine LinearMap.ext fun a ↦ ?_
    have h₁ := (h.isEquivariant.comp h'.isEquivariant).apply a
    have h₂ := (h'.isEquivariant.comp h.isEquivariant).apply a
    rw [e]
    simp only [LinearMap.comp_apply, LinearMap.rTensor_sub, LinearMap.sub_apply, map_sub] at *
    rw [h₁, h₂]
  apply_algebraMap b := by
    rw [Derivation.commutator_apply, Derivation.commutator_apply, h'.apply_algebraMap,
      h.apply_algebraMap, h.apply_algebraMap, h'.apply_algebraMap, map_sub]

variable {b : Module.Basis (Fin n) k (PointDerivation k H)} [Algebra.FiniteType k H]
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}

/-- An equivariant derivation over zero is the vertical derivation of a row. -/
theorem IsConnectionOver.exists_row {δ : Derivation k T.A T.A} (h : T.IsConnectionOver 0 δ) :
    ∃ x : T.rows (fun i l ↦ antipode k (d l i)), δ = T.rowDerivation hb x := by
  have h0 : T.IsConnectionOver (0 : Derivation k B B) 0 :=
    ⟨LinearMap.ext fun a ↦ by simp, fun b ↦ by simp⟩
  obtain ⟨x, hx, -⟩ := h0.existsUnique_row hb h
  exact ⟨x, by simpa using hx⟩

/-- The bracket of a connection with the vertical derivation of a row is the vertical derivation of
the derived row. -/
theorem IsConnectionOver.exists_bracket {D : Derivation k B B} {δ : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) (x : T.rows (fun i l ↦ antipode k (d l i))) :
    ∃ y : T.rows (fun i l ↦ antipode k (d l i)), T.centralPart hv y = D (T.centralPart hv x) ∧
      ⁅δ, T.rowDerivation hb x⁆ = T.rowDerivation hb y := by
  have hx := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2
  let y : T.rows (fun i l ↦ antipode k (d l i)) := ⟨fun i ↦ δ ((x : Fin n → T.A) i),
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ by
      rw [← Derivation.coeFn_coe, ← h.isEquivariant.apply, hx]
      simp⟩
  have hy : ∀ i, (y : Fin n → T.A) i = δ ((x : Fin n → T.A) i) := fun _ ↦ rfl
  refine ⟨y, centralPart_eq ?_, Derivation.ext fun a ↦ ?_⟩
  · simp only [← h.apply_algebraMap, algebraMap_centralPart, map_sum, hy]
    exact Finset.sum_congr rfl fun i _ ↦ (δ.map_smul _ _).symm
  · rw [Derivation.commutator_apply, rowDerivation_apply, rowDerivation_apply, rowDerivation_apply,
      show T.coaction.coact (δ a) = _ from (h.isEquivariant.apply a).symm]
    induction T.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, ← hx, ← hy]; abel
    | tmul p f =>
      simp [RightComodule.formOfRow_apply, hy]
      ring

end HopfAlgebra.AffineTorsor
