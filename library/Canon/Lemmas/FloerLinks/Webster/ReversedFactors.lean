import Canon.Lemmas.FloerLinks.Webster.VectorRecursion

/-!
# The vectors of Stendhal triples with the factors in the source's order

The first factor of the tensor product of a row is the module of its rightmost end. With this end
put last the quantum group acts through Webster's coproduct, and a red strand added on the right
tensors the vector of a triple with a highest weight vector on the right, as in his induction.

## Main result

* `FoamCat.Webster.exists_lastFactor_projectiveVector`
-/

universe u

open CategoryTheory TensorProduct

open scoped LaurentPolynomial

noncomputable section

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {k : Type*} [CommRing k] {q : kˣ} {V W : Type*} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] (hC : C.IsFiniteType)
  (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (σ : RestrictedUq R k q →ₐ[k] Module.End k W)

/-- After the exchange of the two factors `E_i` acts on a tensor product as
`E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem comm_tensorRep_E (i : I) (z : V ⊗[k] W) :
    TensorProduct.comm k V W (tensorRep hC ρ σ (E R k q i 1) z) =
      map (σ (E R k q i 1)) .id (TensorProduct.comm k V W z) +
        map (σ (K R k q (R.root i))) (ρ (E R k q i 1)) (TensorProduct.comm k V W z) := by
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  induction z with
  | zero => simp only [map_zero, add_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_add_add_comm]
  | tmul v w => simp [E_zero]

/-- After the exchange of the two factors `F_i` acts on a tensor product as
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem comm_tensorRep_F (i : I) (z : V ⊗[k] W) :
    TensorProduct.comm k V W (tensorRep hC ρ σ (F R k q i 1) z) =
      map (σ (F R k q i 1)) (ρ (K R k q (-R.root i))) (TensorProduct.comm k V W z) +
        map .id (ρ (F R k q i 1)) (TensorProduct.comm k V W z) := by
  rw [tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
  induction z with
  | zero => simp only [map_zero, add_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_add_add_comm]
  | tmul v w => simp [F_zero]

end QuantumGroup.RestrictedUq

namespace FoamCat.Webster

open KLR QuantumGroup FloerLinks.Webster

variable {I : Type u} [Fintype I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {q : ℤ[T;T⁻¹]ˣ} (col : Colouring C hC hN q w)

/-- **The order of the factors in the vectors of Stendhal triples.** Let the module of the rightmost
end of a row, the first factor, come last instead. Then the quantum group acts through Webster's
coproduct, `Δ K_μ = K_μ ⊗ K_μ`, `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` and `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`,
and the vector of a triple with a red strand added on the right is the vector of the triple tensored
with a highest weight vector on the right. -/
theorem exists_lastFactor_projectiveVector {n : ℕ} (r : Fin (n + 1) → (I → ℕ) × Bool) :
    let X := RibbonDiagramB.obj (rowObj col.obj r)
    let Y := RibbonDiagramB.obj (rowObj col.obj (Fin.init r))
    let Z := endObj col (r (Fin.last n))
    let K := RestrictedUq.K (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q
    let E := fun i =>
      RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1
    let F := fun i =>
      RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1
    let α := (ReductiveDatum.simplyConnected C hC hN).latticeDatum.root
    ∃ σ : X.obj.V ≃ₗ[ℤ[T;T⁻¹]] Y.obj.V ⊗[ℤ[T;T⁻¹]] Z.obj.V,
      (∀ μ x, σ (X.obj.ρ (K μ) x) = map (Y.obj.ρ (K μ)) (Z.obj.ρ (K μ)) (σ x)) ∧
      (∀ i x, σ (X.obj.ρ (E i) x) = map (Y.obj.ρ (E i)) .id (σ x) +
        map (Y.obj.ρ (K (α i))) (Z.obj.ρ (E i)) (σ x)) ∧
      (∀ i x, σ (X.obj.ρ (F i) x) = map (Y.obj.ρ (F i)) (Z.obj.ρ (K (-α i))) (σ x) +
        map .id (Z.obj.ρ (F i)) (σ x)) ∧
      ∀ (ν : Multiset I) (t : StendhalTriple (labels C w (Fin.init r)) ν),
        σ (projectiveVector col r (t.addRed (labels C w r))) =
          projectiveVector col (Fin.init r) t ⊗ₜ col.signedVec (r (Fin.last n)) := by
  intro X Y Z K E F α
  have hcast : ∀ {P P' : List (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN)
      ℤ[T;T⁻¹] q × Bool)} (h : P = P'), Function.Bijective (rowCast h) := by
    rintro P _ rfl
    exact Function.bijective_id
  let L := [signed col.obj (r (Fin.last n))]
  let M := rowList col.obj (Fin.init r)
  have hb : Function.Bijective (rowPush col r) :=
    (hcast _).comp ⟨Function.LeftInverse.injective (g := (rowSplit L M).hom.1)
      fun x => congrArg (fun φ => φ.hom.1 x) (rowJoin_comp_rowSplit L M), rowTensor_surjective L M⟩
  let e := LinearEquiv.ofBijective (rowPush col r) hb
  have hact : ∀ u x, e.symm (X.obj.ρ u x) = RestrictedUq.tensorRep
      (ReductiveDatum.simplyConnected C hC hN).isFiniteType Z.obj.ρ Y.obj.ρ u (e.symm x) := by
    intro u x
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact (hom_rho_apply (rowJoin L M ≫ eqToHom (congrArg
      (fun J => RibbonDiagramB.obj (RibbonDiagramB.listRow J)) (cons_rowList_init col r))) u z).symm
  refine ⟨e.symm.trans (TensorProduct.comm _ _ _), fun μ x => ?_, fun i x => ?_, fun i x => ?_,
    fun ν t => ?_⟩
  · rw [LinearEquiv.trans_apply, hact, LinearEquiv.trans_apply]
    generalize e.symm x = z
    rw [RestrictedUq.tensorRep_K]
    exact (TensorProduct.map_comm _ _ _).symm
  · rw [LinearEquiv.trans_apply, hact, LinearEquiv.trans_apply]
    exact RestrictedUq.comm_tensorRep_E _ _ _ i _
  · rw [LinearEquiv.trans_apply, hact, LinearEquiv.trans_apply]
    exact RestrictedUq.comm_tensorRep_F _ _ _ i _
  · rw [LinearEquiv.trans_apply, projectiveVector_addRed]
    exact congrArg (TensorProduct.comm _ _ _) (e.symm_apply_apply _)

end FoamCat.Webster

end
