/-
Conformal blocks and the action of matrices of functions on a compact Riemann surface.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Inserting
import Canon.Lemmas.FurtherProofs.LaszloLoops.GlobalWords

/-!
# Conformal blocks are invariant under matrices of functions

A word of functions on a compact Riemann surface, acting at all the points together, keeps every
conformal block.  So an operator over a matrix of determinant one, of functions with one pole,
multiplies the forms killed by the functions with one pole by a number, the power `K` of one number
at the level `K`.

## Main results

* `LaszloLoops.apply_tprod_seriesOperator`: words of functions.
* `LaszloLoops.exists_forall_apply_seriesOperator`: matrices of functions with one pole.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
  QuantumRep.SUn FarTopology.ConformalBlocks Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

variable {N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (hN : 2 ≤ N) (K : ℕ)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {P : InsertionData X κ}

/-- **Words of functions keep the conformal blocks.** -/
theorem apply_tprod_seriesOperator {ψ : Module.Dual ℂ (⨂[ℂ] _k : κ, vacuumModule hN K)}
    (hψ : ψ ∈ (conformalRelations P fun _ => vacuumRep hN K).dualAnnihilator)
    {w : List (GlobalFactor N κ)} (hw : ∀ f ∈ w, f.2 ∈ P.expansions)
    (u : κ → vacuumModule hN K) :
    ψ (PiTensorProduct.tprod ℂ fun k => seriesOperator hN K (wordAtPoint w k) (u k)) =
      ψ (PiTensorProduct.tprod ℂ u) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [← ih fun f hf => hw f (List.mem_cons_of_mem _ hf)]
    set D : κ → Module.End ℂ (vacuumModule hN K) := fun k =>
      (vacuumRep hN K).toLieHom (loop _ _ (f.2 k ⊗ₜ single f.1.1.1 f.1.1.2 f.1.2 (1 : ℂ)))
    have hD : ∀ k v, ∃ n, (D k ^ n) v = 0 := fun k =>
      exists_vacuumRep_pow_eq_zero hN K f.1.2 (f.2 k)
    have hsum : ∀ v, ∃ n, ((∑ k, factorMap (fun _ => vacuumModule hN K) k (D k)) ^ n) v = 0 :=
      fun v => exists_pow_sum_eq_zero Finset.univ _ (fun i j => by
        rcases eq_or_ne i j with rfl | h
        · exact Commute.refl _
        · exact factorMap_commute h _ _) v fun k _ =>
          exists_factorMap_pow_eq_zero (H := fun _ => vacuumModule hN K) (hD k) v
    refine Eq.trans ?_ (apply_locExp_eq hsum (fun v => ?_) _)
    · rw [locExp_sum_factorMap_tprod hD]
      rfl
    · refine (Submodule.mem_dualAnnihilator _).1 hψ _ ?_
      rw [conformalRelations_eq_tupleRelations]
      refine Submodule.subset_span ⟨f.2, hw f List.mem_cons_self,
        single f.1.1.1 f.1.1.2 f.1.2 (1 : ℂ), v, ?_⟩
      rw [tupleAction_apply]
      rfl

/-- **Matrices of functions with one pole act on the forms killed by the functions with one pole by
numbers**, the powers of one number. -/
theorem exists_forall_apply_seriesOperator [CompactSpace X] [ConnectedSpace X]
    (Q : InsertionData X Unit) {M : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    (hM : ∀ i j, (fun _ => M.1 i j) ∈ Q.expansions) :
    ∃ w : List (SeriesFactor N), seriesMatrix w = M ∧ ∃ χ : ℂ, χ ≠ 0 ∧
      ∀ (K : ℕ) (φ : Module.Dual ℂ (vacuumModule hN K)),
        φ ∘ₗ (PiTensorProduct.subsingletonEquiv (R := ℂ) ()).toLinearMap ∈
          (conformalRelations Q fun _ => vacuumRep hN K).dualAnnihilator →
        ∀ u, φ u = χ ^ K * φ (seriesOperator hN K w u) := by
  obtain ⟨n, P, w, hpt, hco, hw, rfl, hreg⟩ := exists_globalWord Q hM
  choose χ hχ hv using fun i => exists_seriesOperator_eq_pow_smul hN (hreg i)
  refine ⟨_, rfl, ∏ i, χ i, Finset.prod_ne_zero_iff.2 fun i _ => hχ i, fun K φ hφ u => ?_⟩
  let f : Unit ↪ Option (Fin n) := ⟨fun _ => none, fun _ _ _ => rfl⟩
  have hP : pullPoints P f = Q := Subtype.ext (Prod.ext (DFunLike.ext _ _ fun _ => hpt)
    (funext fun _ => hco))
  obtain ⟨e, he⟩ := exists_dualAnnihilator_equiv_insert hN P f (fun _ => vacuumWeight hN K)
    (fun _ _ => rfl) fun k => ⟨(), by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩
  rw [← hP] at hφ
  set ψ := e.symm ⟨_, hφ⟩
  have hψ : ∀ x, φ x = ψ.1 (PiTensorProduct.tprod ℂ fun k : Option (Fin n) =>
      k.elim x fun _ => slHighestVector hN (vacuumWeight hN K)) := fun x => by
    rw [← he ψ (fun _ => x) _ (fun _ => rfl) (by
      rintro (_ | i) hi
      · exact absurd ⟨(), rfl⟩ hi
      · rfl), e.apply_symm_apply]
    exact congrArg φ (PiTensorProduct.subsingletonEquiv_apply_tprod (R := ℂ)
      (s := fun _ : Unit => vacuumModule hN K) () fun _ => x).symm
  rw [hψ u, ← apply_tprod_seriesOperator hN K ψ.2 hw, hψ, ← Finset.prod_pow, ← smul_eq_mul]
  have h := MultilinearMap.map_smul_univ
    (PiTensorProduct.tprod ℂ (s := fun _ : Option (Fin n) => vacuumModule hN K))
    (fun k => k.elim 1 fun i => χ i ^ K) fun k => k.elim
      (seriesOperator hN K (wordAtPoint w none) u) fun _ => slHighestVector hN (vacuumWeight hN K)
  rw [Fintype.prod_option, Option.elim_none, one_mul] at h
  rw [← map_smul]
  refine congrArg ψ.1 (Eq.trans (congrArg _ (funext ?_)) h)
  rintro (_ | i)
  · exact (one_smul ℂ _).symm
  · exact hv i K

end LaszloLoops
