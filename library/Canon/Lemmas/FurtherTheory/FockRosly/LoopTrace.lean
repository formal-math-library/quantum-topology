/-
Traces of the holonomy of a loop in the graph algebra.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleExchange
import Canon.Lemmas.FurtherTheory.FockRosly.PathEntries

/-!
# Traces of the holonomy of a loop

For a loop of a ciliated graph that leaves its vertex before it arrives there, the quantum group of
the gauge group fixes the trace of the holonomy in each representation. The traces of one loop
multiply like the characters of the representations.

## Main results

* `Combinatorics.CiliatedGraph.op_sum_holonomyEntry`: the trace is invariant.
* `Combinatorics.CiliatedGraph.sum_holonomyEntry_mul`: the product of the traces in `W` and `W'` is
  the trace in `W ⊗ W'`.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep DefectTQFT.FockRosly FurtherTheory FurtherTheory.FockRosly FurtherNotions

noncomputable section

namespace FurtherTheory.FockRosly

/-- A factor that passes the second slot of a pair trivially passes it on every pair. -/
theorem onSecond_eq_self {R C D A : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [AddCommGroup A] [Module R A] {k : Module.End R (D ⊗[R] A)}
    {a : A} (h : ∀ d, k (d ⊗ₜ a) = d ⊗ₜ a) (z : C ⊗[R] D) :
    onSecond k (z ⊗ₜ[R] a) = z ⊗ₜ[R] a := by
  induction z using TensorProduct.induction_on with
  | zero => rw [zero_tmul, map_zero]
  | add x y hx hy => rw [add_tmul, map_add, hx, hy]
  | tmul c d => exact congrArg (fun y => (TensorProduct.assoc R C D A).symm (c ⊗ₜ[R] y)) (h d)

/-- A linear map at a product of two sums. -/
theorem map_sum_tmul_sum {R M N A I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommMonoid A] [Module R A] [Fintype I] [Fintype J]
    (Q : M ⊗[R] N →ₗ[R] A) (x : I → M) (y : J → N) :
    Q ((∑ i, x i) ⊗ₜ ∑ j, y j) = ∑ p : I × J, Q (x p.1 ⊗ₜ y p.2) := by
  rw [Fintype.sum_prod_type, TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.tmul_sum, map_sum]

/-- What the quantum groups of the factors send to zero, that of the power sends to zero. -/
theorem powerOp_apply_eq_zero {V 𝔥 ι A : Type*} [Finite V] [AddCommMonoid A] [Module ℂ⟦X⟧ A]
    {op : V → 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A} {a : A} (h : ∀ u g, op u g a = 0)
    (g : (V → 𝔥) ⊕ V × ι ⊕ V × ι) : powerOp op g a = 0 := by
  have := Fintype.ofFinite V
  obtain x | p | p := g
  · refine (congrArg (fun P : Module.End ℂ⟦X⟧ A => P a) (finsum_eq_sum_of_fintype _)).trans ?_
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun v _ => h v _
  · exact h _ _
  · exact h _ _

end FurtherTheory.FockRosly

namespace Combinatorics.CiliatedGraph

attribute [local instance] rMatrixBraided

variable {V H : Type*} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {W W' : HadicWeightRep Λ B α} {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The trace of the holonomy of an edge is its entry at the coevaluation. -/
theorem sum_holonomyEntry (hS : Γ.IsOrientation S) (e : S) (b : Module.Basis I ℂ⟦X⟧ W.M) :
    ∑ i, Γ.holonomyEntry hS e W (b.coord i) (b i) =
      RelationAlgebra.mk Γ S (freeEntry S e W (edgePair false W (HadicRep.coev W))) := by
  let L := (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W ∘ₗ edgePair false W
  exact (map_sum L (fun i => b i ⊗ₜ b.coord i) Finset.univ).symm.trans
    (congrArg L (coev_eq_sum b)).symm

/-- The generators of the quantum group send the coevaluation on the two legs of a loop to zero. -/
theorem entryMatrix_coev {e : H} (he : Γ.Before e (Γ.flip e)) (u : V) (g : 𝔥 ⊕ ι ⊕ ι) :
    entryMatrix Γ u e W g 0 1 (edgePair false W (HadicRep.coev W)) = 0 := by
  have hv : Γ.vert (Γ.flip e) = Γ.vert e := he.1.symm
  by_cases hu : Γ.vert e = u
  · have hl : endsAt Γ u e = [false, true] := by simp [endsAt, endOrder, edgeEnd, he, hv, hu]
    refine (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).injective ?_
    rw [entryMatrix, hl, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
      map_zero]
    refine (LinearMap.congr_fun (intertwines_comm W (dual W) g 0 1) _).trans ?_
    rw [generatorMatrix_zero_one]
    exact (congrArg (generatorOp (W ⊗ dual W) g) (TensorProduct.comm_comm _ _ _ _)).trans
      (HadicRep.generatorOp_coev W g)
  · have hl : endsAt Γ u e = [] := by
      unfold endsAt endOrder
      split_ifs <;> simp [edgeEnd, hv, hu]
    rw [entryMatrix, hl, List.map_nil, List.prod_nil, Matrix.one_apply_ne (by decide),
      LinearMap.zero_apply]

open Classical in
/-- **The trace of the holonomy of a loop is invariant**: for a loop that leaves first, the
generators of the quantum group of the gauge group send it to zero. -/
theorem op_sum_holonomyEntry (hS : Γ.IsOrientation S) {e : S} (he : Γ.Before e.1 (Γ.flip e.1))
    (b : Module.Basis I ℂ⟦X⟧ W.M) (g : (V → 𝔥) ⊕ V × ι ⊕ V × ι) :
    (graphAlgebra Γ hS Λ B α).op g (∑ i, Γ.holonomyEntry hS e W (b.coord i) (b i)) = 0 := by
  refine powerOp_apply_eq_zero (op := fun u g => corner (gaugeMatrix hS u g)) (fun u g => ?_) g
  refine (congrArg (corner (gaugeMatrix hS u g)) (sum_holonomyEntry hS e b)).trans ?_
  refine (congrFun₂ (gaugeMatrix_entry hS u g e _) 0 1).trans ?_
  refine (congrArg (fun z => RelationAlgebra.mk Γ S (freeEntry S e W z))
    (entryMatrix_coev he u g)).trans ?_
  rw [map_zero, map_zero]

/-- **Traces multiply like characters**: for a loop that leaves first, the product of the traces of
the holonomy in `W` and in `W'` is its trace in `W ⊗ W'`. -/
theorem sum_holonomyEntry_mul (hS : Γ.IsOrientation S) {e : S} (he : Γ.Before e.1 (Γ.flip e.1))
    (b : Module.Basis I ℂ⟦X⟧ W.M) (c : Module.Basis J ℂ⟦X⟧ W'.M)
    (d : Module.Basis K ℂ⟦X⟧ (W ⊗ W').M) :
    (∑ i, Γ.holonomyEntry hS e W (b.coord i) (b i)) *
        ∑ j, Γ.holonomyEntry hS e W' (c.coord j) (c j) =
      ∑ k, Γ.holonomyEntry hS e (W ⊗ W') (d.coord k) (d k) := by
  have h₁ : onSecond (crossingOp (W' ⊗ dual W') (dual W))
      (HadicRep.coev W ⊗ₜ[ℂ⟦X⟧] HadicRep.coev W') = HadicRep.coev W ⊗ₜ[ℂ⟦X⟧] HadicRep.coev W' :=
    onSecond_eq_self (crossingOp_coev W' (dual W)) _
  let P : (W.M ⊗[ℂ⟦X⟧] (dual W).M) ⊗[ℂ⟦X⟧] (W'.M ⊗[ℂ⟦X⟧] (dual W').M) →ₗ[ℂ⟦X⟧] _ :=
    TensorProduct.map (edgePair false W) (edgePair false W')
  have h₂ : Γ.reorder e e W W' (P (HadicRep.coev W ⊗ₜ HadicRep.coev W')) =
      P (HadicRep.coev W ⊗ₜ HadicRep.coev W') :=
    (LinearMap.congr_fun (reorder_leaving he W W') _).trans (congrArg P h₁)
  have h₃ (p : I × J) : dualDistrib ℂ⟦X⟧ W.M W'.M (b.coord p.1 ⊗ₜ c.coord p.2) =
      (b.tensorProduct c).coord p :=
    TensorProduct.ext' fun v w => (mul_comm _ _).trans
      (Module.Basis.tensorProduct_repr_tmul_apply b c v w p.1 p.2).symm
  let L : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α :=
    (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeProduct S e e W W'
  calc _ = L (P (HadicRep.coev W ⊗ₜ HadicRep.coev W')) := by
        rw [sum_holonomyEntry, sum_holonomyEntry]
        exact (map_mul (RelationAlgebra.mk Γ S) _ _).symm
    _ = (L ∘ₗ Γ.reorder e e W W' ∘ₗ P) (HadicRep.coev W ⊗ₜ HadicRep.coev W') :=
        (congrArg L h₂).symm
    _ = ∑ p : I × J, (L ∘ₗ Γ.reorder e e W W' ∘ₗ P)
          ((b p.1 ⊗ₜ b.coord p.1) ⊗ₜ (c p.2 ⊗ₜ c.coord p.2)) :=
        (congrArg₂ (fun x y => (L ∘ₗ Γ.reorder e e W W' ∘ₗ P) (x ⊗ₜ y)) (coev_eq_sum b)
          (coev_eq_sum c)).trans (map_sum_tmul_sum _ _ _)
    _ = ∑ p, Γ.holonomyEntry hS e (W ⊗ W') ((b.tensorProduct c).coord p)
          (b.tensorProduct c p) :=
        Finset.sum_congr rfl fun p _ => (mk_freeProduct_self e W W' _ _ _ _).trans <| by
          rw [h₃, ← Module.Basis.tensorProduct_apply]
          rfl
    _ = _ := (sum_holonomyEntry hS e _).trans (sum_holonomyEntry hS e d).symm

end Combinatorics.CiliatedGraph
