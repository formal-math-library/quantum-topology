/-
Multilinear families of maps between representations, equivariant for the Lie algebra and for the
points.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootExponentials
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Equivariant families of maps

A family of linear maps between two representations of a connected group, multilinear in elements of
the Lie algebra and equivariant for the Lie algebra, is equivariant for the points of the group.

## Main definitions

* `FurtherTheory.KostantSection.IsEquivariantFamily A`: equivariance for the Lie algebra.

## Main results

* `FurtherTheory.KostantSection.IsEquivariantFamily.pointAct_apply`: equivariance for the points.
-/

noncomputable section

universe u

open FDComod HopfAlgebra SatakeCategory TensorProduct WithConv

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A point acts on a tensor product through the actions on the factors. -/
theorem pointAct_tensorObj (M N : FDComod k H) (g : WithConv (H →ₐ[k] k)) (v : M) (w : N) :
    pointAct (tensorObj M N) g (v ⊗ₜ[k] w) = pointAct M g v ⊗ₜ[k] pointAct N g w := by
  change TensorProduct.rid k (M ⊗[k] N) (g.ofConv.toLinearMap.lTensor (M ⊗[k] N)
    (mulTensor k M N H (M.coact v ⊗ₜ[k] N.coact w))) =
      TensorProduct.rid k M (g.ofConv.toLinearMap.lTensor M (M.coact v)) ⊗ₜ[k]
        TensorProduct.rid k N (g.ofConv.toLinearMap.lTensor N (N.coact w))
  generalize M.coact v = s
  generalize N.coact w = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul m a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul n b => simp [smul_smul, TensorProduct.smul_tmul', mul_comm]

variable {V M : FDComod k H}

/-- A multilinear family of linear maps between two representations is equivariant when the Lie
algebra acts on it by the Leibniz rule. -/
def IsEquivariantFamily {n : ℕ}
    (A : MultilinearMap k (fun _ : Fin n ↦ PointDerivation k H) (V →ₗ[k] M)) : Prop :=
  ∀ x y v, M.lieAction y (A x v) =
    ∑ i, A (Function.update x i ⁅y, x i⁆) v + A x (V.lieAction y v)

/-- Along the diagonal an equivariant family commutes with the centraliser. -/
theorem IsEquivariantFamily.apply_lieAction {n : ℕ}
    {A : MultilinearMap k (fun _ : Fin n ↦ PointDerivation k H) (V →ₗ[k] M)}
    (hA : IsEquivariantFamily A) {x y : PointDerivation k H} (hxy : ⁅x, y⁆ = 0) (v : V) :
    A (fun _ ↦ x) (V.lieAction y v) = M.lieAction y (A (fun _ ↦ x) v) := by
  have h (i) : A (Function.update (fun _ ↦ x) i ⁅y, x⁆) v = 0 := by
    rw [← lie_skew, hxy, neg_zero, A.map_update_zero, LinearMap.zero_apply]
  rw [hA, Finset.sum_eq_zero fun i _ ↦ h i, zero_add]

/-- **Equivariance under the points** of a connected group. -/
theorem IsEquivariantFamily.pointAct_apply [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {n : ℕ}
    {A : MultilinearMap k (fun _ : Fin n ↦ PointDerivation k H) (V →ₗ[k] M)}
    (hA : IsEquivariantFamily A) (g : WithConv (H →ₐ[k] k)) (x : Fin n → PointDerivation k H)
    (v : V) : pointAct M g (A x v) =
      A (fun i ↦ lieAdjointRepresentation k H g (x i)) (pointAct V g v) := by
  induction n generalizing V with
  | zero =>
    have h : A x ∈ homSubmodule V M := mem_homSubmodule_of_forall_lieAction fun y v ↦ by
      rw [hA, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rw [Subsingleton.elim (fun i ↦ lieAdjointRepresentation k H g (x i)) x]
    exact (LinearMap.congr_fun (act_comm g.ofConv.toLinearMap (ofHom (A x) h)) v).symm
  | succ n ih =>
    let A' : MultilinearMap k (fun _ : Fin n ↦ PointDerivation k H)
        (tensorObj (adjointComodule k H) V →ₗ[k] M) :=
      (TensorProduct.lift.equiv (RingHom.id k) (PointDerivation k H) V
        M).toLinearMap.compMultilinearMap A.curryRight
    have hA' (x : Fin n → PointDerivation k H) (z : PointDerivation k H) (v : V) :
        A' x (z ⊗ₜ[k] v : PointDerivation k H ⊗[k] V) = A (Fin.snoc x z) v := rfl
    have hlie (y z : PointDerivation k H) (v : V) :
        (tensorObj (adjointComodule k H) V).lieAction y (z ⊗ₜ[k] v : PointDerivation k H ⊗[k] V) =
          (⁅y, z⁆ ⊗ₜ[k] v + z ⊗ₜ[k] V.lieAction y v : PointDerivation k H ⊗[k] V) := by
      rw [lieAction_tensorObj]
      exact congrArg (fun a : PointDerivation k H ↦
        (a ⊗ₜ[k] v + z ⊗ₜ[k] V.lieAction y v : PointDerivation k H ⊗[k] V))
          (lieAction_adjointComodule y z)
    have key (x : Fin n → PointDerivation k H) (y z : PointDerivation k H) (v : V) :
        M.lieAction y (A (Fin.snoc x z) v) =
          ∑ i, A (Fin.snoc (Function.update x i ⁅y, x i⁆) z) v +
            (A (Fin.snoc x ⁅y, z⁆) v + A (Fin.snoc x z) (V.lieAction y v)) := by
      rw [hA, Fin.sum_univ_castSucc, add_assoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Fin.snoc_update]
      rw [Fin.update_snoc_last]
    have heq : IsEquivariantFamily A' := fun x y v ↦ by
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero, Finset.sum_const_zero, add_zero]
      | add v w hv hw =>
        simp only [map_add, hv, hw, Finset.sum_add_distrib]
        abel
      | tmul z v =>
        exact (key x y z v).trans (congrArg (_ + ·) (((A' x).map_add _ _).symm.trans
          (congrArg (A' x) (hlie y z v).symm)))
    have h : pointAct M g (A (Fin.snoc (Fin.init x) (x (Fin.last n))) v) =
        A (Fin.snoc (fun i ↦ lieAdjointRepresentation k H g (Fin.init x i))
          (lieAdjointRepresentation k H g (x (Fin.last n)))) (pointAct V g v) :=
      (ih heq (Fin.init x) (x (Fin.last n) ⊗ₜ[k] v)).trans (congrArg (A' _)
        ((pointAct_tensorObj _ _ g (x (Fin.last n)) v).trans (congrArg (· ⊗ₜ[k] pointAct V g v)
          (convAction_adjointComodule_point g.ofConv _))))
    rw [Fin.snoc_init_self] at h
    refine h.trans (congrArg (A · (pointAct V g v)) ?_)
    exact Fin.snoc_init_self fun i ↦ lieAdjointRepresentation k H g (x i)

end FurtherTheory.KostantSection
