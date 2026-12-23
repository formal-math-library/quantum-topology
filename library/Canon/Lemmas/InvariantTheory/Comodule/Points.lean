/-
Comodules over a smooth commutative Hopf algebra seen at its points.
-/
import Canon.Lemmas.Hopf.SmoothReduced
import Canon.Lemmas.InvariantTheory.Comodule.Residual
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Coactions at points

Over an algebraically closed field the points of a smooth algebra `H` separate the elements of
`M ⊗ H`.  Hence invariance, stability, commutation of coactions, equivariance and compatibility
with brackets may be checked on the maps `RightComodule.reynolds P g` by which the points `g`
act.

## Main results

* `RightComodule.tensor_ext_of_forall_point`: the points separate `M ⊗ H`.
* `RightComodule.mem_invariants_of_forall_point`, `RightComodule.isStable_of_forall_point`,
  `RightComodule.commutes_of_forall_point`, `RightComodule.isEquivariant_of_forall_point`,
  `RightComodule.coact_bracket_of_forall_point`: the criteria.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

section Separation

variable {k H M : Type*} [Field k] [IsAlgClosed k] [CommRing H] [Algebra k H] [Algebra.Smooth k H]
  [AddCommGroup M] [Module k M]

/-- The points separate the elements of a tensor product with a smooth algebra. -/
theorem tensor_ext_of_forall_point {z w : M ⊗[k] H}
    (h : ∀ g : H →ₐ[k] k, TensorProduct.rid k M (g.toLinearMap.lTensor M z) =
      TensorProduct.rid k M (g.toLinearMap.lTensor M w)) : z = w := by
  classical
  let b := Module.Basis.ofVectorSpace k M
  have key : ∀ (g : H →ₐ[k] k) (x : M ⊗[k] H) i,
      b.repr (TensorProduct.rid k M (g.toLinearMap.lTensor M x)) i =
        g (TensorProduct.equivFinsuppOfBasisLeft b x i) := fun g x i ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m a =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
      simp [Finsupp.mapRange_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  refine sub_eq_zero.mp
    (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) fun g ↦ ?_)
  rw [map_sub, ← key, ← key, h, sub_self]

/-- An element whose contractions at the points lie in `N` lies in `N ⊗ H`. -/
theorem mem_range_rTensor_of_forall_point {N : Submodule k M} {z : M ⊗[k] H}
    (h : ∀ g : H →ₐ[k] k, TensorProduct.rid k M (g.toLinearMap.lTensor M z) ∈ N) :
    z ∈ LinearMap.range (N.subtype.rTensor H) := by
  refine ((rTensor_exact H (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective) z).mp ?_
  refine tensor_ext_of_forall_point fun g ↦ ?_
  rw [rid_lTensor_rTensor, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr (h g)]
  simp

end Separation

section Bialgebra

variable {k H M N : Type*} [Field k] [IsAlgClosed k] [CommRing H] [Bialgebra k H]
  [Algebra.Smooth k H] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

omit [IsAlgClosed k] [Algebra.Smooth k H] in
/-- A point fixes the invariants. -/
theorem reynolds_point_of_mem_invariants (P : RightComodule k H M) (g : H →ₐ[k] k) {m : M}
    (hm : m ∈ P.invariants) : P.reynolds g.toLinearMap m = m := by
  rw [reynolds_apply, mem_invariants.mp hm]
  simp

/-- An element fixed by all points is invariant. -/
theorem mem_invariants_of_forall_point {P : RightComodule k H M} {m : M}
    (h : ∀ g : H →ₐ[k] k, P.reynolds g.toLinearMap m = m) : m ∈ P.invariants :=
  mem_invariants.mpr <| tensor_ext_of_forall_point fun g ↦ by
    rw [← reynolds_apply, h]
    simp

/-- A submodule preserved by all points is stable. -/
theorem isStable_of_forall_point {P : RightComodule k H M} {W : Submodule k M}
    (h : ∀ (g : H →ₐ[k] k), ∀ m ∈ W, P.reynolds g.toLinearMap m ∈ W) : P.IsStable W :=
  fun m hm ↦ mem_range_rTensor_of_forall_point fun g ↦ by rw [← reynolds_apply]; exact h g m hm

/-- A map commuting with all points is equivariant. -/
theorem isEquivariant_of_forall_point {P : RightComodule k H M} {Q : RightComodule k H N}
    {f : M →ₗ[k] N}
    (h : ∀ (g : H →ₐ[k] k) m, f (P.reynolds g.toLinearMap m) = Q.reynolds g.toLinearMap (f m)) :
    P.IsEquivariant Q f :=
  LinearMap.ext fun m ↦ tensor_ext_of_forall_point fun g ↦ by
    rw [LinearMap.comp_apply, rid_lTensor_rTensor, LinearMap.comp_apply, ← reynolds_apply,
      ← reynolds_apply, h]

omit [IsAlgClosed k] [Algebra.Smooth k H] in
/-- A point contracted with the diagonal bracket is the bracket of the contractions. -/
theorem rid_lTensor_point_map_lift (g : H →ₐ[k] k) (b : M →ₗ[k] M →ₗ[k] M) (u v : M ⊗[k] H) :
    TensorProduct.rid k M (g.toLinearMap.lTensor M
        (TensorProduct.map (TensorProduct.lift b) (LinearMap.mul' k H)
          (TensorProduct.tensorTensorTensorComm k M H M H (u ⊗ₜ v)))) =
      b (TensorProduct.rid k M (g.toLinearMap.lTensor M u))
        (TensorProduct.rid k M (g.toLinearMap.lTensor M v)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]
  | tmul m a =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul n c => simp [smul_smul, mul_comm (g a)]

/-- A bracket preserved by all points is preserved by the coaction. -/
theorem coact_bracket_of_forall_point {P : RightComodule k H M} {b : M →ₗ[k] M →ₗ[k] M}
    (h : ∀ (g : H →ₐ[k] k) x y, P.reynolds g.toLinearMap (b x y) =
      b (P.reynolds g.toLinearMap x) (P.reynolds g.toLinearMap y)) (x y : M) :
    P.coact (b x y) = TensorProduct.map (TensorProduct.lift b) (LinearMap.mul' k H)
      (TensorProduct.tensorTensorTensorComm k M H M H (P.coact x ⊗ₜ P.coact y)) :=
  tensor_ext_of_forall_point fun g ↦ by
    rw [← reynolds_apply, h, rid_lTensor_point_map_lift, reynolds_apply, reynolds_apply]

variable {H' : Type*} [CommRing H'] [Bialgebra k H'] [Algebra.Smooth k H']

/-- Coactions whose points commute commute. -/
theorem commutes_of_forall_point {P : RightComodule k H M} {Q : RightComodule k H' M}
    (h : ∀ (g : H →ₐ[k] k) (g' : H' →ₐ[k] k) m,
      P.reynolds g.toLinearMap (Q.reynolds g'.toLinearMap m) =
        Q.reynolds g'.toLinearMap (P.reynolds g.toLinearMap m)) : P.Commutes Q := by
  intro m
  refine tensor_ext_of_forall_point fun g' ↦ tensor_ext_of_forall_point fun g ↦ ?_
  have hcomm : ∀ z : (M ⊗[k] H') ⊗[k] H,
      TensorProduct.rid k (M ⊗[k] H) (g'.toLinearMap.lTensor (M ⊗[k] H)
          (TensorProduct.rightComm k M H' H z)) =
        ((TensorProduct.rid k M).toLinearMap ∘ₗ g'.toLinearMap.lTensor M).rTensor H z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u a =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul n c => simp [smul_tmul']
  rw [rid_lTensor_rTensor, hcomm, ← LinearMap.rTensor_comp_apply, rid_lTensor_rTensor,
    ← reynolds_apply, ← reynolds_apply, h, reynolds_apply P, reynolds_apply Q]
  rfl

end Bialgebra

namespace IsAlgebraCoaction

variable {k H A B : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] {P : RightComodule k H A} {Q : RightComodule k H B}

/-- A point acts by an algebra automorphism, here as an algebra map. -/
def point (hP : P.IsAlgebraCoaction) (g : H →ₐ[k] k) : A →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id k A) g).comp hP.algHom)

/-- The algebra map of a point is its action. -/
@[simp]
theorem point_apply (hP : P.IsAlgebraCoaction) (g : H →ₐ[k] k) (a : A) :
    hP.point g a = P.reynolds g.toLinearMap a := by
  simp only [point, AlgHom.comp_apply, algHom_apply, reynolds_apply, AlgEquiv.coe_toAlgHom]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m c => simp

/-- A point acts on a product. -/
theorem reynolds_point_mul (hP : P.IsAlgebraCoaction) (g : H →ₐ[k] k) (a b : A) :
    P.reynolds g.toLinearMap (a * b) =
      P.reynolds g.toLinearMap a * P.reynolds g.toLinearMap b := by
  simp only [← hP.point_apply, map_mul]

/-- A point acts diagonally on a tensor product. -/
theorem point_tensor (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) (g : H →ₐ[k] k) :
    (hP.isAlgebraCoaction_tensor hQ).point g =
      Algebra.TensorProduct.map (hP.point g) (hQ.point g) := by
  refine Algebra.TensorProduct.ext' fun a b ↦ ?_
  rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul]
  congr 1
  · rw [point_apply, Algebra.TensorProduct.map_tmul, map_one, point_apply]
    exact ((hP.isEquivariant_includeLeft hQ).reynolds_apply _ a).symm
  · rw [point_apply, Algebra.TensorProduct.map_tmul, map_one, point_apply]
    exact ((hP.isEquivariant_includeRight hQ).reynolds_apply _ b).symm

/-- An ideal spanned by a set that all points map into it is stable. -/
theorem isStable_span_of_forall_point [IsAlgClosed k] [Algebra.Smooth k H]
    (hP : P.IsAlgebraCoaction) {s : Set A}
    (h : ∀ (g : H →ₐ[k] k), ∀ x ∈ s, P.reynolds g.toLinearMap x ∈ Ideal.span s) :
    P.IsStable ((Ideal.span s).restrictScalars k) :=
  isStable_of_forall_point fun g m hm ↦ by
    have : Ideal.span s ≤ (Ideal.span s).comap (hP.point g) :=
      Ideal.span_le.mpr fun x hx ↦ by simpa using h g x hx
    simpa using this hm

end IsAlgebraCoaction

end RightComodule
