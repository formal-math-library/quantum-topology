import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CentralQuotient
import Canon.Lemmas.SatakeTheory.Existence.Spinor.InvariantForm

/-!
# The centre of the Lie algebra of a reductive group and its dual

In the coordinates of a basis of the Lie algebra of a connected reductive group a basis of the
centre has a dual basis of functionals that are invariant under the adjoint action.

## Main results

* `HopfAlgebra.IsReductive.exists_centralFrame`: the two bases.
-/

open TensorProduct Module WithConv

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The adjoint action is trivial on the centre. -/
theorem PointDerivation.adjoint_of_mem_center {ξ : PointDerivation k H}
    (hξ : ξ ∈ LieAlgebra.center k (PointDerivation k H)) (g : H →ₐ[k] k) :
    PointDerivation.adjoint g ξ = ξ := by
  refine PointDerivation.ext fun f ↦ congrArg (fun φ ↦ φ.ofConv f)
    ((PointDerivation.toConv_toForm_adjoint g ξ).trans ?_)
  rw [← SatakeTheory.CoarseFunctor.convMul_comm hξ, mul_assoc, toConv_toLinearMap_mul,
    toConv_pointInv, mul_inv_cancel]
  exact mul_one _

/-- **The centre and its dual.** The invariant functionals on the Lie algebra of a connected
reductive group are dual to the centre. -/
theorem IsReductive.exists_centralFrame (hH : IsReductive k H) {n : ℕ} {d : Fin n → Fin n → H}
    {b : Basis (Fin n) k (PointDerivation k H)}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) :
    ∃ v ζ : Fin (finrank k (LieAlgebra.center k (PointDerivation k H))) → Fin n → k,
      (∀ p j, ∑ i, v p i • d i j = algebraMap k H (v p j)) ∧
      (∀ p i, ∑ j, ζ p j • d i j = algebraMap k H (ζ p i)) ∧
      ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0 := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  let z := (LieAlgebra.center k (PointDerivation k H)).toSubmodule
  let g' := (LieAlgebra.derivedSeries k (PointDerivation k H) 1).toSubmodule
  have hc : IsCompl z g' := LieSubmodule.isCompl_toSubmodule.2
    (LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center)
  let e := finBasis k z
  let p := z.projectionOnto g' hc
  have hd (g : H →ₐ[k] k) (j : Fin n) : PointDerivation.adjoint g (b j) = ∑ i, g (d i j) • b i := by
    refine (convAction_adjointComodule_point g (b j)).symm.trans ?_
    refine ((adjointComodule k H).toRightComodule.convAction_apply _ _).trans ?_
    change TensorProduct.rid k _ (g.toLinearMap.lTensor _ (adjointCoact k H (b j))) = _
    simp [hb]
  have hp (g : H →ₐ[k] k) (x : PointDerivation k H) : p (PointDerivation.adjoint g x) = p x := by
    let f : PointDerivation k H →ₗ⁅k⁆ PointDerivation k H :=
      { PointDerivation.adjoint g with map_lie' := PointDerivation.adjoint_bracket g _ _ }
    obtain ⟨c, hc', y, hy, rfl⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have hy' : PointDerivation.adjoint g y ∈ g' :=
      LieIdeal.derivedSeries_map_le (f := f) 1 (LieIdeal.mem_map hy)
    rw [map_add, PointDerivation.adjoint_of_mem_center hc', map_add, map_add,
      Submodule.projectionOnto_apply_right _ ⟨y, hy⟩,
      Submodule.projectionOnto_apply_right _ ⟨_, hy'⟩]
  refine ⟨fun q i ↦ e.repr (p (b i)) q, fun q i ↦ b.repr (e q) i, fun q j ↦ ?_, fun q i ↦ ?_,
    fun q r ↦ ?_⟩
  · refine sub_eq_zero.1 (MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun g => ?_)
    have h := congrArg (fun x ↦ e.repr x q) (hp g (b j))
    simp only [hd, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply] at h
    simp only [map_sub, map_sum, map_smul, AlgHom.commutes, ← h, smul_eq_mul]
    simp [mul_comm]
  · refine sub_eq_zero.1 (MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun g => ?_)
    have h := congrArg (fun x ↦ b.repr x i) (PointDerivation.adjoint_of_mem_center (e q).2 g)
    conv at h => lhs; rw [← b.sum_repr (e q : PointDerivation k H)]
    simp only [map_sum, map_smul, hd, Finset.smul_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, b.repr_self, Finsupp.single_apply] at h
    simp only [map_sub, map_sum, map_smul, AlgHom.commutes, ← h]
    simp
  · have h := congrArg (fun x ↦ e.repr x q) (Submodule.projectionOnto_apply_left hc (e r))
    conv at h => lhs; rw [← b.sum_repr (e r : PointDerivation k H)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      e.repr_self, Finsupp.single_apply] at h
    refine (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans (h.trans ?_)
    simp only [eq_comm (a := r)]

end HopfAlgebra
