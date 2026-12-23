import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.LanglandsSatake.AdjointRealisation
import Canon.Lemmas.LanglandsStatement.Satake.CellChart

/-!
# The adjoint place tells apart translations with different signs on a root

In a weight basis of the adjoint place every root is a weight, so the windows of `t^μ` and `t^y`
there are spanned by different sets of slots when `y` is negative on a root on which `μ` is not.

## Main results

* `LanglandsSatake.exists_basis_forall_lie`: weight bases of the adjoint place.
* `LanglandsSatake.exists_weight_eq_of_mem_roots`: every root is a weight of the adjoint place.
* `LanglandsSatake.window_loopPoint_ne_of_adjoint`: the windows differ.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped Matrix

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {ρ : MatrixRealisation k H} {j : Fin ρ.count}
  (hj : ρ.IsAdjointRepresentation j)

include hj in
/-- A weight basis of the adjoint place is a basis of `Lie G` of eigenvectors of the torus. -/
theorem exists_basis_forall_lie (F : FDComod.WeightFrame P.torus (ρ.coeff j)) :
    ∃ e : Module.Basis (Fin (ρ.size j)) k (PointDerivation k H),
      ∀ a (l : X →+ k), ⁅torusLie P.torus l, e a⁆ = l (F.weight a) • e a := by
  classical
  have := ρ.finiteType
  obtain ⟨b, hb⟩ := exists_basis_adjoint_eq_sum hj
  let v : Fin (ρ.size j) → PointDerivation k H := fun a => ∑ q, F.basis q a • b q
  let L₀ : (Fin (ρ.size j) → k) ≃ₗ[k] (Fin (ρ.size j) → k) :=
    LinearEquiv.ofLinearMap F.inv.mulVecLin F.basis.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, F.inv_mul, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, F.mul_inv, Matrix.mulVecLin_one])
  let L : PointDerivation k H ≃ₗ[k] (Fin (ρ.size j) → k) := b.equivFun.trans L₀
  let e : Module.Basis (Fin (ρ.size j)) k (PointDerivation k H) :=
    Module.Basis.ofEquivFun L
  have he : ∀ a, e a = v a := fun a => by
    refine (Module.Basis.coe_ofEquivFun L ▸ rfl : e a = L.symm (Pi.single a 1)).trans ?_
    simp [L, L₀, v, Module.Basis.equivFun_symm_apply]
  refine ⟨e, fun a l => ?_⟩
  refine (P.mem_weightSpace_iff_forall_lie.1 ?_) l
  refine P.mem_weightSpace.2 fun s => ?_
  rw [he]
  let M : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k :=
    Matrix.of fun a i => P.torusPoint s (ρ.coeff j a i)
  have hdiag : F.inv * M * F.basis =
      Matrix.diagonal fun q => s (Multiplicative.ofAdd (F.weight q)) := by
    ext p q
    have e := congrArg (AddMonoidAlgebra.lift k k X s) (F.torus_apply p q)
    rw [apply_ite (AddMonoidAlgebra.lift k k X s), AddMonoidAlgebra.lift_single, one_smul,
      map_zero] at e
    simp only [map_sum, map_smul, smul_eq_mul] at e
    rw [Matrix.diagonal_apply, ← e, Matrix.mul_apply]
    simp only [Matrix.mul_apply, M, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [BorelTorus.torusPoint, AlgHom.comp_apply]
      exact mul_right_comm _ _ _
  have hM : M * F.basis = F.basis * Matrix.diagonal fun q =>
      s (Multiplicative.ofAdd (F.weight q)) := by
    rw [← hdiag, Matrix.mul_assoc F.inv, ← Matrix.mul_assoc, F.mul_inv, Matrix.one_mul]
  simp only [v, map_sum, map_smul, hb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := congrFun (congrFun hM p) a
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at h
  rw [mul_comm (s _), ← h]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

include hj in
/-- Every root is a weight of the adjoint place. -/
theorem exists_weight_eq_of_mem_roots (F : FDComod.WeightFrame P.torus (ρ.coeff j)) {α : X}
    (hα : α ∈ P.roots) : ∃ a, F.weight a = α := by
  classical
  have := ρ.finiteType
  obtain ⟨b, hb⟩ := exists_basis_forall_lie hj F
  obtain ⟨ξ, hξ, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨a, ha⟩ : ∃ a, b.repr ξ a ≠ 0 := by
    by_contra! h
    exact hξ0 (b.repr.injective (Finsupp.ext fun a => by simp [h a]))
  refine ⟨a, by_contra fun hne => ?_⟩
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hne
  refine hl (mul_right_cancel₀ ha ?_)
  have h := congrArg (b.repr · a) (P.mem_weightSpace_iff_forall_lie.1 hξ l)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  rw [← h]
  conv_rhs => rw [← b.sum_repr ξ]
  simp only [lie_sum, lie_smul, hb, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact mul_comm _ _

include hj in
/-- **At the adjoint place the windows of `t^μ` and `t^y` differ** when `y` is negative on a root
on which `μ` is not. -/
theorem window_loopPoint_ne_of_adjoint {N : ℕ} {μ y : X →+ ℤ} {α : X} (hα : α ∈ P.roots)
    (hμα : 0 ≤ μ α) (hyα : y α < 0) (hμ : ρ.IsBounded N (P.loopPoint μ))
    (hy : ρ.IsBounded N (P.loopPoint y)) :
    ρ.window N (P.loopPoint μ) j ≠ ρ.window N (P.loopPoint y) j := by
  classical
  let F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i) := fun i =>
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  obtain ⟨a, ha⟩ := exists_weight_eq_of_mem_roots hj (F j) hα
  have hbd := (weight_bounds F y hy j a).1
  rw [ha] at hbd
  let p : ρ.Slots j N := ⟨a, ⟨(y α + N).toNat, by omega⟩⟩
  have hp : InLatticeSlot y (F j).weight N p := by
    simp only [InLatticeSlot, p, ha]
    omega
  have hp' : p ∉ Set.range (cellColumns F μ N j) := by
    refine (not_mem_range_cellColumns_iff F μ N).2 fun h => ?_
    simp only [InLatticeSlot, p, ha] at h
    omega
  intro h
  rw [window_loopPoint_eq F μ hμ j, window_loopPoint_eq F y hy j] at h
  have hli : LinearIndependent k (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 (cellFrame F N j).isUnit
  refine hli.notMem_span_image (s := Set.range (cellColumns F μ N j)) hp' ?_
  rw [← Set.range_comp]
  exact (le_of_eq h.symm : _ ≤ _) (Submodule.subset_span
    ⟨Fintype.equivFin (LatticeSlot F y N j) ⟨p, hp⟩, by
      ext q
      change (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)
          ((Fintype.equivFin (LatticeSlot F y N j)).symm
            (Fintype.equivFin (LatticeSlot F y N j) ⟨p, hp⟩)).1 q = _
      rw [Equiv.symm_apply_apply]
      rfl⟩)

end LanglandsSatake

end
