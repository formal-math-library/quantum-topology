/-
Values of sections of associated bundles at a point of a torsor.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.Comodule.RForm
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.GenericTorsor
import Mathlib.Algebra.Lie.BaseChange

/-!
# Values of sections of associated bundles

At a point of a torsor over a field the sections of the bundle of a representation have values in
it, and a section is known by its value. The adjoint bundle acts on the bundle of a representation
by the opposite of the action of the Lie algebra.

## Main definitions

* `HopfAlgebra.AffineTorsor.rowValue`: the values.
* `HopfAlgebra.AffineTorsor.lieValue`: the values of sections of the adjoint bundle.

## Main results

* `HopfAlgebra.AffineTorsor.rowValue_adjointAction`: the action.
* `HopfAlgebra.AffineTorsor.lieValue_adjointAction`: brackets.
-/

noncomputable section

open Module TensorProduct

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n d : ℕ} {F : Type u} [Field F]
  [Algebra k F] (Q : AffineTorsor k H F) (p : Q.A →ₐ[F] F)

/-- A section of an associated bundle is known by its value at a point of the torsor. -/
theorem bijective_comp {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) :
    Function.Bijective (p.toLinearMap.compLeft (Fin n) ∘ₗ (Q.rows c).subtype) := by
  have : Module.Finite F (Q.rows c) := Q.isTorsor.finite_equivariantRows hc
  have h1 : Function.Surjective (p.toLinearMap.compLeft (Fin n) ∘ₗ (Q.rows c).subtype) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← Q.span_range_comp hc (p : Q.A →+* F),
      Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Q.finrank_rows hc).trans (finrank_fin_fun F).symm)).2 h1, h1⟩

variable {M : FDComod.{u, u} k H} (m : Basis (Fin n) k M)

/-- The values of sections of the bundle of a representation. -/
def rowValue : Q.rows (fun i l ↦ antipode k (FDComod.coeff M m l i)) ≃ₗ[F] F ⊗[k] M :=
  LinearEquiv.ofBijective _ (Q.bijective_comp p
    (FDComod.isComatrix_coeff M m).transpose_antipode) ≪≫ₗ
    (Algebra.TensorProduct.basis F m).equivFun.symm

theorem rowValue_apply (v : Q.rows fun i l ↦ antipode k (FDComod.coeff M m l i)) :
    Q.rowValue p m v = ∑ j, p ((v : Fin n → Q) j) ⊗ₜ[k] m j := by
  rw [rowValue, LinearEquiv.trans_apply, Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

variable [Algebra.FiniteType k H] (b : Basis (Fin d) k (PointDerivation k H))

/-- The values of sections of the adjoint bundle in the Lie algebra. -/
def lieValue : Q.rows (adjointCoeff b) ≃ₗ[F] F ⊗[k] PointDerivation k H :=
  Q.rowValue p (M := adjointComodule k H) b

theorem lieValue_apply (v : Q.rows (adjointCoeff b)) :
    Q.lieValue p b v = ∑ j, p ((v : Fin d → Q) j) ⊗ₜ[k] b j :=
  Q.rowValue_apply p (M := adjointComodule k H) b v

/-- **The adjoint bundle acts by the opposite of the action of the Lie algebra.** -/
theorem rowValue_adjointAction {f : F ⊗[k] PointDerivation k H →ₗ[F] Module.End F (F ⊗[k] M)}
    (hf : ∀ x, f (1 ⊗ₜ x) = (M.lieAction x).baseChange F) (a : Q.rows (adjointCoeff b))
    (v : Q.rows fun i l ↦ antipode k (FDComod.coeff M m l i)) :
    Q.rowValue p m (Q.adjointAction b (FDComod.isComatrix_coeff M m).transpose_antipode a v) =
      -f (Q.lieValue p b a) (Q.rowValue p m v) := by
  have hf' (r s : F) (x : PointDerivation k H) (y : M) :
      f (r ⊗ₜ x) (s ⊗ₜ y) = (r * s) ⊗ₜ[k] M.lieAction x y := by
    have h : r ⊗ₜ[k] x = r • (1 : F) ⊗ₜ[k] x := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, hf, LinearMap.smul_apply, LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
  have hact (l i) : M.lieAction (b l) (m i) =
      ∑ j, PointDerivation.toForm k H (b l) (FDComod.coeff M m j i) • m j :=
    FDComod.act_basis (PointDerivation.toForm k H (b l)) M m i
  have hp (j) : p ((Q.adjointAction b (FDComod.isComatrix_coeff M m).transpose_antipode a v :
      Fin n → Q) j) = -∑ i, ∑ l, PointDerivation.toForm k H (b l) (FDComod.coeff M m j i) •
        (p ((a : Fin d → Q) l) * p ((v : Fin n → Q) i)) := by
    refine (congrArg p (Q.adjointAction_apply b _ a v j)).trans ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [p.map_smul_of_tower, map_mul, ← neg_smul]
    exact congrArg (· • _) (PointDerivation.toForm_antipode (b l) _)
  simp only [rowValue_apply, lieValue_apply, hp, map_sum, LinearMap.sum_apply, hf', hact, neg_tmul,
    Finset.sum_neg_distrib, tmul_sum, sum_tmul, ← smul_tmul', tmul_smul]
  exact congrArg Neg.neg (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm))

/-- **The adjoint bundle acts on itself by the opposite of the bracket.** -/
theorem lieValue_adjointAction (a v : Q.rows (adjointCoeff b)) :
    Q.lieValue p b (Q.adjointAction b
      (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode a v) =
        -⁅Q.lieValue p b a, Q.lieValue p b v⁆ :=
  let f : F ⊗[k] PointDerivation k H →ₗ[F] Module.End F (F ⊗[k] adjointComodule k H) :=
    (LieAlgebra.ad F (F ⊗[k] PointDerivation k H)).toLinearMap
  have hf (x) : f (1 ⊗ₜ x) = ((adjointComodule k H).lieAction x).baseChange F := by
    refine TensorProduct.AlgebraTensorModule.ext fun r (y : PointDerivation k H) ↦ ?_
    exact (LieAlgebra.ExtendScalars.bracket_tmul k F _ _ 1 r x y).trans
      (congrArg₂ (· ⊗ₜ[k] ·) (one_mul r) (lieAction_adjointComodule x y).symm)
  Q.rowValue_adjointAction p (M := adjointComodule k H) b b hf a v

end HopfAlgebra.AffineTorsor

end
