import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.QuantumMatrix.DetCentral
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The quantum determinant of the quantum matrix bialgebra

The quantum determinant of the FRT bialgebra of type `A` is central and group-like, so that the
two-sided ideal of the relation `D = 1` is a coideal, and the generators of `O_q(SL_n)` are the
images of those of the FRT bialgebra under a map of bialgebras.

## Main results

* `FurtherTheorems.QuantumMatrixGroups.isCoideal_span_sub_one`: the two-sided ideal of `g - 1` is a
  coideal for a group-like `g`.
* `FurtherTheorems.QuantumMatrixGroups.isGroupLikeElem_qdet_gen`,
  `FurtherTheorems.QuantumMatrixGroups.qdet_gen_mem_center`.
* `FurtherTheorems.QuantumMatrixGroups.exists_bialgHom_oqSL`: the map to `O_q(SL_n)`.
-/

open ClassicalSeries QuantumGroup Bialgebra.FRT
open scoped TensorProduct

universe u v

namespace FurtherTheorems.QuantumMatrixGroups

/-- For a group-like element `g` of a bialgebra the two-sided ideal of `g - 1` is a coideal. -/
theorem isCoideal_span_sub_one {k : Type u} [CommRing k] {B : Type v} [Ring B] [Bialgebra k B]
    {g : B} (hg : IsGroupLikeElem k g) :
    ((TwoSidedIdeal.span {g - 1}).asIdeal.restrictScalars k).IsCoideal := by
  let I := (TwoSidedIdeal.span {g - 1}).asIdeal
  let F := (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I)).comp
    (Bialgebra.comulAlgHom k B)
  have hg1 : Ideal.Quotient.mkₐ k I g = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mkₐ k I), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.subset_span rfl)
  have hF : F g = 1 := by
    change Algebra.TensorProduct.map _ _ (Coalgebra.comul g) = 1
    rw [hg.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul, hg1]
    rfl
  constructor
  · intro x hx
    have h : TwoSidedIdeal.span {g - 1} ≤ TwoSidedIdeal.ker (Bialgebra.counitAlgHom k B) :=
      TwoSidedIdeal.span_le.2 (by
        rintro _ rfl
        exact (TwoSidedIdeal.mem_ker _).2 (by simp [hg.counit_eq_one]))
    exact (TwoSidedIdeal.mem_ker (Bialgebra.counitAlgHom k B)).1 (h hx)
  · intro x hx
    have h : TwoSidedIdeal.span {g - 1} ≤ TwoSidedIdeal.ker F := TwoSidedIdeal.span_le.2 (by
      rintro _ rfl
      exact (TwoSidedIdeal.mem_ker _).2 (by rw [map_sub, hF, map_one, sub_self]))
    exact (TwoSidedIdeal.mem_ker F).1 (h hx)

variable {k : Type u} [Field k] {n : ℕ} {t : kˣ}

/-- The generators of the FRT bialgebra of type `A` are a quantum matrix. -/
theorem isQMatrix_gen : IsQMatrix t⁻¹ fun i j : Fin (ClassicalSeries.A.dim n) =>
    FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j :=
  (isRTT_iff_isQMatrix (rMatrix_A_apply (n := n) t) _).1 (FRTBialgebra.isRTT_gen _)

/-- The quantum determinant of the generators is group-like. -/
theorem isGroupLikeElem_qdet_gen : IsGroupLikeElem k
    (qdet t⁻¹ fun i j : Fin (ClassicalSeries.A.dim n) =>
      FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) where
  counit_eq_one := by
    refine (map_qdet (R := k)
      (Bialgebra.counitAlgHom k (FRTBialgebra (ClassicalSeries.A.rMatrix n t))) t⁻¹ _).trans ?_
    simp only [Bialgebra.counitAlgHom_apply, FRTBialgebra.counit_gen]
    rw [qdet_diagonal t⁻¹ fun _ => (1 : k)]
    simp
  comul_eq_tmul_self := by
    refine (map_qdet (R := k)
      (Bialgebra.comulAlgHom k (FRTBialgebra (ClassicalSeries.A.rMatrix n t))) t⁻¹ _).trans ?_
    simp only [Bialgebra.comulAlgHom_apply, FRTBialgebra.comul_gen]
    exact isQMatrix_gen.qdet_tmul _

/-- The quantum determinant of the generators is central. -/
theorem qdet_gen_mem_center : (qdet t⁻¹ fun i j : Fin (ClassicalSeries.A.dim n) =>
    FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) ∈
      Subalgebra.center k (FRTBialgebra (ClassicalSeries.A.rMatrix n t)) := by
  have h : (⊤ : Subalgebra k (FRTBialgebra (ClassicalSeries.A.rMatrix n t))) ≤
      Subalgebra.centralizer k {qdet t⁻¹ fun i j : Fin (ClassicalSeries.A.dim n) =>
        FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j} := by
    rw [← FRTBialgebra.adjoin_range_gen, Algebra.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact isQMatrix_gen.qdet_commute p.1 p.2
  exact Subalgebra.mem_center_iff.2 fun a =>
    ((Subalgebra.mem_centralizer_iff k).1 (h Algebra.mem_top) _ rfl).symm

/-- The map of bialgebras from the FRT bialgebra of type `A` to `O_q(SL_n)`. -/
theorem exists_bialgHom_oqSL : ∃ π : FRTBialgebra (ClassicalSeries.A.rMatrix n t) →ₐc[k]
    (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1, ∀ i j,
      π (FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) = OqSL.x i j := by
  let f : FRTBialgebra (ClassicalSeries.A.rMatrix n t) →ₐ[k]
      (OqSL k t⁻¹ (ClassicalSeries.A.dim n)).1 :=
    FRTBialgebra.lift (Matrix.of fun i j => OqSL.x i j)
      ((isRTT_iff_isQMatrix (rMatrix_A_apply (n := n) t) _).2 OqSL.isQMatrix_x)
  have hf : ∀ i j, f (FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) = OqSL.x i j :=
    fun i j => FRTBialgebra.lift_gen _ _ i j
  refine ⟨BialgHom.ofAlgHom f (FRTBialgebra.hom_ext fun i j => ?_)
    (FRTBialgebra.hom_ext fun i j => ?_), hf⟩
  · simp [hf, FRTBialgebra.counit_gen, OqSL.coalgebra_counit_x]
  · simp [hf, FRTBialgebra.comul_gen, OqSL.coalgebra_comul_x]

end FurtherTheorems.QuantumMatrixGroups
