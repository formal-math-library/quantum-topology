import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.InfinityCat.RestrictedCoCartesian

/-!
# The inclusion of disks in a class of manifolds

The inclusion of the disjoint unions of disks in the manifolds of a class is a symmetric monoidal
functor.
-/

universe u

open CategoryTheory Simplicial InfinityCat InfinityCat.OperadicNerve

namespace FurtherTheory.GluedHomology

/-- The inclusion of the disks in the manifolds of a class is a symmetric monoidal functor. -/
theorem isSymMonFunctor_diskOp_ι {n : ℕ} (P : ManifoldClass.{u} n) :
    IsSymMonFunctor ((DiskOp P).ι ≫ MfldOp.proj P) (MfldOp.proj P) (DiskOp P).ι := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨l, α, hα⟩ := NFin.exists_mk₁_of_δ_one ((MfldOp.proj P).app _ e.1)
    ((SSet.δ_naturality_apply (MfldOp.proj P) 1 _).symm.trans (proj_app_eq ((MfldOp P).δ 1 e.1)))
  obtain ⟨Y, c, hY, hc, hcc⟩ := exists_isCoCartesianEdge_edge (Mfld.forget P) Mfld.continuous_comp
    Mfld.IsDiskUnion (Mfld.exists_empty P) Mfld.exists_sum_of_isDiskUnion
    (family ((MfldOp P).δ 1 e.1))
    ((vertex_mem_fullSubcomplex_iff _).1 ((DiskOp P).map (SimplexCategory.δ 1).op e.2)) α
  refine isCoCartesianEdge_app_ι_of_lift (p := MfldOp.proj P) he
    ((δ_one_edge c).trans (vertex_family _))
    (((proj_app_edge c).trans (congrArg ComposableArrows.mk₁ hc)).trans hα.symm) hcc ?_
  have h0 : (MfldOp P).δ 0 (edge c) = vertex (Fam.ofFn _ _ Y) := δ_zero_edge c
  rw [h0]
  exact fun i => hY i

end FurtherTheory.GluedHomology
