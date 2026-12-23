/-
Connected algebraic groups with semisimple Lie algebra in characteristic zero.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Connected groups with semisimple Lie algebra

Weyl's theorem gives every stable subspace of a representation of a connected group with
semisimple Lie algebra a stable complement, so the group is linearly reductive, and hence reductive.

## Main results

* `HopfAlgebra.isReductive_of_isSemisimple`: the group is reductive.
* `HopfAlgebra.semisimplePart_eq_of_isSemisimple_ad`: an element with a semisimple bracket is its
  own semisimple part.
-/

noncomputable section

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.HasTrivialRadical k (PointDerivation k H)]

/-- A connected algebraic group with semisimple Lie algebra is reductive. -/
theorem isReductive_of_isSemisimple : IsReductive k H := by
  refine SatakeCategory.isReductive_of_isActSemisimple fun M W hW ↦ ?_
  let W₀ : LieSubmodule k (PointDerivation k H) M :=
    { W with lie_mem := fun {x v} hv ↦ hW (PointDerivation.toForm k H x) v hv }
  obtain ⟨W', hW'⟩ := LieAlgebra.IsKilling.exists_isCompl_lieSubmodule k (PointDerivation k H) W₀
  exact ⟨W'.toSubmodule, (LieSubmodule.isCompl_toSubmodule).2 hW', fun φ w hw ↦
    FDComod.act_mem_of_forall_lieAction (M := M) (fun ξ v hv ↦ W'.lie_mem (x := ξ) hv) φ hw⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- An element of a semisimple Lie algebra with a semisimple bracket is its own semisimple part. -/
theorem semisimplePart_eq_of_isSemisimple_ad {ξ : PointDerivation k H}
    (hξ : (LieAlgebra.ad k (PointDerivation k H) ξ).IsSemisimple) : ξ.semisimplePart = ξ := by
  refine (LieHom.ker_eq_bot _).1 (LieAlgebra.ad_ker_eq_bot_of_hasTrivialRadical k _)
    (Module.End.ext_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top
      (LieAlgebra.ad k (PointDerivation k H) ξ)) fun a v hv ↦ ?_)
  have hv' : v ∈ Module.End.maxGenEigenspace
      (FDComod.lieAction (adjointComodule k H) ξ) a := by
    have : FDComod.lieAction (adjointComodule k H) ξ = LieAlgebra.ad k (PointDerivation k H) ξ :=
      LinearMap.ext fun η ↦ lieAction_adjointComodule ξ η
    rwa [this]
  rw [hξ.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hv
  exact (lieAction_adjointComodule _ v).symm.trans
    ((FDComod.lieAction_semisimplePart_apply (adjointComodule k H) ξ hv').trans hv.symm)

end HopfAlgebra

end
