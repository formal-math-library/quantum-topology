/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Groups with semisimple Lie algebra are reductive
-/

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- **A connected group with semisimple Lie algebra is reductive.** -/
theorem HopfAlgebra.isReductive_of_isKilling {k H : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [LieAlgebra.IsKilling k (PointDerivation k H)] : IsReductive k H :=
  SatakeCategory.isReductive_of_isActSemisimple fun M W hW => by
    let N : LieSubmodule k (PointDerivation k H) M :=
      { W with lie_mem := fun {x v} hv => hW (PointDerivation.toForm k H x) v hv }
    obtain ⟨N', hN'⟩ := LieAlgebra.IsKilling.exists_isCompl_lieSubmodule k (PointDerivation k H) N
    exact ⟨N'.toSubmodule, LieSubmodule.isCompl_toSubmodule.2 hN', fun φ w hw =>
      FDComod.act_mem_of_forall_lieAction (M := M) (fun ξ v hv => N'.lie_mem (x := ξ) hv) φ hw⟩
