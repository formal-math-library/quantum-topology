/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.FillingsIff

/-!
# The value of a closed manifold with a coloured graph

Over an anomaly free `G`-modular category the surgery formula gives the same scalar for all surgery
presentations of a closed connected manifold with a coloured `G`-graph, and for all representatives
of the simple objects that colour the link: it is the vector of the surgery HQFT.

## Main results

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.exists_value_eq`: the value does not depend on the
  presentation.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT AlgebraicTopology

universe w' v' v

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- **The value does not depend on the presentation.**  A closed connected filling `P` has surgery
presentations, and over an anomaly free `G`-modular category the surgery formula gives one scalar
for all of them and for all representatives of the simple objects. -/
theorem SurgeryPresentation.exists_value_eq (hC : S.IsGModular)
    (hS : FurtherTheory.IsAnomalyFree S) (P : Filling S T.fundamentalGroupEquiv)
    [IsEmpty P.surface.M] [ConnectedSpace P.bare.W] :
    Nonempty (SurgeryPresentation P) ∧ ∃ z : k, ∀ (Q : SurgeryPresentation P) (N : G → ℕ)
      (R : ∀ a, Fin (N a) → C) (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
      Q.value hS.canonicalRank N R (fun a => (hR a).mem) = z := by
  obtain ⟨τ, -, hτ⟩ := exists_isSurgeryHQFT_iff_nonempty_iso T hC hS
  obtain ⟨-, -, -, -, v, -, -, -, h⟩ := (hτ τ).2 ⟨Iso.refl τ⟩
  obtain ⟨hne, hval⟩ := h P inferInstance inferInstance
  exact ⟨hne, _, fun Q N R hR => (hval Q N R hR).symm⟩

end FieldTheoryResults.SurgeryHQFT

end
