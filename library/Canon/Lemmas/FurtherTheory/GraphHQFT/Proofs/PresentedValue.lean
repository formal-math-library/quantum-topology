/-
The value of the surgery formula does not depend on the presentation.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.FillingsIff

/-!
# The value of a surgery presentation

A surgery presentation draws the surgery link and the coloured graph as one closed braid with the
coupons on one page.  Every closed connected filling has such a presentation, and the surgery
formula has the same value for all of them.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_value_surgeryPresentation`
-/

open CategoryTheory TensorCat HQFT AlgebraicTopology

universe w' v' v

namespace FieldTheoryResults.SurgeryHQFT

/-- **The surgery formula has one value on a closed connected filling**: there are surgery
presentations of the filling, and all of them, with all representatives of the simple objects, give
the same number. -/
theorem exists_value_surgeryPresentation {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] {X : Type v'} [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x)
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    {S : BraidedGCrossed k G C} (hC : S.IsGModular) (hS : FurtherTheory.IsAnomalyFree S)
    (P : Filling S T.fundamentalGroupEquiv) (h : IsEmpty P.surface.M)
    (hP : ConnectedSpace P.bare.W) :
    Nonempty (SurgeryPresentation P) ∧ ∃ t : k, ∀ (Q : SurgeryPresentation P) (N : G → ℕ)
      (R : ∀ a, Fin (N a) → C) (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
      Q.value hS.canonicalRank N R (fun a => (hR a).mem) = t := by
  obtain ⟨τ, -, hτ⟩ := exists_isSurgeryHQFT_iff_nonempty_iso T hC hS
  obtain ⟨-, -, -, -, v, -, -, -, hv⟩ := (hτ τ).2 ⟨.refl τ⟩
  exact ⟨(hv P h hP).1, _, fun Q N R hR => ((hv P h hP).2 Q N R hR).symm⟩

end FieldTheoryResults.SurgeryHQFT
