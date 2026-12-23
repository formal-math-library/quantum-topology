/-
Graded 1-morphisms have adjoints.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.AdjunctionSymm
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Graded
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.StepDuals

/-!
# Adjoints of graded 1-morphisms

Let the endomorphisms of the unit of a fusion 2-category be steps between the elements of a monoid,
closed under sums, retracts and duals. The points of a graded object are both left and right adjoint
to the 1-morphisms back. So the adjoint of a 1-morphism that is read as steps is read as steps back,
and it is an adjoint in the bicategory of graded objects.

* `FurtherProofs.EmergentFermions.hasAdjoints_graded`: the adjoints.
-/

universe w₀ w w₁ v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {K : Type w} [Monoid K] (R : StepRelation (EndMonoidal MC.tensorUnit.unit) K) [R.IsAdditive]
  (hC : IsFusionTwoCategory k MC) [R.HasDuals] [IsAlgClosed k]

include hC in
variable {R} in
/-- The right adjoint of a 1-morphism that is read as steps is read as steps back. -/
theorem GradedMark.rightAdjoint_mem {a b : M} {s : GradedMark R a} {t : GradedMark R b} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) (hf : Mem s t f) : Mem t s g := fun j i => by
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨adjs, -⟩ := s.exists_adjunctions
  obtain ⟨adjt, -⟩ := t.exists_adjunctions
  obtain ⟨p, ⟨adjp⟩⟩ := (hM.hasAdjoints (t.back j)).1
  obtain ⟨adjt'⟩ := nonempty_adjunction_symm hM.isFiniteSemisimple (adjt j) adjp
  let := exactPairingEnd ((adjs i).comp (adj.comp adjt'))
  have h := StepRelation.HasDuals.isStep_dual (Y := (t.point j ≫ g) ≫ s.back i) (hf i j)
  exact isStep_of_homMk_eq h (Ho.homMk_congr (α_ _ _ _).symm)

/-- An adjunction below is one of marked objects. -/
def Restriction.adjunction {S : Restriction MC} {X Y : S.Obj} {f : X ⟶ Y} {g : Y ⟶ X}
    (adj : Restriction.Hom.hom f ⊣ Restriction.Hom.hom g) : f ⊣ g :=
  ⟨⟨adj.unit⟩, ⟨adj.counit⟩, Restriction.Cell.ext adj.left_triangle,
    Restriction.Cell.ext adj.right_triangle⟩

/-- **Adjoints of graded 1-morphisms.** -/
theorem hasAdjoints_graded {X Y : (graded R hC.isLinear).Obj} (f : X ⟶ Y) : HasAdjoints f := by
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨⟨g, ⟨adj⟩⟩, g', ⟨adj'⟩⟩ := hM.hasAdjoints (Restriction.Hom.hom f)
  obtain ⟨adj''⟩ := nonempty_adjunction_symm hM.isFiniteSemisimple adj' adj
  exact ⟨⟨⟨g, GradedMark.rightAdjoint_mem hC adj f.mem⟩, ⟨Restriction.adjunction adj⟩⟩,
    ⟨g', GradedMark.rightAdjoint_mem hC adj'' f.mem⟩, ⟨Restriction.adjunction adj'⟩⟩

end FurtherProofs.EmergentFermions
