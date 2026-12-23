/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColourSum
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainTrace
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnknotPresentation

/-!
# The surgery formula for the unknot with framing zero

* `FurtherTheory.GraphHQFT.colourSum_unknot`: its sum over the colours is the sum of the
  squares of the dimensions.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open PivotalCategoryB (scalarDim scalarTrace)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} (φ : FundamentalGroup.Concat X x ≃* G)
  [PivotalCategoryB C]

/-- The value of the unknot with framing `0` is the dimension of its colour. -/
theorem endScalar_graphValue_unknot
    (V : Fin (PlainPresentation.unknot φ (x := x)).components → C) (hS hV) :
    endScalar k ((PlainPresentation.unknot φ).toSurgeryPresentation.graphValue
      (P := ColouredXGraph.ofXCobordism S φ (unknotCobordism x))
        (PlainPresentation.unknot φ).drawing V hS hV) = scalarDim k (V (0 : Fin 1)) := by
  refine ((PlainPresentation.unknot φ).endScalar_graphValue
    (P := ColouredXGraph.ofXCobordism S φ (unknotCobordism x)) hS hV).trans ?_
  have key : ∀ {A B E : C} (e : A ≅ B ⊗ E),
      scalarTrace k (𝟙 A ≫ eqToHom rfl ≫ e.hom ≫ (𝟙 B ⊗ₘ 𝟙 E) ≫ e.inv) = scalarDim k A :=
    fun e => by simp [PivotalCategoryB.scalarDim_eq_scalarTrace_id]
  refine (key (FieldTheoryResults.SurgeryHQFT.rowAppendIso S _ [_] [])).trans ?_
  exact PivotalCategoryB.scalarDim_eq_of_iso k (ρ_ _ ≪≫ S.action.unitIso.app _)

/-- The sum over the colours of the unknot with framing `0` is the sum of the squares of the
dimensions. -/
theorem colourSum_unknot (hS) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) :
    (PlainPresentation.unknot φ).toSurgeryPresentation.colourSum
      (P := ColouredXGraph.ofXCobordism S φ (unknotCobordism x))
        (PlainPresentation.unknot φ).drawing hS hJ = ∑ i, scalarDim k (J 1 i) ^ 2 := by
  refine (SurgeryPresentation.colourSum_of_degree _ hS hJ (d := fun _ => 1)
    (PlainPresentation.unknot φ).linkDegree_eq).trans ?_
  let : Unique (Fin (PlainPresentation.unknot φ (x := x)).toSurgeryPresentation.components) :=
    inferInstanceAs (Unique (Fin 1))
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ fun l => ?_
  refine (congrArg₂ (· * ·) (Fintype.prod_unique _)
    (endScalar_graphValue_unknot φ (fun i => J _ (l i)) hS _)).trans ?_
  exact (sq _).symm

end FurtherTheory.GraphHQFT

end
