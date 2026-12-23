/-
Moving the brackets of a disjoint union of three labelled surfaces on products of sections.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.AssocImage
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Laws
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Assoc

/-!
# The morphism which moves the brackets

The morphism which moves the brackets of a disjoint union of three labelled marked surfaces
carries the Lagrangian subgroup to the Lagrangian subgroup, so its scalar is one, and it carries a
product of three sections to their product with the brackets moved.

## Main results

* `LevelVacua.labeledProduct_sumAssoc`: products of three sections correspond.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT LieAlgebra AlgebraicTopology
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LevelVacua

variable {S : MarkedSurface}

variable {D : LevelData} {X Y Z : MarkedSurface.Labeled D.Label}

/-- **Products of sections are associative**: the image of a product of three under the morphism
which moves the brackets is the product with the brackets moved. -/
theorem labeledProduct_sumAssoc (t : (sectionSpace X ⊗[ℂ] sectionSpace Y) ⊗[ℂ] sectionSpace Z)
    {Ξ : sectionSpace (X.sum (Y.sum Z))}
    (h : IsSectionImage (MarkedSurface.Labeled.sumAssoc X Y Z)
      (labeledProduct (X.sum Y) Z (TensorProduct.map (labeledProduct X Y) LinearMap.id t)) Ξ) :
    Ξ = labeledProduct X (Y.sum Z) (TensorProduct.map LinearMap.id (labeledProduct Y Z)
      (TensorProduct.assoc ℂ (sectionSpace X) (sectionSpace Y) (sectionSpace Z) t)) := by
  refine Subtype.ext (funext fun n => funext fun c' => ?_)
  set φ := assocDiffeo X.toMarkedSurface Y.toMarkedSurface Z.toMarkedSurface
  have himg : PointedCurve.IsImage φ (c'.image ⟨φ.1.symm, φ.2.symm⟩) c' :=
    (c'.isImage_image ⟨φ.1.symm, φ.2.symm⟩).symm
  have hz : letI := c'.complexStructure.chartedSpace
      IsMorphismFactor (MarkedSurface.Labeled.sumAssoc X Y Z) 1 := by
    let := c'.complexStructure.chartedSpace
    obtain ⟨Λ, hΛ⟩ := exists_isFrameExponent c'.complexStructure
      (Morphism.oneClass (X.toMarkedSurface.union (Y.toMarkedSurface.union Z.toMarkedSurface)))
    have hΛ' := (congrArg (fun L' => @IsFrameExponent _ c'.complexStructure.chartedSpace L'
      (X.toMarkedSurface.union (Y.toMarkedSurface.union Z.toMarkedSurface)).lagrangian Λ)
      (Morphism.push_oneClass _)).mp hΛ
    refine ⟨0, ?_, ?_⟩
    · show @IsFrameExponent _ c'.complexStructure.chartedSpace
        (Morphism.push (Quot.mk _ φ) _) _ 0
      exact (congrArg (fun L' => @IsFrameExponent _ c'.complexStructure.chartedSpace L'
        (X.toMarkedSurface.union (Y.toMarkedSurface.union Z.toMarkedSurface)).lagrangian 0)
        (push_assocDiffeo _ _ _)).mpr hΛ'.exists_zero
    · show (1 : ℂ) = frameFactor (D.centralCharge) 0 0
      simp [frameFactor]
  have h₁ := h φ rfl n (c'.image ⟨φ.1.symm, φ.2.symm⟩) c' 1 himg hz
  rw [one_smul] at h₁
  refine ((isPushforward_iff _).1 h₁).trans ?_
  clear h h₁
  induction t with
  | zero => simp [map_zero]
  | tmul x Θ =>
    induction x with
    | zero => simp [TensorProduct.zero_tmul]
    | tmul Φ Ψ =>
      exact ((isPushforward_iff _).1 (isPushforward_sectionProduct_assoc (D := D)
        (l := ((X.sum Y).sum Z).label) (l₁₂ := (X.sum Y).label)
        (l' := (X.sum (Y.sum Z)).label) (l₂₃ := (Y.sum Z).label)
        (l₁ := X.label) (l₂ := Y.label) (l₃ := Z.label)
        himg (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (by rintro ⟨((a | b) | d), hp⟩ <;> rfl) Φ Ψ Θ)).symm
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, Submodule.coe_add, Pi.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Pi.add_apply, hx, hy]

end LevelVacua

end
