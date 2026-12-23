/-
The image of a section under an identity morphism between two labellings.
-/
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.AssocImage
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# Changing labels which are equal point by point

A morphism of labelled marked surfaces which is the identity of the marked surface takes a section
to the one with the same values, read through the equality of the labels.

## Main results

* `LevelVacua.label_eq_of_id`: the labels are equal.
* `LevelVacua.relabelTensor`: the identification of the tensors.
* `LevelVacua.IsSectionImage.apply_of_id`: the values.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB BordismB.MarkedSurface CFT FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData} {S : MarkedSurface} {l l' : S.points → D.Label}
  {m : ℕ}

/-- An identity morphism joins equal labellings. -/
theorem label_eq_of_id (f : Labeled.mk S l ⟶ Labeled.mk S l') (hf : f.toMorphism = Morphism.id S)
    (p : S.points) : l' p = l p :=
  f.preservesLabels ⟨_, Morphism.isMarkedDiffeo_refl S⟩
    ((congrArg Morphism.isotopyClass hf).trans rfl).symm p

/-- Equal labels give equal weights at all the indices. -/
theorem pointWeight_relabel (h : ∀ p, l' p = l p) (i : PointIndex S m) :
    pointWeight D l' i = pointWeight D l i := by
  rcases i with p | k
  · exact (h p)
  · rfl

/-- The tensors of one labelling, read with an equal one. -/
def relabelTensor (h : ∀ p, l' p = l p) : StateSpace D l' m →ₗ[ℂ] StateSpace D l m :=
  PiTensorProduct.map fun i => (moduleCast D (pointWeight_relabel h i)).toLinearMap

/-- **The image of a section under an identity morphism has the same values.** -/
theorem IsSectionImage.apply_of_id {f : Labeled.mk S l ⟶ Labeled.mk S l'}
    (hf : f.toMorphism = Morphism.id S) {Φ : sectionSpace (Labeled.mk S l)}
    {Ψ : sectionSpace (Labeled.mk S l')} (h : IsSectionImage f Φ Ψ) (c : PointedCurve S m)
    (hexp : letI := c.complexStructure.chartedSpace
      ∃ L Λ, IsFrameExponent S.surface S.lagrangian L Λ)
    (v : StateSpace D l' m) :
    Ψ.1 m c v = Φ.1 m c (relabelTensor (label_eq_of_id f hf) v) := by
  have hz : @IsMorphismFactor _ (Labeled.mk S l) (Labeled.mk S l') f
      c.complexStructure.chartedSpace 1 := by
    let := c.complexStructure.chartedSpace
    obtain ⟨L, Λ, hΛ⟩ := hexp
    refine ⟨0, ?_, ?_⟩
    · show @IsFrameExponent _ c.complexStructure.chartedSpace
        (Morphism.push f.toMorphism.isotopyClass S.lagrangian) S.lagrangian 0
      rw [hf]
      exact (congrArg (fun L' => @IsFrameExponent _ c.complexStructure.chartedSpace L'
        S.lagrangian 0) (Morphism.push_oneClass _)).mpr hΛ.exists_zero
    · show (1 : ℂ) = frameFactor (D.centralCharge) 0 f.toMorphism.weight
      rw [hf]
      simp [frameFactor, Morphism.id]
  have h₁ := h ⟨_, Morphism.isMarkedDiffeo_refl S⟩
    ((congrArg Morphism.isotopyClass hf).trans rfl).symm m c c 1 (PointedCurve.IsImage.refl c) hz
  rw [one_smul] at h₁
  refine LinearMap.congr_fun (f := Ψ.1 m c)
    (g := Φ.1 m c ∘ₗ relabelTensor (label_eq_of_id f hf))
    (PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)) v
  refine (h₁ (fun i => moduleCast D (pointWeight_relabel (label_eq_of_id f hf) i) (u i)) u
    (fun _ => rfl) fun _ => rfl).trans (congrArg (Φ.1 m c) ?_)
  exact (PiTensorProduct.map_tprod _ _).symm

end LevelVacua

end
