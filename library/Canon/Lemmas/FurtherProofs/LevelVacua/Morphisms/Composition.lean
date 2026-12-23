/-
Composition of the images of sections under morphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.PushLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Pushforward
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# Composition of the images of sections

The scalars of morphisms multiply under composition, since the branch of the frame exponent and
the integer of a composite both change by Wall's index.  Hence images of sections compose, and
when images are unique the identity fixes every section.

## Main results

* `LevelVacua.IsMorphismFactor.comp`: the scalars multiply.
* `LevelVacua.IsSectionImage.comp`: images compose.
* `LevelVacua.isSectionImage_id`: the identity fixes sections.
-/

open BordismB BordismB.MarkedSurface CategoryTheory CFT FarTopology.ConformalBlocks
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace LevelVacua

variable {D : LevelData} {X Y Z : MarkedSurface.Labeled D.Label} {m : ℕ}

/-- The scalar of a morphism is nonzero. -/
theorem IsMorphismFactor.ne_zero {f : X ⟶ Y} [ChartedSpace ℂ Y.toMarkedSurface.surface.carrier]
    {z : ℂ} (h : IsMorphismFactor f z) : z ≠ 0 := by
  obtain ⟨Λ, -, rfl⟩ := h
  exact Complex.exp_ne_zero _

/-- **The scalars of morphisms multiply**: at an image under the second of the curve of the first,
the scalar of the composite is the product. -/
theorem IsMorphismFactor.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {c' : PointedCurve Y.toMarkedSurface m} {c'' : PointedCurve Z.toMarkedSurface m}
    {ψ : Morphism.MarkedDiffeo Y.toMarkedSurface Z.toMarkedSurface}
    (hψ : Quot.mk _ ψ = g.toMorphism.isotopyClass) (h : PointedCurve.IsImage ψ c' c'')
    {z₁ z₂ z : ℂ}
    (h₁ : letI := c'.complexStructure.chartedSpace; IsMorphismFactor f z₁)
    (h₂ : letI := c''.complexStructure.chartedSpace; IsMorphismFactor g z₂)
    (h₃ : letI := c''.complexStructure.chartedSpace; IsMorphismFactor (f ≫ g) z) :
    z = z₁ * z₂ := by
  let := c''.complexStructure.chartedSpace
  obtain ⟨Λ₁, hΛ₁, rfl⟩ := h₁
  obtain ⟨Λ₂, hΛ₂, rfl⟩ := h₂
  obtain ⟨Λ, hΛ, rfl⟩ := h₃
  have hΛ₁' := h.isFrameExponent hΛ₁
  rw [hψ, ← Morphism.push_compClass] at hΛ₁'
  have key := IsFrameExponent.add_sub c''.complexStructure
    (Z.toMarkedSurface.cupForm_push_apply_eq_zero _)
    (Z.toMarkedSurface.cupForm_push_apply_eq_zero _) Z.toMarkedSurface.cupForm_apply_eq_zero
    (isCupLagrangian_push _ X.toMarkedSurface.isIntegralLagrangian)
    (isCupLagrangian_push _ Y.toMarkedSurface.isIntegralLagrangian)
    Z.toMarkedSurface.isIntegralLagrangian hΛ₁' hΛ₂ hΛ
  have hw : (f ≫ g).toMorphism.weight = g.toMorphism.weight + f.toMorphism.weight -
      Z.toMarkedSurface.wallIndex
        (Morphism.push (Morphism.compClass g.toMorphism.isotopyClass f.toMorphism.isotopyClass)
          X.toMarkedSurface.lagrangian)
        (Morphism.push g.toMorphism.isotopyClass Y.toMarkedSurface.lagrangian)
        Z.toMarkedSurface.lagrangian (Z.toMarkedSurface.cupForm_push_apply_eq_zero _)
        (Z.toMarkedSurface.cupForm_push_apply_eq_zero _)
        Z.toMarkedSurface.cupForm_apply_eq_zero := rfl
  rw [frameFactor, frameFactor, frameFactor, ← Complex.exp_add, hw]
  congr 1
  push_cast
  linear_combination (-D.centralCharge / 2) * key

/-- **Images of sections compose**, given that the scalars of the two morphisms exist at every
curve. -/
theorem IsSectionImage.comp {f : X ⟶ Y} {g : Y ⟶ Z} {Φ : sectionSpace X} {Ψ : sectionSpace Y}
    {Ω : sectionSpace Z}
    (hf : ∀ {m : ℕ} (c' : PointedCurve Y.toMarkedSurface m),
      letI := c'.complexStructure.chartedSpace; ∃ z, IsMorphismFactor f z)
    (hg : ∀ {m : ℕ} (c'' : PointedCurve Z.toMarkedSurface m),
      letI := c''.complexStructure.chartedSpace; ∃ z, IsMorphismFactor g z)
    (h₁ : IsSectionImage f Φ Ψ) (h₂ : IsSectionImage g Ψ Ω) : IsSectionImage (f ≫ g) Φ Ω := by
  intro χ hχ m c c'' z hc hz
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  set φi : Morphism.MarkedDiffeo Y.toMarkedSurface X.toMarkedSurface := ⟨φ.1.symm, φ.2.symm⟩
  let ψ := φi.trans χ
  have hψ : Quot.mk _ ψ = g.toMorphism.isotopyClass := by
    refine Eq.trans (show Quot.mk _ ψ = Morphism.compClass (Quot.mk _ χ)
      (Morphism.invClass (Quot.mk _ φ)) from rfl) ?_
    rw [hφ, hχ]
    refine (Morphism.compClass_assoc g.toMorphism.isotopyClass f.toMorphism.isotopyClass
      (Morphism.invClass f.toMorphism.isotopyClass)).trans ?_
    rw [Morphism.compClass_invClass, Morphism.compClass_oneClass]
  set c' := c.image φ
  have hc₁ : PointedCurve.IsImage φ c c' := c.isImage_image φ
  have hc₂ : PointedCurve.IsImage ψ c' c'' := hc₁.symm.trans hc
  obtain ⟨z₁, hz₁⟩ := hf c'
  obtain ⟨z₂, hz₂⟩ := hg c''
  obtain rfl : z = z₁ * z₂ := IsMorphismFactor.comp hψ hc₂ hz₁ hz₂ hz
  have e₁ := h₁ φ hφ m c c' z₁ hc₁ hz₁
  have e₂ := h₂ ψ hψ m c' c'' z₂ hc₂ hz₂
  intro u u'' hu hu'
  have hχ' : φ.trans ψ = χ := Subtype.ext (Diffeomorph.ext fun x => congrArg χ.1
    (φ.1.symm_apply_apply x))
  have e₁' := (isPushforward_iff _).1 e₁
  have e₂' := (isPushforward_iff _).1 e₂
  rw [e₁', ← map_smul, smul_smul, mul_comm] at e₂'
  have e := IsPushforward.trans _ _ ((isPushforward_iff _).2 rfl) ((isPushforward_iff _).2 e₂')
  revert hu hu' u u''
  revert hχ
  rw [← hχ']
  exact fun _ u u'' => e u u''

/-- Sections with the same image are equal, when the scalar exists at every curve. -/
theorem IsSectionImage.injective {f : X ⟶ Y} {Φ Φ' : sectionSpace X} {Ψ : sectionSpace Y}
    (hf : ∀ {m : ℕ} (c' : PointedCurve Y.toMarkedSurface m),
      letI := c'.complexStructure.chartedSpace; ∃ z, IsMorphismFactor f z)
    (h : IsSectionImage f Φ Ψ) (h' : IsSectionImage f Φ' Ψ) : Φ = Φ' := by
  refine Subtype.ext (funext fun m => funext fun c => ?_)
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  obtain ⟨z, hz⟩ := hf (c.image φ)
  have e := h φ hφ m c _ z (c.isImage_image φ) hz
  have e' := h' φ hφ m c _ z (c.isImage_image φ) hz
  replace e := (isPushforward_iff _).1 e
  replace e' := (isPushforward_iff _).1 e'
  exact smul_right_injective _ (@IsMorphismFactor.ne_zero _ _ _ _
    (c.image φ).complexStructure.chartedSpace _ hz)
    ((pushForm D φ _ _ _).injective (e.symm.trans e'))

/-- **The identity fixes every section**, when images exist and are unique and the scalar exists
at every curve. -/
theorem isSectionImage_id
    (hX : ∀ Φ : sectionSpace X, ∃! Ψ, IsSectionImage (𝟙 X) Φ Ψ)
    (hf : ∀ {m : ℕ} (c' : PointedCurve X.toMarkedSurface m),
      letI := c'.complexStructure.chartedSpace; ∃ z, IsMorphismFactor (𝟙 X) z)
    (Φ : sectionSpace X) : IsSectionImage (𝟙 X) Φ Φ := by
  obtain ⟨Ψ, hΨ, -⟩ := hX Φ
  obtain ⟨Ω, hΩ, hu⟩ := hX Ψ
  have h := IsSectionImage.comp hf hf hΨ hΩ
  rw [Category.id_comp] at h
  obtain rfl : Φ = Ψ := IsSectionImage.injective hf h hΩ
  exact hΨ

end LevelVacua

end
