/-
Products of sections under disjoint unions of morphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Natural
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Laws
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Assoc

/-!
# Naturality of products of sections

A disjoint union of two morphisms carries the sum of two subgroups to the sum of their images,
so its scalar is the product of the two scalars; it carries a product of sections to the product
of their images.

## Main results

* `LevelVacua.pushForm_productForm`: push-forwards of products of forms.
* `LevelVacua.labeledProduct_map`: products of sections are natural.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT AlgebraicTopology
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LevelVacua

variable {S S' T T' : MarkedSurface} {n : ℕ}

variable {D : LevelData}

/-- **The push-forward of a product of forms** under a disjoint union of diffeomorphisms is the
product of the push-forwards. -/
theorem pushForm_productForm {m₁ m₂ : ℕ} (φ : Morphism.MarkedDiffeo S S')
    (ψ : Morphism.MarkedDiffeo T T') {l : (S.union T).points → D.Label}
    {l₁ : S.points → D.Label} {l₂ : T.points → D.Label}
    {l' : (S'.union T').points → D.Label} {l₁' : S'.points → D.Label}
    {l₂' : T'.points → D.Label}
    (hl : ∀ p : (S.union T).points,
      l' ⟨(φ.sum ψ).1 p, ((φ.sum ψ).2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (hφ : ∀ p : S.points, l₁' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l₁ p)
    (hψ : ∀ p : T.points, l₂' ⟨ψ.1 p, (ψ.2.apply_mem_points_iff p).2 p.2⟩ = l₂ p)
    (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
    (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)
    (hl₁' : ∀ p, l' (MarkedSurface.sumInl S' T' p) = l₁' p)
    (hl₂' : ∀ p, l' (MarkedSurface.sumInr S' T' p) = l₂' p)
    (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (a b : ℂ) (A : Module.Dual ℂ (StateSpace D l₁ m₁))
    (B : Module.Dual ℂ (StateSpace D l₂ m₂)) :
    pushForm D (φ.sum ψ) l l' hl ((a * b) • productForm D hl₁ hl₂ v (A ⊗ₜ B)) =
      productForm D hl₁' hl₂' v
        (pushForm D φ l₁ l₁' hφ (a • A) ⊗ₜ pushForm D ψ l₂ l₂' hψ (b • B)) := by
  simp only [map_smul, TensorProduct.smul_tmul_smul]
  refine congrArg ((a * b) • ·) ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  refine ((congrArg _ (pullTensor_tprod hl w)).trans (productForm_tprod D hl₁ hl₂ v A B _)).trans
    (Eq.trans ?_ (productForm_tprod D hl₁' hl₂' v _ _ w).symm)
  refine congrArg₂ (· * ·) (Eq.trans ?_ (congrArg A (pullTensor_tprod hφ _)).symm)
    (Eq.trans ?_ (congrArg B (pullTensor_tprod hψ _)).symm)
  · refine congrArg A (congrArg _ (funext fun i => ?_))
    rcases i with p | k <;>
    exact (moduleCast_trans _ _ _).trans (moduleCast_trans _ _ _).symm
  · refine congrArg B (congrArg _ (funext fun i => ?_))
    rcases i with p | k <;>
    exact (moduleCast_trans _ _ _).trans (moduleCast_trans _ _ _).symm

/-- The scalars of frames with integers multiply when exponents and integers add. -/
theorem frameFactor_add (a Λ Λ' : ℂ) (s s' : ℤ) :
    frameFactor a (Λ + Λ') (s + s') = frameFactor a Λ s * frameFactor a Λ' s' := by
  rw [frameFactor, frameFactor, frameFactor, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {X X' Y Y' : MarkedSurface.Labeled D.Label}

/-- **The scalar of a disjoint union of two morphisms is the product of the scalars**, given maps
of periods of the two targets. -/
theorem IsMorphismFactor.sum {f : X ⟶ X'} {g : Y ⟶ Y'} {h : X.sum Y ⟶ X'.sum Y'}
    (hh : h.toMorphism = Morphism.sum f.toMorphism g.toMorphism)
    {C₁ : ComplexStructure X'.toMarkedSurface.surface}
    {C₂ : ComplexStructure Y'.toMarkedSurface.surface}
    {C : ComplexStructure (X'.sum Y').toMarkedSurface.surface}
    (hd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (M' := C.Curve) Sum.inl)
    (hd₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C₂.Curve) (M' := C.Curve) Sum.inr)
    {g₁ g₂ : ℕ}
    {per₁ : singularCohomologyB ℤ X'.toMarkedSurface.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g₁ → ℂ)}
    {per₂ : singularCohomologyB ℤ Y'.toMarkedSurface.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g₂ → ℂ)}
    (hper₁ : letI := C₁.chartedSpace; FrameCocycle.IsPeriodMap X'.toMarkedSurface per₁)
    (hper₂ : letI := C₂.chartedSpace; FrameCocycle.IsPeriodMap Y'.toMarkedSurface per₂)
    {z₁ z₂ : ℂ} (h₁ : letI := C₁.chartedSpace; IsMorphismFactor f z₁)
    (h₂ : letI := C₂.chartedSpace; IsMorphismFactor g z₂) :
    letI := C.chartedSpace
    IsMorphismFactor h (z₁ * z₂) := by
  obtain ⟨Λ₁, hΛ₁, rfl⟩ := h₁
  obtain ⟨Λ₂, hΛ₂, rfl⟩ := h₂
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  obtain ⟨ψ, hψ⟩ := Quot.exists_rep g.toMorphism.isotopyClass
  have hsum := IsFrameExponent.sum (C := C) hd₁ hd₂ hper₁ hper₂
    (isCupLagrangian_push _ X.toMarkedSurface.isIntegralLagrangian)
    X'.toMarkedSurface.isIntegralLagrangian
    (isCupLagrangian_push _ Y.toMarkedSurface.isIntegralLagrangian)
    Y'.toMarkedSurface.isIntegralLagrangian hΛ₁ hΛ₂
  have hpush : Morphism.push h.toMorphism.isotopyClass (X.sum Y).toMarkedSurface.lagrangian =
      sumSubgroup (Morphism.push f.toMorphism.isotopyClass X.toMarkedSurface.lagrangian)
        (Morphism.push g.toMorphism.isotopyClass Y.toMarkedSurface.lagrangian) := by
    rw [hh, Morphism.sum, ← hφ, ← hψ]
    exact push_sum φ ψ _ _
  refine ⟨Λ₁ + Λ₂, ?_, ?_⟩
  · rw [hpush]
    exact hsum
  · rw [hh]
    exact (frameFactor_add _ _ _ _ _).symm

/-- **Products of sections are natural**: a disjoint union of two morphisms carries the product
of a tensor of sections to the product of its image under the images of the two. -/
theorem labeledProduct_map {f : X ⟶ X'} {g : Y ⟶ Y'} {h : X.sum Y ⟶ X'.sum Y'}
    (hh : h.toMorphism = Morphism.sum f.toMorphism g.toMorphism)
    {F : sectionSpace X →ₗ[ℂ] sectionSpace X'} {G : sectionSpace Y →ₗ[ℂ] sectionSpace Y'}
    (hF : ∀ Φ, IsSectionImage f Φ (F Φ)) (hG : ∀ Ψ, IsSectionImage g Ψ (G Ψ))
    {t : sectionSpace X ⊗[ℂ] sectionSpace Y} {Ξ : sectionSpace (X'.sum Y')}
    (hΞ : IsSectionImage h (labeledProduct X Y t) Ξ) :
    Ξ = labeledProduct X' Y' (TensorProduct.map F G t) := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  obtain ⟨ψ, hψ⟩ := Quot.exists_rep g.toMorphism.isotopyClass
  have hcl : Quot.mk _ (φ.sum ψ) = h.toMorphism.isotopyClass := by
    rw [hh, Morphism.sum, ← hφ, ← hψ]
    rfl
  refine Subtype.ext (funext fun n => funext fun c' => ?_)
  set χ := φ.sum ψ
  let c := c'.image ⟨χ.1.symm, χ.2.symm⟩
  have himg : PointedCurve.IsImage χ c c' := (c'.isImage_image ⟨χ.1.symm, χ.2.symm⟩).symm
  obtain ⟨m₁, m₂, v, hv'⟩ := exists_isSplit c'
  have hv : IsSplit c v := IsSplit.of_isImage_sum himg hv'
  have himg₁ : PointedCurve.IsImage φ hv.left hv'.left :=
    (isPiece_inl _ _).isImage_restrictCurve (isPiece_inl _ _) (fun _ => rfl) himg
      hv.mem_range_inl_iff hv'.mem_range_inl_iff
  have himg₂ : PointedCurve.IsImage ψ hv.right hv'.right :=
    (isPiece_inr _ _).isImage_restrictCurve (isPiece_inr _ _) (fun _ => rfl) himg
      hv.mem_range_inr_iff hv'.mem_range_inr_iff
  obtain ⟨z₁, hz₁⟩ := exists_isMorphismFactor f hv'.left
  obtain ⟨z₂, hz₂⟩ := exists_isMorphismFactor g hv'.right
  obtain ⟨k₁, per₁, hper₁⟩ := exists_isPeriodMap hv'.left.complexStructure
  obtain ⟨k₂, per₂, hper₂⟩ := exists_isPeriodMap hv'.right.complexStructure
  have hz := IsMorphismFactor.sum hh ((isPiece_inl _ _).mdifferentiable c'.complexStructure)
    ((isPiece_inr _ _).mdifferentiable c'.complexStructure) hper₁ hper₂ hz₁ hz₂
  have e := (isPushforward_iff _).1 (hΞ χ hcl n c c' (z₁ * z₂) himg hz)
  have a : (labeledProduct X Y t).1 n c = splitValue (D := D)
      (l := (X.sum Y).label) (l₁ := X.label) (l₂ := Y.label)
      (fun _ => rfl) (fun _ => rfl) hv t :=
    sectionProduct_apply _ _ hv _
  have a' : (labeledProduct X' Y' (TensorProduct.map F G t)).1 n c' = splitValue (D := D)
      (l := (X'.sum Y').label) (l₁ := X'.label) (l₂ := Y'.label)
      (fun _ => rfl) (fun _ => rfl) hv' (TensorProduct.map F G t) :=
    sectionProduct_apply _ _ hv' _
  rw [e, a, a']
  refine LinearMap.congr_fun
    (f := (pushForm D χ _ _ _).toLinearMap ∘ₗ ((z₁ * z₂) • splitValue _ _ hv))
    (g := splitValue _ _ hv' ∘ₗ TensorProduct.map F G) (TensorProduct.ext' fun Φ Ψ => ?_) t
  show pushForm D χ _ _ _ ((z₁ * z₂) • productForm D _ _ v (Φ.1 m₁ hv.left ⊗ₜ Ψ.1 m₂ hv.right)) =
    productForm D _ _ v ((F Φ).1 m₁ hv'.left ⊗ₜ (G Ψ).1 m₂ hv'.right)
  refine (pushForm_productForm φ ψ _
    (fun p => (f.preservesLabels φ hφ p))
    (fun p => (g.preservesLabels ψ hψ p)) _ _ _ _ v z₁ z₂ _ _).trans
    (congrArg _ (congrArg₂ (· ⊗ₜ ·) ?_ ?_))
  · exact ((isPushforward_iff _).1 (hF Φ φ hφ m₁ _ _ z₁ himg₁ hz₁)).symm
  · exact ((isPushforward_iff _).1 (hG Ψ ψ hψ m₂ _ _ z₂ himg₂ hz₂)).symm

end LevelVacua

end
