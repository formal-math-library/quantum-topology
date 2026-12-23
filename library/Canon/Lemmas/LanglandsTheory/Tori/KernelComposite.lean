import Canon.Lemmas.InfinityCat.Operators.KernelSquare

/-!
# Composites of kernel functors

For a symmetric monoidal infinity-category tensoring is associative up to natural equivalence.
Hence in a square with base change the composite of two kernel functors, the second kernel
dualisable, is the kernel functor of the tensor product of the pullbacks of the two kernels.
This is how the transform of a product kernel is the composite of relative transforms.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4;
Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_tensor_assoc`: associativity.
* `LanglandsTheory.areNaturallyEquivalent_kernel_composite`: the composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace LanglandsTheory

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- A tensor product of maps is associative up to natural equivalence. -/
theorem areNaturallyEquivalent_tensor_assoc (hT : C.IsTensorProduct T)
    (p q r : K ⟶ (underlying C.proj : SSet.{u})) :
    AreNaturallyEquivalent (lift (lift p q ≫ T) r ≫ T) (lift p (lift q r ≫ T) ≫ T) := by
  obtain ⟨i₁⟩ := nonempty_diagramColour_tensor_iso hT p q
  obtain ⟨i₂⟩ := nonempty_diagramColour_tensor_iso hT (lift p q ≫ T) r
  obtain ⟨j₁⟩ := nonempty_diagramColour_tensor_iso hT q r
  obtain ⟨j₂⟩ := nonempty_diagramColour_tensor_iso hT p (lift q r ≫ T)
  exact nonempty_diagramColour_iso_iff.1 ⟨i₂.symm ≪≫ (i₁.symm ⊗ᵢ Iso.refl _) ≪≫
    α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ j₁) ≪≫ j₂⟩

/-- Tensoring with two objects in turn is tensoring with their tensor product. -/
theorem areNaturallyEquivalent_tensor_const_const (hT : C.IsTensorProduct T)
    (a b : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const a) ≫ T) ≫ lift (𝟙 _) (SSet.const b) ≫ T)
      (lift (𝟙 _) (SSet.const (T.app _ (a, b))) ≫ T) := by
  have h := areNaturallyEquivalent_tensor_assoc hT (𝟙 (underlying C.proj : SSet.{u}))
    (SSet.const a) (SSet.const b)
  have hab : lift (SSet.const a) (SSet.const b) ≫ T =
      (SSet.const (T.app _ (a, b)) : (underlying C.proj : SSet.{u}) ⟶ _) :=
    SSet.const_comp (X := (underlying C.proj : SSet.{u}))
      (Y := (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u})) (a, b) T
  rw [hab] at h
  rwa [comp_lift_assoc, Category.comp_id, comp_const]

/-- **The composite of two kernel functors**: in a square `u`, `v` with base change along the
middle, the kernel functor of `K₁` followed by that of a dualisable `K₂` is the kernel functor of
the tensor product of the pullbacks of `K₁` and `K₂`. -/
theorem areNaturallyEquivalent_kernel_composite
    {A B E M₁ M₂ N : SymmetricMonoidalInfinityCategory.{u}}
    {u : M₁.total ⟶ N.total} (hu : IsSymmetricMonoidalFunctor M₁ N u)
    {v : M₂.total ⟶ N.total} (hv : IsSymmetricMonoidalFunctor M₂ N v)
    {q₁ : underlyingQCat A ⟶ underlyingQCat M₁} {S₁ : underlyingQCat M₁ ⟶ underlyingQCat B}
    {q₂ : underlyingQCat B ⟶ underlyingQCat M₂} {S₂ : underlyingQCat M₂ ⟶ underlyingQCat E}
    {q : underlyingQCat A ⟶ underlyingQCat N} {S : underlyingQCat N ⟶ underlyingQCat E}
    {V : underlyingQCat N ⟶ underlyingQCat M₂}
    (adj : InfinityCat.Adjunction (underlyingFunctor hv) V)
    (hq : AreNaturallyEquivalent (q₁.hom ≫ (underlyingFunctor hu).hom) q.hom)
    (hS : AreNaturallyEquivalent (V.hom ≫ S₂.hom) S.hom)
    (hbc : AreNaturallyEquivalent (S₁.hom ≫ q₂.hom) ((underlyingFunctor hu).hom ≫ V.hom))
    {T₁ : (underlying M₁.proj : SSet.{u}) ⊗ (underlying M₁.proj : SSet.{u}) ⟶
      (underlying M₁.proj : SSet.{u})} (hT₁ : M₁.IsTensorProduct T₁)
    {T₂ : (underlying M₂.proj : SSet.{u}) ⊗ (underlying M₂.proj : SSet.{u}) ⟶
      (underlying M₂.proj : SSet.{u})} (hT₂ : M₂.IsTensorProduct T₂)
    {TN : (underlying N.proj : SSet.{u}) ⊗ (underlying N.proj : SSet.{u}) ⟶
      (underlying N.proj : SSet.{u})} (hTN : N.IsTensorProduct TN)
    (K₁ : (underlying M₁.proj : SSet.{u}) _⦋0⦌) {K₂ : (underlying M₂.proj : SSet.{u}) _⦋0⦌}
    (hK₂ : IsDualisable M₂.proj K₂) :
    AreNaturallyEquivalent
      ((q₁.hom ≫ (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom) ≫
        q₂.hom ≫ (lift (𝟙 _) (SSet.const K₂) ≫ T₂) ≫ S₂.hom)
      (q.hom ≫ (lift (𝟙 _) (SSet.const (TN.app _ ((underlyingFunctor hu).hom.app _ K₁,
        (underlyingFunctor hv).hom.app _ K₂))) ≫ TN) ≫ S.hom) := by
  let a := (underlyingFunctor hu).hom.app _ K₁
  let b := (underlyingFunctor hv).hom.app _ K₂
  have hmid : AreNaturallyEquivalent (S₁.hom ≫ q₂.hom ≫ lift (𝟙 _) (SSet.const K₂) ≫ T₂)
      ((underlyingFunctor hu).hom ≫ (lift (𝟙 _) (SSet.const b) ≫ TN) ≫ V.hom) := by
    have h := hbc.comp_right (lift (𝟙 _) (SSet.const K₂) ≫ T₂)
    simp only [Category.assoc] at h
    exact h.trans ((areNaturallyEquivalent_push_tensor hv adj hT₂ hTN hK₂).symm.comp_left _)
  have hmon : AreNaturallyEquivalent
      ((lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ (underlyingFunctor hu).hom)
      ((underlyingFunctor hu).hom ≫ lift (𝟙 _) (SSet.const a) ≫ TN) := by
    have h := (areNaturallyEquivalent_lift_comp_tensor hu hT₁ hTN
      (𝟙 (underlying M₁.proj : SSet.{u})) (SSet.const K₁)).symm
    rw [const_comp, Category.id_comp] at h
    rwa [show (underlyingFunctor hu).hom ≫ lift (𝟙 _) (SSet.const a) ≫ TN =
      lift (underlyingFunctor hu).hom (SSet.const a) ≫ TN by
        simp only [← Category.assoc, comp_lift, comp_const, Category.comp_id]]
  have t₁ := ((hmid.comp_right S₂.hom).comp_left
    (q₁.hom ≫ lift (𝟙 _) (SSet.const K₁) ≫ T₁))
  have t₂ := ((hmon.comp_right ((lift (𝟙 _) (SSet.const b) ≫ TN) ≫ V.hom ≫ S₂.hom)).comp_left
    q₁.hom)
  have t₃ := ((areNaturallyEquivalent_tensor_const_const hTN a b).comp_left q.hom).comp_right S.hom
  have t₄ := hq.comp_right ((lift (𝟙 _) (SSet.const a) ≫ TN) ≫
    (lift (𝟙 _) (SSet.const b) ≫ TN) ≫ V.hom ≫ S₂.hom)
  have t₅ := hS.comp_left (q.hom ≫ (lift (𝟙 _) (SSet.const a) ≫ TN) ≫
    lift (𝟙 _) (SSet.const b) ≫ TN)
  simp only [Category.assoc] at t₁ t₂ t₃ t₄ t₅ ⊢
  exact (((t₁.trans t₂).trans t₄).trans t₅).trans t₃

end LanglandsTheory
