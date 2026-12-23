import Canon.Lemmas.FurtherTheory.RelativeTensor.RightMultiplication

/-!
# Monoidal functors and tensor products

A monoidal functor `f` sends a tensor product `x ⊗ y` to `f x ⊗ f y`, naturally in both variables.

## Main results

* `FurtherTheory.areNaturallyEquivalent_tensor_map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **Monoidal functors preserve tensor products**, up to natural equivalence. -/
theorem areNaturallyEquivalent_tensor_map (hf : IsMonoidalFunctor p q f)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hT : IsMonoidalProduct p T)
    {T' : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶ deltaUnderlying 1 q}
    (hT' : IsMonoidalProduct q T')
    {f₁ : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q}
    (h₁ : f₁ ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 p).ι ≫ f) :
    AreNaturallyEquivalent (T ≫ f₁) ((f₁ ⊗ₘ f₁) ≫ T') := by
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, hη, hε, hG⟩ := hT
  obtain ⟨hq, F₀', F₁', D', G', hF₀', hF₁', hD', hη', hε', hG'⟩ := hT'
  have hqc := hq.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  have := hqc.1
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre q t
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre _ _
  have hf₀ : f ≫ q = p ≫ 𝟙 _ := hf.1.trans (Category.comp_id p).symm
  have h₂ : fibreMap f hf.1 (NDelta.pt fun _ => ⦋2⦌) ≫ (fibre q _).ι = (fibre p _).ι ≫ f :=
    Subcomplex.lift_ι _ _
  have k₀ := UnitBar.areNaturallyEquivalent_transport hqc hf₀ hf.2 rfl hF₀ hF₀' h₂ h₁
  have k₁ := UnitBar.areNaturallyEquivalent_transport hqc hf₀ hf.2 rfl hF₁ hF₁' h₂ h₁
  have kD := UnitBar.areNaturallyEquivalent_transport hqc hf₀ hf.2 rfl hD hD' h₂ h₁
  have e' : AreNaturallyEquivalent D' (lift F₀' F₁' ≫ T') := by
    have h := (hη'.comp_right D').trans (by
      rw [Category.assoc]
      exact hG'.comp_left (lift F₀' F₁'))
    rwa [Category.id_comp] at h
  have e₂ : AreNaturallyEquivalent (fibreMap f hf.1 (NDelta.pt fun _ => ⦋2⦌) ≫ lift F₀' F₁')
      (lift F₀ F₁ ≫ (f₁ ⊗ₘ f₁)) := by
    rw [comp_lift, lift_map]
    exact InfinityCat.Operators.areNaturallyEquivalent_lift k₀ k₁
  have e₃ := (hG.symm.comp_right f₁).trans (by
    rw [Category.assoc]
    exact kD.symm.comp_left G)
  have e₄ := ((e'.comp_left (fibreMap f hf.1 (NDelta.pt fun _ => ⦋2⦌))).trans (by
    rw [← Category.assoc]
    exact e₂.comp_right T')).comp_left G
  have e₅ := hε.comp_right ((f₁ ⊗ₘ f₁) ≫ T')
  simp only [Category.assoc, Category.id_comp] at e₃ e₄ e₅
  exact e₃.trans (e₄.trans e₅)

end FurtherTheory
