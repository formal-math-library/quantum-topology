import Canon.InfinityCat.PresentableTensorProduct
import Canon.Lemmas.InfinityCat.Proofs.TensorSuspension
import Canon.Lemmas.InfinityCat.Proofs.TensorStableUnit
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# Tensor products with a stable presentable infinity-category

Let `D` be presentable and stable and let `P : C × D ⟶ T` exhibit a tensor product.  Then `T` has
a zero object, cofibres and an invertible suspension: these are the conditions for stability.

## Main results

* `InfinityCat.suspensionConditions_of_tensor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D T : SSet.{u}}

/-- **A tensor product with a stable presentable category has a zero object, cofibres and an
invertible suspension.** -/
theorem suspensionConditions_of_tensor [Quasicategory C] [Quasicategory D] [Quasicategory T]
    (hT : IsPresentable.{w} T) (hD : IsPresentable.{w} D) (hDs : IsStableCategory D)
    {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P) :
    (∃ z, IsZeroVertex T z) ∧
      (∀ ⦃x'' x : T _⦋0⦌⦄ (g'' : Edge x'' x), ∃ (y'' y : T _⦋0⦌) (f'' : Edge x'' y'')
        (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
        (τ₂ : Edge.CompStruct g'' f h), IsZeroVertex T y'' ∧ IsPushoutSquare τ₁ τ₂) ∧
      IsEquivalence ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)) := by
  obtain ⟨R, hR, he⟩ := hP.2.2 T inferInstance hT
  have hcD := fun (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) => hD.hasColimitsOfShape hK
  have hcT := fun (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) => hT.hasColimitsOfShape hK
  obtain ⟨z₀, hz₀⟩ := hDs.exists_zero
  obtain ⟨z, hz⟩ : ∃ z, IsHomInitial T z := by
    let O : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
    have : ∀ n, IsEmpty (O.obj n) := fun n => ⟨fun x => x.2⟩
    obtain ⟨z, hz⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1
      (hcT O fun _ => inferInstance)
    exact ⟨z, hz.isHomInitial⟩
  have hT₀ : ∃ z, IsZeroVertex T z :=
    ⟨z, hz, isHomTerminal_of_biCocontinuousRestriction hP.2.1 hR he hz₀ hz⟩
  exact ⟨hT₀, fun _ _ g'' => exists_cofiber_of_hasColimitsOfShape
      (hcT _ fun _ => inferInstance) hT₀ g'',
    isEquivalence_suspensionCorner_of_tensor hP.2.1 hcD hcT hDs.exists_zero
      (isEquivalence_suspensionLastCorner hDs) hR he⟩

end InfinityCat
