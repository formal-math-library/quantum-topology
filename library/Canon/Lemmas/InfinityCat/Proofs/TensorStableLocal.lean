import Canon.InfinityCat.IdempotentPresentable
import Canon.Lemmas.InfinityCat.Proofs.TensorStableConditions
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.SuspensionCriterion

/-!
# Stable presentable categories are the local objects of an idempotent stable pair

Let `D` be presentable and stable and `s` an object of `D` evaluation at which identifies the
colimit-preserving functors from `D` to every stable presentable category with its objects, as for
the sphere in spectra.  Then a presentable `C` is stable exactly when `x ↦ P (x, s)` is an
equivalence from `C` to its tensor product with `D`; in particular `(D, s)` is idempotent (Lurie,
*Higher algebra*, Proposition 4.8.2.18 and its proof).

## Main results

* `InfinityCat.isStableCategory_iff_isEquivalence_lift_const_comp`
* `InfinityCat.isIdempotentPresentable_of_evalAt`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D T : SSet.{u}} [Quasicategory D]

/-- A tensor product with a stable presentable category is stable. -/
theorem isStableCategory_of_tensor [Quasicategory C] [Quasicategory T] (hD : IsPresentable.{w} D)
    (hDs : IsStableCategory D) (hT : IsPresentable.{w} T) {P : C ⊗ D ⟶ T}
    (hP : IsPresentableTensorProduct.{w} P) : IsStableCategory T :=
  have ⟨h₀, h₁, h₂⟩ := suspensionConditions_of_tensor hT hD hDs hP
  isStableCategory_of_suspension h₀ (fun g => h₁ g) h₂

/-- **A presentable category is stable exactly when it is local.** -/
theorem isStableCategory_iff_isEquivalence_lift_const_comp [Quasicategory C] [Quasicategory T]
    (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D) (hDs : IsStableCategory D)
    (hT : IsPresentable.{w} T) {s : D _⦋0⦌}
    (hev : ∀ (E : SSet.{u}) [Quasicategory E], IsPresentable.{w} E → IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} D E).ι ≫ evalAt E s))
    {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P) :
    IsStableCategory C ↔ IsEquivalence (lift (𝟙 C) (SSet.const s) ≫ P) := by
  have hTs := isStableCategory_of_tensor hD hDs hT hP
  refine ⟨fun hCs => isEquivalence_lift_const_comp_tensor hP hC (hev C hC hCs) (hev T hT hTs),
    fun hj => ?_⟩
  obtain ⟨-, -, G, h₁, h₂⟩ := hj
  exact isStableCategory_of_isEquivalence (F := G)
    ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩ hTs

/-- **The stable pair is idempotent.** -/
theorem isIdempotentPresentable_of_evalAt (hD : IsPresentable.{w} D) (hDs : IsStableCategory D)
    {s : D _⦋0⦌}
    (hev : ∀ (E : SSet.{u}) [Quasicategory E], IsPresentable.{w} E → IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} D E).ι ≫ evalAt E s))
    (hex : ∃ (T : SSet.{u}) (P : D ⊗ D ⟶ T), IsPresentableTensorProduct.{w} P) :
    IsIdempotentPresentable.{w} D s := by
  refine ⟨⟨inferInstance, hD⟩, hex, fun T P hP => ?_⟩
  obtain ⟨hTq, hT⟩ := hP.1
  have key : ∀ Q : D ⊗ D ⟶ T, IsPresentableTensorProduct.{w} Q →
      IsEquivalence (lift (𝟙 D) (SSet.const s) ≫ Q) := fun Q hQ =>
    (isStableCategory_iff_isEquivalence_lift_const_comp hD hD hDs hT hev hQ).1 hDs
  refine ⟨?_, key P hP⟩
  have h := key _ hP.braiding_comp
  rwa [← Category.assoc, show lift (𝟙 D) (SSet.const s) ≫ (β_ D D).hom =
    lift (SSet.const s) (𝟙 D) by ext : 1 <;> simp] at h

end InfinityCat
