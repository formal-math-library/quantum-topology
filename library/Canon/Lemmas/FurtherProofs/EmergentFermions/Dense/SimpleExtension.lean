/-
Pseudofunctors on simple objects extend.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.LocalInverse
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingSum

/-!
# Extension of pseudofunctors from simple objects

Let `H : B ⥤ᵖ M` be an equivalence on every category of 1-morphisms, to a finite semisimple
2-category. If `H` meets all simple objects, then every linear pseudofunctor from `B` to a finite
semisimple 2-category extends along `H`.

## Main results

* `FurtherProofs.EmergentFermions.exists_pseudofunctor_of_covered`: extension along a local
  equivalence, if all objects have covered readings.
* `FurtherProofs.EmergentFermions.exists_pseudofunctor_of_simples`: extension from simple objects.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits HigherFusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {B : Type u₃} [Bicategory.{w₃, v₃} B] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

/-- Every object of a finite semisimple 2-category is a direct sum of given objects to which all
simple ones are equivalent. -/
theorem exists_familyDirectSum_of_simple [IsAlgClosed k] [IsLocallyAdditive M]
    (hM : IsFiniteSemisimpleTwoCategory M k) {ι : Type u₃} {R : ι → M}
    (hR : ∀ X : M, Simple (𝟙 X) → ∃ i, Nonempty (Bicategory.Equivalence X (R i))) (X : M) :
    ∃ (n : ℕ) (r : Fin n → ι) (S : FamilyDirectSum fun i => R (r i)), S.pt = X := by
  obtain ⟨S⟩ := exists_simpleSummands hM X
  choose r e using fun i => hR (S.obj i) (S.simple i)
  let e i := (e i).some
  let m (i : Fin S.n) : S.ρ i ≫ S.ι i ≅ (S.ρ i ≫ (e i).hom) ≫ (e i).inv ≫ S.ι i :=
    whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (e i).unit _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm
  let c (i j : Fin S.n) : ((e i).inv ≫ S.ι i) ≫ S.ρ j ≫ (e j).hom ≅
      (e i).inv ≫ (S.ι i ≫ S.ρ j) ≫ (e j).hom :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm
  refine ⟨S.n, r,
    { pt := X
      π := fun i => S.ρ i ≫ (e i).hom
      incl := fun i => (e i).inv ≫ S.ι i
      unit := fun i => c i i ≪≫ whiskerLeftIso _ (whiskerRightIso (S.unit i) _ ≪≫ λ_ _) ≪≫
        (e i).counit
      orth := fun {i j} h => (isZero_comp_of_right _ (isZero_comp_of_left (S.orth i j h) _)).of_iso
        (c i j)
      split := fun i => S.ptIso.inv ≫ S.bicone.π i ≫ (m i).hom
      merge := fun i => (m i).inv ≫ S.bicone.ι i ≫ S.ptIso.hom
      merge_split := fun i => by simp
      total := ?_ }, rfl⟩
  have h := S.ptIso.inv ≫= IsBilimit.total S.isBilimit =≫ S.ptIso.hom
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp,
    Iso.inv_hom_id] at h
  simpa using h

variable [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- Extension along a local equivalence on whose values all objects have covered readings. -/
theorem exists_pseudofunctor_of_covered (hD : IsFiniteSemisimpleTwoCategory D k) (H : B ⥤ᵖ M)
    [∀ a b : B, (H.mapFunctor a b).IsEquivalence] (hH : H.LocallyLinear k) (K : B ⥤ᵖ D)
    (hK : K.LocallyLinear k)
    (hM : ∀ O : ObjectFunctor H.obj D, (∀ i j, (O.map i j).Additive) →
      (∀ i j, (O.map i j).Linear k) →
        ∀ X : M, ∃ P : Reading O, P.IsCovered ∧ Nonempty (Bicategory.Equivalence X P.obj)) :
    ∃ (G : M ⥤ᵖ D) (τ : K ⟶ H.comp G), G.LocallyLinear k ∧
      ∀ b, Bicategory.IsEquivalence (τ.app b) := by
  obtain ⟨O, hO, hO', τ, hτ⟩ := exists_localInverse k H hH K hK
  have := hD.hasFiniteDirectSums
  obtain ⟨G, σ, hG, hσ⟩ := exists_extension_of_covered k O hO hO'
    (fun a b => (hD.isFiniteSemisimple a b).1.toIsIdempotentComplete) (hM O hO hO')
  exact ⟨G, τ ≫ σ, hG, fun b => (hτ b).comp (hσ b)⟩

/-- **Pseudofunctors extend from simple objects.** -/
theorem exists_pseudofunctor_of_simples [IsAlgClosed k] (hM : IsFiniteSemisimpleTwoCategory M k)
    (hD : IsFiniteSemisimpleTwoCategory D k) (H : B ⥤ᵖ M)
    [∀ a b : B, (H.mapFunctor a b).IsEquivalence] (hH : H.LocallyLinear k) (K : B ⥤ᵖ D)
    (hK : K.LocallyLinear k)
    (hall : ∀ X : M, Simple (𝟙 X) → ∃ b, Nonempty (Bicategory.Equivalence X (H.obj b))) :
    ∃ (G : M ⥤ᵖ D) (τ : K ⟶ H.comp G), G.LocallyLinear k ∧
      ∀ b, Bicategory.IsEquivalence (τ.app b) := by
  have := hM.hasFiniteDirectSums
  have := hD.hasFiniteDirectSums
  refine exists_pseudofunctor_of_covered hD H hH K hK fun O hO hO' X => ?_
  obtain ⟨n, r, S, rfl⟩ := exists_familyDirectSum_of_simple hM hall X
  obtain ⟨P, c, e, hc, hc', -⟩ := Reading.exists_covered hO S
  exact ⟨P, ⟨c, hc, hc'⟩, e⟩

end FurtherProofs.EmergentFermions

end
