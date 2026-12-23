/-
Module modifications are detected at a generator.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# Module modifications are detected at a generator

Let `θ` and `θ'` be module transformations between linear module 2-functors with equivalences as
components, whose source kills no nonzero 1-morphism and whose target keeps objects with simple
identity simple.  A module modification `θ ⟶ θ'` that is zero at a generator is zero.

* `HigherFusion.Reduction.isEquivalence_precomp`: precomposition with an equivalence.
* `HigherFusion.Reduction.eq_zero_of_app_eq_zero`: detection.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M}

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- Precomposition with an equivalence is an equivalence of categories. -/
theorem isEquivalence_precomp {x y z : M} {f : x ⟶ y} (hf : IsEquivalence f) :
    (precomp z f).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence
    z).isEquivalence_functor

variable [IsAlgClosed k] (hM : IsFiniteSemisimpleTwoCategory M k) [A.IsLinear k] {J : M}
  (hgen : ∀ m : M, ¬ IsZero (𝟙 m) → ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ IsZero f)

include hM hgen in
/-- **A module modification that is zero at a generator is zero.** -/
theorem eq_zero_of_app_eq_zero {F G : ModuleTwoFunctor A A} [F.toPseudofunctor.IsLinear k]
    (hF : ∀ {x y : M} (f : x ⟶ y), IsZero (F.map f) → IsZero f)
    (hG : ∀ x : M, Simple (𝟙 x) → Simple (𝟙 (G.obj x)))
    {θ θ' : F ⟶ G} (hθ : ∀ m, IsEquivalence (θ.trans.app m))
    (hθ' : ∀ m, IsEquivalence (θ'.trans.app m)) (Γ : θ ⟶ θ') (h : Γ.1.as.app J = 0) (m : M) :
    Γ.1.as.app m = 0 := by
  have hact (c : C) : Γ.1.as.app (A.actObj c J) = 0 := by
    obtain ⟨e, he⟩ := F.χ_isEquivalence (c, J)
    have hχ : IsEquivalence (F.χApp c J) := by
      change IsEquivalence (F.χ.app (c, J))
      rw [← he]
      exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    refine hχ.whiskerLeft_injective ((cancel_mono (θ'.comparison c J).hom).1 ?_)
    rw [whiskerLeft_zero k, zero_comp, Γ.2 c J, h]
    change _ ≫ A.actHom₂ (𝟙 (𝟙 c)) 0 ▷ _ = 0
    rw [ModuleTwoFunctor.actHom₂_zero k A, zero_whiskerRight k, comp_zero]
  have hnat {x y : M} (f : x ⟶ y) (hx : Γ.1.as.app x = 0) :
      F.map f ◁ Γ.1.as.app y = 0 := by
    refine (cancel_mono (θ'.trans.naturality f).hom).1 ?_
    rw [Γ.1.as.naturality f, hx, zero_whiskerRight k, comp_zero, zero_comp]
  have hsimple (x : M) (hx : Simple (𝟙 x)) {φ : F ⟶ G} (hφ : IsEquivalence (φ.trans.app x)) :
      Simple (φ.trans.app x) := by
    have := isEquivalence_precomp (z := G.obj x) hφ
    have := hG x hx
    have : Simple ((precomp (G.obj x) (φ.trans.app x)).obj (𝟙 (G.obj x))) := simple_obj _ _
    exact @Simple.of_iso _ _ _ _ _ this (ρ_ (φ.trans.app x)).symm
  obtain ⟨D⟩ := exists_simpleSummands hM m
  have hi (i : Fin D.n) : Γ.1.as.app (D.obj i) = 0 := by
    by_contra hne
    have hs := D.simple i
    obtain ⟨c, f, hf⟩ := hgen (D.obj i) (Simple.not_isZero _)
    have := hsimple _ hs (hθ _)
    have := hsimple _ hs (hθ' _)
    have := (hM.isFiniteSemisimple _ _).isIso_of_ne_zero hne
    have h0 := hnat f (hact c)
    have hz : IsZero (F.map f ≫ θ'.trans.app (D.obj i)) := by
      rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, ← IsIso.inv_hom_id (Γ.1.as.app (D.obj i)),
        whiskerLeft_comp, h0, comp_zero]
    obtain ⟨g, ⟨η⟩, -⟩ := hθ' (D.obj i)
    exact hf (hF f (((isZero_comp_left k hz g).of_iso
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ η ≪≫ (α_ _ _ _).symm))))
  have hρι (i : Fin D.n) : F.map (D.ρ i ≫ D.ι i) ◁ Γ.1.as.app m = 0 := by
    have h1 : (F.map (D.ρ i) ≫ F.map (D.ι i)) ◁ Γ.1.as.app m = 0 := by
      rw [comp_whiskerLeft, hnat (D.ι i) (hi i), whiskerLeft_zero k, zero_comp, comp_zero]
    rw [← cancel_mono ((F.mapComp (D.ρ i) (D.ι i)).hom ▷ _), whisker_exchange, h1, comp_zero,
      zero_comp]
  have hid : F.map (𝟙 m) ◁ Γ.1.as.app m = 0 := by
    have := Pseudofunctor.IsLinear.additive (k := k) (F := F.toPseudofunctor) m m
    let i' (i : Fin D.n) : D.ρ i ≫ D.ι i ⟶ 𝟙 m := D.bicone.ι i ≫ D.ptIso.hom
    let p' (i : Fin D.n) : 𝟙 m ⟶ D.ρ i ≫ D.ι i := D.ptIso.inv ≫ D.bicone.π i
    have htot : ∑ i, p' i ≫ i' i = 𝟙 (𝟙 m) := by
      calc _ = D.ptIso.inv ≫ (∑ i, D.bicone.π i ≫ D.bicone.ι i) ≫ D.ptIso.hom := by
            simp [p', i', Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [IsBilimit.total D.isBilimit]; simp
    have hF1 : ∑ i, F.map₂ (p' i) ≫ F.map₂ (i' i) = 𝟙 (F.map (𝟙 m)) := by
      simp only [← PrelaxFunctor.map₂_comp]
      rw [← F.map₂_id, ← htot]
      exact ((F.mapFunctor m m).map_sum _ _).symm
    have : 𝟙 (F.map (𝟙 m) ≫ θ'.trans.app m) =
        ∑ i, (F.map₂ (p' i) ≫ F.map₂ (i' i)) ▷ θ'.trans.app m := by
      have := postcomp_additive k (F.obj m) (θ'.trans.app m)
      change _ = ∑ i, (postcomp _ (θ'.trans.app m)).map (F.map₂ (p' i) ≫ F.map₂ (i' i))
      rw [← Functor.map_sum, hF1, CategoryTheory.Functor.map_id]
      rfl
    rw [← Category.comp_id (F.map (𝟙 m) ◁ Γ.1.as.app m), this, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [comp_whiskerRight, ← Category.assoc, whisker_exchange, Category.assoc, hρι i, zero_comp,
      comp_zero]
  have hcancel : ((F.mapId m).hom ▷ θ.trans.app m ≫ (λ_ _).hom) ≫ Γ.1.as.app m = 0 := by
    rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc, hid, zero_comp]
  exact (cancel_epi ((F.mapId m).hom ▷ θ.trans.app m ≫ (λ_ _).hom)).1
    (hcancel.trans comp_zero.symm)

end HigherFusion.Reduction
