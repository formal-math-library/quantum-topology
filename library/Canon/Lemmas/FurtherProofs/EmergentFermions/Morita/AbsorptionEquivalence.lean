/-
A criterion for a pseudofunctor to be an equivalence of bicategories.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreSplit

/-!
# Recognising an equivalence of bicategories by absorption

Let `Φ` and `Ξ` be pseudofunctors in opposite directions between bicategories, with natural
1-morphisms from both composites to the identity that agree on images.  If they have sections, and
idempotent 2-morphisms and separable monads split, then `Φ` is an equivalence.

## Main results

* `FurtherProofs.EmergentFermions.isEquivalence_of_absorption`
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- **Recognising an equivalence by absorption.** -/
theorem isEquivalence_of_absorption (Φ : C ⥤ᵖ D) (Ξ : D ⥤ᵖ C) (lam : ∀ T, Φ.obj (Ξ.obj T) ⟶ T)
    (n : ∀ {S T : D} (t : S ⟶ T), Φ.map (Ξ.map t) ≫ lam T ≅ lam S ≫ t)
    (hn : ∀ {S T : D} {t t' : S ⟶ T} (γ : t ⟶ t'),
      Φ.map₂ (Ξ.map₂ γ) ▷ lam T ≫ (n t').hom = (n t).hom ≫ lam S ◁ γ)
    (κ : ∀ c, Ξ.obj (Φ.obj c) ⟶ c)
    (ν : ∀ {a b : C} (f : a ⟶ b), Ξ.map (Φ.map f) ≫ κ b ≅ κ a ≫ f)
    (hν : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g),
      Ξ.map₂ (Φ.map₂ η) ▷ κ b ≫ (ν g).hom = (ν f).hom ≫ κ a ◁ η)
    (e : ∀ c, lam (Φ.obj c) ≅ Φ.map (κ c))
    (he : ∀ {a b : C} (f : a ⟶ b),
      (n (Φ.map f)).hom ≫ (e a).hom ▷ Φ.map f ≫ (Φ.mapComp (κ a) f).inv =
        Φ.map (Ξ.map (Φ.map f)) ◁ (e b).hom ≫ (Φ.mapComp _ (κ b)).inv ≫ Φ.map₂ (ν f).hom)
    (hκ : ∀ c, ∃ (κ' : c ⟶ Ξ.obj (Φ.obj c)) (i : 𝟙 c ⟶ κ' ≫ κ c) (p : κ' ≫ κ c ⟶ 𝟙 c),
      i ≫ p = 𝟙 (𝟙 c))
    (hl : ∀ T, ∃ (l' : T ⟶ Φ.obj (Ξ.obj T)) (adj : Bicategory.Adjunction (lam T) l')
      (s : 𝟙 T ⟶ l' ≫ lam T), s ≫ adj.counit = 𝟙 (𝟙 T))
    (hC : ∀ a b : C, IsIdempotentComplete (a ⟶ b)) (hD : ∀ S T : D, IsIdempotentComplete (S ⟶ T))
    (hsplit : SeparableMonadsSplit C) : Φ.IsEquivalence := by
  choose κ' i p hip using hκ
  let r (c : C) : PointRetraction (Ξ.obj (Φ.obj c)) c := ⟨κ c, κ' c, i c, p c, hip c⟩
  have h (a b : C) : (Φ.mapFunctor a b).IsEquivalence := by
    have h1 : (Φ.mapFunctor a b).Faithful := ⟨fun {f g η θ} h => by
      have h' : Φ.map₂ η = Φ.map₂ θ := h
      refine (r a).whiskerLeft_injective ((cancel_epi (ν f).hom).1 ?_)
      exact (hν η).symm.trans (h' ▸ hν θ)⟩
    have hu {f g : a ⟶ b} (γ : Φ.map f ⟶ Φ.map g) :
        Φ.map₂ ((ν f).inv ≫ Ξ.map₂ γ ▷ κ b ≫ (ν g).hom) =
          (Φ.mapComp (κ a) f).hom ≫ Φ.map (κ a) ◁ γ ≫ (Φ.mapComp (κ a) g).inv := by
      rw [← cancel_epi (Φ.map₂ (ν f).hom), ← Φ.map₂_comp, Iso.hom_inv_id_assoc, Φ.map₂_comp,
        Φ.map₂_whisker_right, ← cancel_epi (Φ.mapComp (Ξ.map (Φ.map f)) (κ b)).inv,
        ← cancel_epi (Φ.map (Ξ.map (Φ.map f)) ◁ (e b).hom), ← reassoc_of% he f]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [whisker_exchange_assoc, ← he g, reassoc_of% hn γ, ← whisker_exchange_assoc]
    have h2 : (Φ.mapFunctor a b).Full := ⟨fun γ => Φ.exists_map₂_eq_of_left (r a) γ (hu γ)⟩
    have := hC a b
    have : (Φ.mapFunctor a b).EssSurj := TensorCat.MoritaCentre.essSurj_of_retract _ fun t => by
      let ret : Retract (𝟙 (Φ.obj a)) (Φ.map (κ' a) ≫ Φ.map (κ a)) :=
        { i := (Φ.mapId a).inv ≫ Φ.map₂ (i a) ≫ (Φ.mapComp _ _).hom
          r := (Φ.mapComp _ _).inv ≫ Φ.map₂ (p a) ≫ (Φ.mapId a).hom
          retract := by simp [← Φ.map₂_comp_assoc, hip a] }
      let R := (Retract.ofIso (λ_ t).symm).trans ((ret.map (postcomp (Φ.obj a) t)).trans
        (Retract.ofIso (α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso (e a).symm _ ≪≫
          (n t).symm ≪≫ whiskerLeftIso _ (e b) ≪≫ (Φ.mapComp _ _).symm) ≪≫
            (Φ.mapComp _ _).symm)))
      exact ⟨κ' a ≫ Ξ.map t ≫ κ b, R.i, R.r, R.retract⟩
    exact { }
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor Φ (fun T => ?_) h
  obtain ⟨l', adj, s, hs⟩ := hl T
  obtain ⟨b, ⟨E⟩⟩ := FarTopology.Fusion.exists_equivalence_of_splitCounit_of_essImage Φ hsplit hD
    adj hs (Functor.EssSurj.mem_essImage (F := Φ.mapFunctor _ _) _)
  exact ⟨b, E.hom, E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

end FurtherProofs.EmergentFermions
