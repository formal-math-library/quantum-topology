/-
Transformations that are equivalences at objects that cover.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Restriction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Family

/-!
# Equivalences at covering objects

A transformation whose components at given objects are equivalences has equivalences as components
at all objects that the given ones cover.

## Main results

* `FurtherProofs.EmergentFermions.isEquivalence_app_of_cover`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [∀ a b : N, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : N, Linear k (a ⟶ b)]
  [LocallyLinear k N] {ι : Type*} {R : ι → M} {F F' : M ⥤ᵖ N}

include k

section Whisker

variable {X : M} (c : ObjectCover R X) (hc : c.Splits F') (θ : F ⟶ F')
  (hθ : ∀ i, Bicategory.IsEquivalence (θ.app (R i)))

include c hc hθ

/-- Whiskering with a component at a covered object is injective. -/
theorem whiskerLeft_app_injective {T : N} {g h : F'.obj X ⟶ T} {μ μ' : g ⟶ h}
    (e : θ.app X ◁ μ = θ.app X ◁ μ') : μ = μ' := by
  refine c.hom_ext k hc fun i => ?_
  obtain ⟨w, -, ⟨ε⟩⟩ := hθ (c.obj i)
  refine eq_of_whiskerLeft ε ?_
  rw [← cancel_mono (pointConj θ (c.point i) h).hom, pointConj_natural, pointConj_natural, e]

/-- Whiskering with a component at a covered object is surjective. -/
theorem exists_whiskerLeft_app_eq (hc' : c.Splits F) {T : N} {g h : F'.obj X ⟶ T}
    (ν : θ.app X ≫ g ⟶ θ.app X ≫ h) : ∃ μ : g ⟶ h, θ.app X ◁ μ = ν := by
  have hs {i : ι} (x : R i ⟶ X) : ∃ μ : F'.map x ≫ g ⟶ F'.map x ≫ h, θ.app (R i) ◁ μ =
      (pointConj θ x g).hom ≫ F.map x ◁ ν ≫ (pointConj θ x h).inv := by
    obtain ⟨w, ⟨u⟩, ⟨ε⟩⟩ := hθ i
    exact (precompEquivalenceOfIso u ε T).functor.map_surjective _
  choose μ hμ using @hs
  obtain ⟨m, hm⟩ := c.exists_lift (F := F') (w := μ) (fun {i x y} η => by
      obtain ⟨w, -, ⟨ε⟩⟩ := hθ i
      refine eq_of_whiskerLeft ε ?_
      have e (k : F'.obj X ⟶ T) : θ.app (R i) ◁ F'.map₂ η ▷ k ≫ (pointConj θ y k).hom =
          (pointConj θ x k).hom ≫ F.map₂ η ▷ (θ.app X ≫ k) := by
        have hn : θ.app (R i) ◁ F'.map₂ η ≫ (θ.naturality y).inv =
            (θ.naturality x).inv ≫ F.map₂ η ▷ θ.app X := by
          rw [Iso.comp_inv_eq, Category.assoc, θ.naturality_naturality, Iso.inv_hom_id_assoc]
        simp only [pointConj, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hn]
        simp
      rw [← cancel_mono (pointConj θ y h).hom]
      simp only [Bicategory.whiskerLeft_comp, Category.assoc, hμ, Iso.inv_hom_id,
        Category.comp_id, e, Iso.inv_hom_id_assoc, reassoc_of% (e g), whisker_exchange])
    (fun {i j} a x => by
      obtain ⟨w, -, ⟨ε⟩⟩ := hθ i
      suffices H : F'.map a ◁ μ x ≫ (α_ _ _ _).inv ≫ (F'.mapComp a x).inv ▷ h =
          ((α_ _ _ _).inv ≫ (F'.mapComp a x).inv ▷ g) ≫ μ (a ≫ x) by
        rw [← cancel_mono ((α_ _ _ _).inv ≫ (F'.mapComp a x).inv ▷ h)]
        simp only [Category.assoc, H]
        simp
      refine eq_of_whiskerLeft ε ?_
      have hn : (θ.naturality (a ≫ x)).inv =
          θ.app (R i) ◁ (F'.mapComp a x).hom ≫ (α_ _ _ _).inv ≫ (θ.naturality a).inv ▷ F'.map x ≫
            (α_ _ _ _).hom ≫ F.map a ◁ (θ.naturality x).inv ≫ (α_ _ _ _).inv ≫
              (F.mapComp a x).inv ▷ θ.app X := by
        rw [← cancel_epi (θ.naturality (a ≫ x)).hom, Iso.hom_inv_id,
          reassoc_of% (θ.naturality_comp a x)]
        simp [← Bicategory.whiskerLeft_comp_assoc]
      have e (k : F'.obj X ⟶ T) :
          θ.app (R i) ◁ ((α_ _ _ _).inv ≫ (F'.mapComp a x).inv ▷ k) ≫
            (pointConj θ (a ≫ x) k).hom =
          (α_ _ _ _).inv ≫ (θ.naturality a).inv ▷ (F'.map x ≫ k) ≫ (α_ _ _ _).hom ≫
            F.map a ◁ (pointConj θ x k).hom ≫ (α_ _ _ _).inv ≫
              (F.mapComp a x).inv ▷ (θ.app X ≫ k) := by
        simp only [pointConj, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, hn,
          comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
          ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
          id_whiskerRight, Category.id_comp]
        bicategory
      rw [← cancel_mono (pointConj θ (a ≫ x) h).hom, Bicategory.whiskerLeft_comp,
        Category.assoc, e, Bicategory.whiskerLeft_comp, Category.assoc, hμ]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [reassoc_of% (e g), ← whisker_exchange, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc, associator_naturality_right_assoc,
        ← Bicategory.whiskerLeft_comp_assoc (F.map a), hμ, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Bicategory.whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc]) k hc
  refine ⟨m, c.hom_ext k hc' fun i => ?_⟩
  rw [← cancel_epi (pointConj θ (c.point i) g).hom, ← pointConj_natural, hm, hμ]
  simp

end Whisker

/-- A transformation with equivalences at objects that cover has them everywhere. -/
theorem isEquivalence_app_of_cover (hR : ∀ X, ∃ c : ObjectCover R X, c.Splits F ∧ c.Splits F')
    (hN : ∀ a b : N, IsIdempotentComplete (a ⟶ b)) [∀ a b : N, HasFiniteBiproducts (a ⟶ b)]
    (θ : F ⟶ F') (hθ : ∀ i, Bicategory.IsEquivalence (θ.app (R i))) (X : M) :
    Bicategory.IsEquivalence (θ.app X) := by
  obtain ⟨c, hc, hc'⟩ := hR X
  choose w u ε using hθ
  -- the identity is a retract of a 1-morphism through `θ`
  let S (n : c.index) : F'.obj X ⟶ F.obj X := F'.map (c.back n) ≫ w _ ≫ F.map (c.point n)
  let e (n : c.index) : θ.app X ≫ S n ≅ F.map (c.back n ≫ c.point n) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality (c.back n)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (u _).some.symm _ ≪≫ λ_ _) ≪≫
        (F.mapComp (c.back n) (c.point n)).symm
  let i : 𝟙 (F.obj X) ⟶ θ.app X ≫ ⨁ S :=
    ∑ n, ((F.mapId X).inv ≫ F.map₂ (c.sec n) ≫ (e n).inv) ≫ θ.app X ◁ biproduct.ι S n
  let p : θ.app X ≫ ⨁ S ⟶ 𝟙 (F.obj X) :=
    ∑ n, θ.app X ◁ biproduct.π S n ≫ (e n).hom ≫ F.map₂ (c.ret n) ≫ (F.mapId X).hom
  have hip : i ≫ p = 𝟙 _ := by
    have h (n : c.index) : ((F.mapId X).inv ≫ F.map₂ (c.sec n) ≫ (e n).inv) ≫
        (e n).hom ≫ F.map₂ (c.ret n) ≫ (F.mapId X).hom =
          (F.mapId X).inv ≫ F.map₂ (c.part n) ≫ (F.mapId X).hom := by simp
    refine (sum_whiskerLeft_biproduct k (θ.app X) S _ _).trans ?_
    simp only [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
    rw [show ∑ n, F.map₂ (c.part n) = 𝟙 _ from hc]
    simp
  have hθ (i : ι) : Bicategory.IsEquivalence (θ.app (R i)) := ⟨w i, u i, ε i⟩
  have inj {T : N} {g h : F'.obj X ⟶ T} {μ μ' : g ⟶ h} (e : θ.app X ◁ μ = θ.app X ◁ μ') :
      μ = μ' := whiskerLeft_app_injective k c hc' θ hθ e
  have surj {T : N} {g h : F'.obj X ⟶ T} (ν : θ.app X ≫ g ⟶ θ.app X ≫ h) :
      ∃ μ : g ⟶ h, θ.app X ◁ μ = ν := exists_whiskerLeft_app_eq k c hc' θ hθ hc ν
  obtain ⟨q, hq⟩ := surj (p ≫ i)
  have hqq : q ≫ q = q := inj (by
    rw [Bicategory.whiskerLeft_comp, hq, Category.assoc, reassoc_of% hip])
  obtain ⟨g, j, s, hjs, hsj⟩ := (hN _ _).idempotents_split _ q hqq
  let v : 𝟙 (F.obj X) ≅ θ.app X ≫ g :=
    { hom := i ≫ θ.app X ◁ s
      inv := θ.app X ◁ j ≫ p
      hom_inv_id := by
        rw [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, hsj, hq]
        simp [hip]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc p, ← hq, ← Bicategory.whiskerLeft_comp,
          ← Bicategory.whiskerLeft_comp, ← hsj, Category.assoc, hjs, Category.comp_id,
          hjs, Bicategory.whiskerLeft_id] }
  let d : θ.app X ≫ g ≫ θ.app X ≅ θ.app X ≫ 𝟙 (F'.obj X) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso v.symm _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  obtain ⟨a, ha⟩ := surj d.hom
  obtain ⟨b, hb⟩ := surj d.inv
  exact ⟨g, ⟨v⟩, ⟨⟨a, b, inj (by simp [ha, hb]), inj (by simp [ha, hb])⟩⟩⟩

end FurtherProofs.EmergentFermions

end
