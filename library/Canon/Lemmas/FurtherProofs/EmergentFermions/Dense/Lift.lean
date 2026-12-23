/-
2-morphisms and modifications from their values at the objects of a cover.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Cover
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality

/-!
# 2-morphisms from their values at a cover

2-morphisms out of a value `F X` are the natural families of 2-morphisms at the 1-morphisms from the
objects of a cover to `X`.  So invertible modifications extend from objects that cover.

## Main results

* `FurtherProofs.EmergentFermions.ObjectCover.exists_lift`
* `FurtherProofs.EmergentFermions.exists_isoFamily_of_cover`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {ι : Type*} {R : ι → M} {F : M ⥤ᵖ N}

namespace ObjectCover

variable {X : M} (c : ObjectCover R X) {T : N}

/-- The inclusion of the identity, after a 1-morphism. -/
theorem whiskerLeft_sec (i : c.index) {j : ι} (x : R j ⟶ X) :
    F.map x ◁ ((F.mapId X).inv ≫ F.map₂ (c.sec i) ≫ (F.mapComp _ _).hom) =
      (ρ_ _).hom ≫ F.map₂ ((ρ_ x).inv ≫ x ◁ c.sec i ≫ (α_ _ _ _).inv) ≫
        (F.mapComp (x ≫ c.back i) (c.point i)).hom ≫
          (F.mapComp x (c.back i)).hom ▷ F.map (c.point i) ≫ (α_ _ _ _).hom := by
  simp [Pseudofunctor.Whitehead.map₂_associator_inv',
    Pseudofunctor.Whitehead.map₂_rightUnitor_inv']

/-- The projection to the identity, after a 1-morphism. -/
theorem whiskerLeft_ret (i : c.index) {j : ι} (x : R j ⟶ X) :
    F.map x ◁ ((F.mapComp _ _).inv ≫ F.map₂ (c.ret i) ≫ (F.mapId X).hom) =
      (α_ _ _ _).inv ≫ (F.mapComp x (c.back i)).inv ▷ F.map (c.point i) ≫
        (F.mapComp (x ≫ c.back i) (c.point i)).inv ≫
          F.map₂ ((α_ _ _ _).hom ≫ x ◁ c.ret i ≫ (ρ_ x).hom) ≫ (ρ_ _).inv := by
  simp [Pseudofunctor.map₂_right_unitor]

variable {g h : F.obj X ⟶ T} {w : ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ g ⟶ F.map x ≫ h}
  (hw : ∀ {i : ι} {x y : R i ⟶ X} (η : x ⟶ y), F.map₂ η ▷ g ≫ w y = w x ≫ F.map₂ η ▷ h)

include hw in
/-- A natural family, carried from a point of a cover. -/
theorem whiskerLeft_spread (i : c.index) {j : ι} (x : R j ⟶ X)
    (hw' : (F.mapComp (x ≫ c.back i) (c.point i)).hom ▷ g ≫ (α_ _ _ _).hom ≫
        F.map (x ≫ c.back i) ◁ w (c.point i) =
      w ((x ≫ c.back i) ≫ c.point i) ≫ (F.mapComp (x ≫ c.back i) (c.point i)).hom ▷ h ≫
        (α_ _ _ _).hom) :
    F.map x ◁ c.spread F i (w (c.point i)) =
      F.map₂ ((ρ_ x).inv ≫ x ◁ c.part i ≫ (ρ_ x).hom) ▷ g ≫ w x := by
  set q := c.back i
  set p := c.point i
  calc F.map x ◁ c.spread F i (w p)
      = 𝟙 _ ⊗≫ (F.map x ◁ ((F.mapId X).inv ≫ F.map₂ (c.sec i) ≫ (F.mapComp _ _).hom)) ▷ g ⊗≫
          (F.map x ≫ F.map q) ◁ w p ⊗≫
            (F.map x ◁ ((F.mapComp _ _).inv ≫ F.map₂ (c.ret i) ≫ (F.mapId X).hom)) ▷ h ⊗≫
              𝟙 _ := by
        rw [spread]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ ((ρ_ x).inv ≫ x ◁ c.sec i ≫ (α_ _ _ _).inv) ▷ g ⊗≫
          (F.mapComp (x ≫ q) p).hom ▷ g ⊗≫
          ((F.mapComp x q).hom ▷ (F.map p ≫ g) ≫ (F.map x ≫ F.map q) ◁ w p ≫
            (F.mapComp x q).inv ▷ (F.map p ≫ h)) ⊗≫
          (F.mapComp (x ≫ q) p).inv ▷ h ⊗≫
            F.map₂ ((α_ _ _ _).hom ≫ x ◁ c.ret i ≫ (ρ_ x).hom) ▷ h ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_sec, whiskerLeft_ret]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ ((ρ_ x).inv ≫ x ◁ c.sec i ≫ (α_ _ _ _).inv) ▷ g ⊗≫
          ((F.mapComp (x ≫ q) p).hom ▷ g ≫ (α_ _ _ _).hom ≫ F.map (x ≫ q) ◁ w p) ⊗≫
          (F.mapComp (x ≫ q) p).inv ▷ h ⊗≫
            F.map₂ ((α_ _ _ _).hom ≫ x ◁ c.ret i ≫ (ρ_ x).hom) ▷ h ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange_assoc, hom_inv_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ ((ρ_ x).inv ≫ x ◁ c.sec i ≫ (α_ _ _ _).inv) ▷ g ⊗≫
          (w ((x ≫ q) ≫ p) ≫ (F.mapComp (x ≫ q) p).hom ▷ h ≫ (F.mapComp (x ≫ q) p).inv ▷ h) ⊗≫
            F.map₂ ((α_ _ _ _).hom ≫ x ◁ c.ret i ≫ (ρ_ x).hom) ▷ h ⊗≫ 𝟙 _ := by
        rw [hw']
        bicategory
    _ = F.map₂ ((ρ_ x).inv ≫ x ◁ c.sec i ≫ (α_ _ _ _).inv) ▷ g ≫ w ((x ≫ q) ≫ p) ≫
          F.map₂ ((α_ _ _ _).hom ≫ x ◁ c.ret i ≫ (ρ_ x).hom) ▷ h := by
        rw [hom_inv_whiskerRight]
        bicategory
    _ = _ := by
        rw [← hw, ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp]
        simp

variable (hw' : ∀ {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X),
    (F.mapComp a x).hom ▷ g ≫ (α_ _ _ _).hom ≫ F.map a ◁ w x =
      w (a ≫ x) ≫ (F.mapComp a x).hom ▷ h ≫ (α_ _ _ _).hom)
  [∀ a b : N, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : N, Linear k (a ⟶ b)]
  [LocallyLinear k N]

include k in
/-- The composites through a cover add to the identity of every 1-morphism. -/
theorem sum_map₂_part (hc : c.Splits F) {Y : M} (x : Y ⟶ X) :
    ∑ i, F.map₂ ((ρ_ x).inv ≫ x ◁ c.part i ≫ (ρ_ x).hom) = 𝟙 (F.map x) := by
  have e (i : c.index) : F.map₂ ((ρ_ x).inv ≫ x ◁ c.part i ≫ (ρ_ x).hom) =
      (F.map₂ (ρ_ x).inv ≫ (F.mapComp x (𝟙 X)).hom) ≫ F.map x ◁ F.map₂ (c.part i) ≫
        (F.mapComp x (𝟙 X)).inv ≫ F.map₂ (ρ_ x).hom := by
    rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, F.map₂_whisker_left]
    simp only [Category.assoc]
  simp only [e, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum (k := k)]
  rw [show ∑ i, F.map₂ (c.part i) = 𝟙 _ from hc, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.assoc, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
    PrelaxFunctor.map₂_id]

include k hw in
/-- A natural family of 2-morphisms at the 1-morphisms from covering objects is given by one
2-morphism where its law holds at the composites with the cover. -/
theorem exists_lift_at (hc : c.Splits F) :
    ∃ ω : g ⟶ h, ∀ {j : ι} (x : R j ⟶ X),
      (∀ i, (F.mapComp (x ≫ c.back i) (c.point i)).hom ▷ g ≫ (α_ _ _ _).hom ≫
          F.map (x ≫ c.back i) ◁ w (c.point i) =
        w ((x ≫ c.back i) ≫ c.point i) ≫ (F.mapComp (x ≫ c.back i) (c.point i)).hom ▷ h ≫
          (α_ _ _ _).hom) → F.map x ◁ ω = w x := by
  refine ⟨∑ i, c.spread F i (w (c.point i)), fun x hw' => ?_⟩
  rw [whiskerLeft_sum (k := k),
    Finset.sum_congr rfl fun i _ => c.whiskerLeft_spread hw i x (hw' i), ← Preadditive.sum_comp,
    ← sum_whiskerRight (k := k), c.sum_map₂_part k hc, id_whiskerRight, Category.id_comp]

include k hw hw' in
/-- Natural families of 2-morphisms at the 1-morphisms from covering objects are 2-morphisms. -/
theorem exists_lift (hc : c.Splits F) :
    ∃ ω : g ⟶ h, ∀ {i : ι} (x : R i ⟶ X), F.map x ◁ ω = w x :=
  (c.exists_lift_at hw k hc).imp fun _ h _ x => h x fun _ => hw' _ _

include k in
/-- Natural families of invertible 2-morphisms at the 1-morphisms from covering objects are
invertible 2-morphisms. -/
theorem exists_lift_iso {g h : F.obj X ⟶ T}
    (w : ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ g ≅ F.map x ≫ h)
    (hw : ∀ {i : ι} {x y : R i ⟶ X} (η : x ⟶ y),
      F.map₂ η ▷ g ≫ (w y).hom = (w x).hom ≫ F.map₂ η ▷ h)
    (hw' : ∀ {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X),
      (F.mapComp a x).hom ▷ g ≫ (α_ _ _ _).hom ≫ F.map a ◁ (w x).hom =
        (w (a ≫ x)).hom ≫ (F.mapComp a x).hom ▷ h ≫ (α_ _ _ _).hom) (hc : c.Splits F) :
    ∃ ω : g ≅ h, ∀ {i : ι} (x : R i ⟶ X), F.map x ◁ ω.hom = (w x).hom := by
  obtain ⟨ω, hω⟩ := c.exists_lift (w := fun x => (w x).hom) hw hw' k hc
  obtain ⟨ω', hω'⟩ := c.exists_lift (w := fun x => (w x).inv)
    (fun η => by rw [Iso.comp_inv_eq, Category.assoc, hw, Iso.inv_hom_id_assoc])
    (fun a x => by
      rw [← cancel_epi (w (a ≫ x)).hom, ← cancel_mono (F.map a ◁ (w x).hom)]
      simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
        Bicategory.whiskerLeft_id, Category.comp_id, Iso.hom_inv_id_assoc, hw']) k hc
  exact ⟨⟨ω, ω', c.hom_ext k hc fun i => by simp [hω, hω'],
    c.hom_ext k hc fun i => by simp [hω, hω']⟩, hω⟩

end ObjectCover

variable [∀ a b : N, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : N, Linear k (a ⟶ b)]
  [LocallyLinear k N] {F' : M ⥤ᵖ N}

section Points

variable {θ θ' : F ⟶ F'} {X : M} (c : ObjectCover R X) (hc : c.Splits F)

include k hc

/-- 2-morphisms of transformations at the covering objects give one at `X`, natural along the
1-morphisms whose composites with the cover are. -/
theorem exists_hom_of_points (e : ∀ i, θ.app (R i) ⟶ θ'.app (R i)) :
    ∃ m : θ.app X ⟶ θ'.app X, ∀ {j : ι} (x : R j ⟶ X), (∀ i,
      F.map (x ≫ c.back i) ◁ e (c.obj i) ≫ (θ'.naturality (x ≫ c.back i)).hom =
        (θ.naturality (x ≫ c.back i)).hom ≫ e j ▷ F'.map (x ≫ c.back i)) →
      F.map x ◁ m ≫ (θ'.naturality x).hom = (θ.naturality x).hom ≫ e j ▷ F'.map x := by
  obtain ⟨m, hm⟩ := c.exists_lift_at (g := θ.app X) (h := θ'.app X)
    (w := fun {i} x => (θ.naturality x).hom ≫ e i ▷ F'.map x ≫ (θ'.naturality x).inv)
    (fun {i x y} η => by
      rw [← cancel_mono (θ'.naturality y).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, θ'.naturality_naturality,
        Iso.inv_hom_id_assoc, θ.naturality_naturality_assoc, whisker_exchange]) k hc
  refine ⟨m, fun {j} x hx => ?_⟩
  rw [hm x fun i => ?_]
  · simp
  · generalize c.point i = p
    have he := hx i
    generalize x ≫ c.back i = a at he ⊢
    rw [← cancel_mono (F.map a ◁ (θ'.naturality p).hom ≫ (α_ _ _ _).inv ≫
      (θ'.naturality a).hom ▷ F'.map p ≫ (α_ _ _ _).hom)]
    simp only [Category.assoc, ← θ'.naturality_comp a p, Iso.inv_hom_id_assoc]
    rw [← whisker_exchange, θ.naturality_comp_assoc]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, he,
      comp_whiskerRight, Category.assoc, associator_naturality_left]

/-- 2-morphisms of transformations are natural along a 1-morphism from `X` if they are so along its
composites with the points of a cover. -/
theorem commutes_of_points {Y : M} {f : X ⟶ Y} {m : θ.app X ⟶ θ'.app X} {n : θ.app Y ⟶ θ'.app Y}
    (e : ∀ i, θ.app (R (c.obj i)) ⟶ θ'.app (R (c.obj i)))
    (h : ∀ i, F.map (c.point i) ◁ m ≫ (θ'.naturality (c.point i)).hom =
      (θ.naturality (c.point i)).hom ≫ e i ▷ F'.map (c.point i))
    (h' : ∀ i, F.map (c.point i ≫ f) ◁ n ≫ (θ'.naturality (c.point i ≫ f)).hom =
      (θ.naturality (c.point i ≫ f)).hom ≫ e i ▷ F'.map (c.point i ≫ f)) :
    F.map f ◁ n ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ m ▷ F'.map f := by
  refine c.hom_ext k hc fun i => ?_
  have h₂ := congrArg (· ≫ θ'.app _ ◁ (F'.mapComp (c.point i) f).hom) (h' i)
  simp only [Pseudofunctor.StrongTrans.commutes_comp_source,
    Pseudofunctor.StrongTrans.commutes_comp_target f (h i), cancel_epi] at h₂
  exact (cancel_mono _).1 h₂

end Points

include k in
/-- Invertible 2-morphisms of transformations at the covering objects give one at an object, natural
along the 1-morphisms whose composites with a cover are. -/
theorem exists_iso_of_points {θ θ' : F ⟶ F'} {X : M} (c : ObjectCover R X) (hc : c.Splits F)
    (e : ∀ i, θ.app (R i) ≅ θ'.app (R i))
    (he : ∀ i j, F.map (c.point i ≫ c.back j) ◁ (e (c.obj j)).hom ≫
        (θ'.naturality (c.point i ≫ c.back j)).hom =
      (θ.naturality (c.point i ≫ c.back j)).hom ≫ (e (c.obj i)).hom ▷ F'.map _) :
    ∃ m : θ.app X ≅ θ'.app X, ∀ {j : ι} (x : R j ⟶ X), (∀ i,
      F.map (x ≫ c.back i) ◁ (e (c.obj i)).hom ≫ (θ'.naturality (x ≫ c.back i)).hom =
        (θ.naturality (x ≫ c.back i)).hom ≫ (e j).hom ▷ F'.map (x ≫ c.back i)) →
      F.map x ◁ m.hom ≫ (θ'.naturality x).hom = (θ.naturality x).hom ≫ (e j).hom ▷ F'.map x := by
  obtain ⟨m, hm⟩ := exists_hom_of_points k c hc (θ := θ) (θ' := θ') fun i => (e i).hom
  obtain ⟨m', hm'⟩ := exists_hom_of_points k c hc (θ := θ') (θ' := θ) fun i => (e i).inv
  have h (i) := hm (c.point i) (he i)
  have h' (i) := hm' (c.point i) fun j => by
    rw [← cancel_epi (F.map _ ◁ (e (c.obj j)).hom), reassoc_of% he i j]
    simp
  refine ⟨⟨m, m', c.hom_ext k hc fun i => ?_, c.hom_ext k hc fun i => ?_⟩, hm⟩
  · rw [← cancel_mono (θ.naturality (c.point i)).hom, Bicategory.whiskerLeft_comp, Category.assoc,
      h', reassoc_of% h i]
    simp
  · rw [← cancel_mono (θ'.naturality (c.point i)).hom, Bicategory.whiskerLeft_comp, Category.assoc,
      h, reassoc_of% h' i]
    simp

include k in
/-- Invertible modifications extend from objects that cover. -/
theorem exists_isoFamily_of_cover (hR : ∀ X, ∃ c : ObjectCover R X, c.Splits F)
    {θ θ' : F ⟶ F'} (e : ∀ i, θ.app (R i) ≅ θ'.app (R i))
    (he : ∀ {i j : ι} (c : R i ⟶ R j), F.map c ◁ (e j).hom ≫ (θ'.naturality c).hom =
      (θ.naturality c).hom ≫ (e i).hom ▷ F'.map c) :
    ∃ m : ∀ X, θ.app X ≅ θ'.app X,
      (∀ {X Y : M} (f : X ⟶ Y), F.map f ◁ (m Y).hom ≫ (θ'.naturality f).hom =
        (θ.naturality f).hom ≫ (m X).hom ▷ F'.map f) ∧
      ∀ i, m (R i) = e i := by
  have hm (X : M) : ∃ m : θ.app X ≅ θ'.app X, ∀ {i : ι} (x : R i ⟶ X), F.map x ◁ m.hom ≫
      (θ'.naturality x).hom = (θ.naturality x).hom ≫ (e i).hom ▷ F'.map x := by
    obtain ⟨c, hc⟩ := hR X
    exact (exists_iso_of_points k c hc e fun _ _ => he _).imp fun m hm _ x => hm x fun _ => he _
  choose m hm using hm
  refine ⟨m, fun {X Y} f => ?_, fun i => ?_⟩
  · obtain ⟨c, hc⟩ := hR X
    exact commutes_of_points k c hc _ (fun i => hm X (c.point i)) fun i => hm Y _
  · have h := hm _ (𝟙 (R i))
    rw [Pseudofunctor.StrongTrans.commutes_id, cancel_epi,
      ← cancel_mono (θ'.app _ ◁ (F'.mapId _).hom), ← whisker_exchange, ← whisker_exchange,
      cancel_epi] at h
    ext
    simpa using h

end FurtherProofs.EmergentFermions

end
