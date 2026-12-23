import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssoc
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerModifications

/-!
# The cells `ω` of the two bracketings of a composite

The cells `ω` of the composites `(EF)G` and `E(FG)` of three module 2-functors correspond under
the isomorphisms between their 1-morphisms `χ`.

## Main results

* `HigherFusion.ModuleTwoFunctor.compω_bracketing`: the correspondence.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

namespace CompositeAssoc

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ n₁ n₂ n₃ n₄ : Q}

/-- The exchanges behind the correspondence of the cells of two bracketings. -/
theorem core_bracketing {k : o₀ ⟶ o₁} {x : o₁ ⟶ o₂} {y : o₂ ⟶ o₃} {z : o₃ ⟶ o₄} {h : o₂ ⟶ o₅}
    {w : o₅ ⟶ o₆} {s : o₆ ⟶ o₄} {al : o₁ ⟶ o₇} {v : o₇ ⟶ o₈} {xb : o₈ ⟶ o₅} {S : o₈ ⟶ o₉}
    {xb' : o₉ ⟶ o₆} {t : o₇ ⟶ o₉} {tt : o₉ ⟶ o₄} {A : o₀ ⟶ n₁} {B : n₁ ⟶ n₂} {c₁ : n₂ ⟶ o₇}
    {V : n₂ ⟶ n₃} {c₂ : n₃ ⟶ o₈} {S' : n₃ ⟶ n₄} {c₃ : n₄ ⟶ o₉} {T : n₂ ⟶ n₄} {W : n₁ ⟶ n₃}
    {R₀ R : n₁ ⟶ n₄}
    (μ : y ≫ z ⟶ h ≫ w ≫ s) (g : x ≫ h ⟶ al ≫ v ≫ xb) (ny : xb ≫ w ⟶ S ≫ xb')
    (M : v ≫ S ⟶ t) (ec : xb' ≫ s ≅ tt) (gω : k ≫ al ⟶ A ≫ B ≫ c₁) (n₁' : c₁ ≫ v ⟶ V ≫ c₂)
    (n₂' : c₂ ≫ S ⟶ S' ≫ c₃) (n₃' : c₁ ≫ t ⟶ T ≫ c₃) (mg : V ≫ S' ⟶ T) (mb : B ≫ T ⟶ R₀)
    (eb : R₀ ⟶ R) (m₁ : B ≫ V ⟶ W) (m₂ : W ≫ S' ⟶ R)
    (hN : c₁ ◁ M ≫ n₃' = 𝟙 _ ⊗≫ n₁' ▷ S ⊗≫ V ◁ n₂' ⊗≫ mg ▷ c₃)
    (hM : B ◁ mg ≫ mb ≫ eb = (α_ B V S').inv ≫ m₁ ▷ S' ≫ m₂) :
    𝟙 ((k ≫ x ≫ y) ≫ z) ⊗≫
        k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s) ⊗≫ (al ≫ v) ◁ ny ▷ s ⊗≫ al ◁ M ▷ (xb' ≫ s) ⊗≫
          (al ≫ t) ◁ ec.hom) ⊗≫
        gω ▷ (t ≫ tt) ⊗≫ (A ≫ B) ◁ n₃' ▷ tt ⊗≫ A ◁ mb ▷ (c₃ ≫ tt) ⊗≫
        A ◁ eb ▷ (c₃ ≫ tt) ⊗≫ (A ≫ R ≫ c₃) ◁ ec.inv ⊗≫ 𝟙 (A ≫ R ≫ c₃ ≫ xb' ≫ s) =
      𝟙 _ ⊗≫ (k ≫ x) ◁ μ ⊗≫
        (k ◁ g ⊗≫ gω ▷ (v ≫ xb) ⊗≫ (A ≫ B) ◁ n₁' ▷ xb ⊗≫ A ◁ m₁ ▷ (c₂ ≫ xb)) ▷ (w ≫ s) ⊗≫
        (A ≫ W) ◁ (c₂ ◁ ny ⊗≫ n₂' ▷ xb') ▷ s ⊗≫ A ◁ m₂ ▷ (c₃ ≫ xb' ≫ s) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s) ⊗≫ (al ≫ v) ◁ ny ▷ s ⊗≫ al ◁ M ▷ (xb' ≫ s)) ⊗≫
          (k ≫ al ≫ t) ◁ ec.hom ⊗≫ gω ▷ (t ≫ tt) ⊗≫ (A ≫ B) ◁ n₃' ▷ tt ⊗≫
          (A ◁ (mb ≫ eb) ▷ c₃) ▷ tt ⊗≫ (A ≫ R ≫ c₃) ◁ ec.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s) ⊗≫ (al ≫ v) ◁ ny ▷ s ⊗≫ al ◁ M ▷ (xb' ≫ s)) ⊗≫
          ((k ≫ al ≫ t) ◁ ec.hom ≫
            (𝟙 (k ≫ al ≫ t) ⊗≫ gω ▷ t ⊗≫ (A ≫ B) ◁ n₃' ⊗≫ A ◁ (mb ≫ eb) ▷ c₃) ▷ tt) ⊗≫
          (A ≫ R ≫ c₃) ◁ ec.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s) ⊗≫ (al ≫ v) ◁ ny ▷ s ⊗≫ al ◁ M ▷ (xb' ≫ s)) ⊗≫
          gω ▷ (t ≫ xb' ≫ s) ⊗≫ (A ≫ B) ◁ n₃' ▷ (xb' ≫ s) ⊗≫
          A ◁ (mb ≫ eb) ▷ (c₃ ≫ xb' ≫ s) ⊗≫ (A ≫ R ≫ c₃) ◁ (ec.hom ≫ ec.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s) ⊗≫ (al ≫ v) ◁ ny ▷ s) ⊗≫
          ((k ≫ al) ◁ M ≫ gω ▷ t) ▷ (xb' ≫ s) ⊗≫
          (A ≫ B) ◁ n₃' ▷ (xb' ≫ s) ⊗≫ A ◁ (mb ≫ eb) ▷ (c₃ ≫ xb' ≫ s) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s) ⊗≫ (al ≫ v) ◁ ny ▷ s) ⊗≫
          gω ▷ (v ≫ S ≫ xb' ≫ s) ⊗≫ (A ≫ B) ◁ (c₁ ◁ M ≫ n₃') ▷ (xb' ≫ s) ⊗≫
          A ◁ (mb ≫ eb) ▷ (c₃ ≫ xb' ≫ s) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s)) ⊗≫
          ((k ≫ al) ◁ (v ◁ ny) ≫ gω ▷ (v ≫ S ≫ xb')) ▷ s ⊗≫
          (A ≫ B) ◁ n₁' ▷ (S ≫ xb' ≫ s) ⊗≫ (A ≫ B ≫ V) ◁ n₂' ▷ (xb' ≫ s) ⊗≫
          A ◁ (B ◁ mg ≫ mb ≫ eb) ▷ (c₃ ≫ xb' ≫ s) ⊗≫ 𝟙 _ := by
      rw [hN]; bicategory
    _ = 𝟙 _ ⊗≫ k ◁ (x ◁ μ ⊗≫ g ▷ (w ≫ s)) ⊗≫ gω ▷ (v ≫ xb ≫ w ≫ s) ⊗≫
          ((A ≫ B) ◁ ((c₁ ≫ v) ◁ ny ≫ n₁' ▷ (S ≫ xb'))) ▷ s ⊗≫
          (A ≫ B ≫ V) ◁ n₂' ▷ (xb' ≫ s) ⊗≫
          A ◁ m₁ ▷ (S' ≫ c₃ ≫ xb' ≫ s) ⊗≫ A ◁ m₂ ▷ (c₃ ≫ xb' ≫ s) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hM]; bicategory
    _ = 𝟙 _ ⊗≫ (k ≫ x) ◁ μ ⊗≫ k ◁ g ▷ (w ≫ s) ⊗≫ gω ▷ (v ≫ xb ≫ w ≫ s) ⊗≫
          (A ≫ B) ◁ n₁' ▷ (xb ≫ w ≫ s) ⊗≫
          ((A ◁ ((B ≫ V) ◁ (𝟙 (c₂ ≫ xb ≫ w) ⊗≫ c₂ ◁ ny ⊗≫ n₂' ▷ xb') ≫
            m₁ ▷ ((S' ≫ c₃) ≫ xb'))) ▷ s) ⊗≫
          A ◁ m₂ ▷ (c₃ ≫ xb' ≫ s) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange n₁']; bicategory
    _ = _ := by
      rw [whisker_exchange m₁]; bicategory

end CompositeAssoc

namespace ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}

/-- Merging three 1-morphisms in the two orders. -/
theorem merge_bracketing (R : ActionData MC Q) (a : C) {o o₁ o₂ o₃ : Q} (f : o ⟶ o₁)
    (p : o₁ ⟶ o₂) (q : o₂ ⟶ o₃) {r : o₁ ⟶ o₃} (i : r ≅ p ≫ q) :
    R.actHom (𝟙 a) f ◁ ((R.mergeRight a p q).hom ≫ R.act.map₂ (𝟙 (𝟙 a) ×ₘ i.inv)) ≫
        (R.mergeRight a f r).hom ≫
          R.act.map₂ (𝟙 (𝟙 a) ×ₘ (f ◁ i.hom ≫ (α_ f p q).inv)) =
      (α_ _ _ _).inv ≫ (R.mergeRight a f p).hom ▷ R.actHom (𝟙 a) q ≫
        (R.mergeRight a (f ≫ p) q).hom := by
  let T := R.actLeft a
  have hm : ∀ {x y z : Q} (u : x ⟶ y) (w : y ⟶ z),
      (R.mergeRight a u w).hom = (T.mapComp u w).inv := fun u w =>
          (R.actLeft_mapComp_inv a u w).symm
  rw [hm, hm, hm, hm]
  change T.map f ◁ ((T.mapComp p q).inv ≫ T.map₂ i.inv) ≫ (T.mapComp f r).inv ≫
      T.map₂ (f ◁ i.hom ≫ (α_ f p q).inv) =
    (α_ _ _ _).inv ≫ (T.mapComp f p).inv ▷ T.map q ≫ (T.mapComp (f ≫ p) q).inv
  rw [T.map₂_comp, T.map₂_whisker_left, whiskerLeft_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id]
  rw [← cancel_mono (T.mapComp (f ≫ p) q).hom, ← cancel_mono ((T.mapComp f p).hom ▷ T.map q)]
  simp [SymBicatComp.core_map₂_associator_inv]

/-- The cells `ω` of the two bracketings of a composite correspond. -/
theorem compω_bracketing (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    (G : ModuleTwoFunctor D R) (a b : C) (m : M) :
    (assocχIso E F G (MC.tensorObj a b) m).inv ▷ G.map (F.map (E.map (A.assocApp a b m))) ≫
        (compω (E.comp F) G a b m).hom ≫
        R.assocApp a b (G.obj (F.obj (E.obj m))) ◁
          (R.act.map₂ (𝟙 (𝟙 a) ×ₘ (assocχIso E F G b m).hom) ▷
              compχApp (E.comp F) G a (A.actObj b m) ≫
            R.actHom (𝟙 a) (compχApp E (F.comp G) b m) ◁
              (assocχIso E F G a (A.actObj b m)).hom) =
      (compω E (F.comp G) a b m).hom := by
  let K := G.toPseudofunctor
  let p₁ := F.χApp b (E.obj m)
  let q₁ := F.map (E.χApp b m)
  let μ := (F.mapComp (E.χApp (MC.tensorObj a b) m) (E.map (A.assocApp a b m))).inv ≫
    F.map₂ (E.ω a b m).hom ≫ (F.toPseudofunctor.mapComp₃ _ _ _).hom
  let M₀ := (D.mergeRight a p₁ q₁).hom
  let g₀ := G.χApp b (F.obj (E.obj m))
  have hI := CompositeAssoc.map_compω K μ (F.ω a b (E.obj m)).hom
    (F.χNat (𝟙 a) (E.χApp b m)).inv M₀ (compω E F a b m).hom (compω_hom E F a b m)
  have hp := χNat_comp G a p₁ q₁
  have hN : G.χApp a (D.actObj b (F.obj (E.obj m))) ◁
        ((K.mapComp (D.actHom (𝟙 a) p₁) (D.actHom (𝟙 a) q₁)).inv ≫ K.map₂ M₀) ≫
        (G.χNat (𝟙 a) (p₁ ≫ q₁)).inv =
      𝟙 _ ⊗≫ (G.χNat (𝟙 a) p₁).inv ▷ K.map (D.actHom (𝟙 a) q₁) ⊗≫
        R.actHom (𝟙 a) (K.map p₁) ◁ (G.χNat (𝟙 a) q₁).inv ⊗≫
        ((R.mergeRight a (K.map p₁) (K.map q₁)).hom ≫
          R.act.map₂ (𝟙 (𝟙 a) ×ₘ (K.mapComp p₁ q₁).inv)) ▷
            G.χApp a (F.obj (E.obj (A.actObj b m))) := by
    calc
      _ = (sqVPaste (G.χNat (𝟙 a) p₁) (G.χNat (𝟙 a) q₁)).inv ≫
            ((R.mergeRight a (K.map p₁) (K.map q₁)).hom ≫
              R.act.map₂ (𝟙 (𝟙 a) ×ₘ (K.mapComp p₁ q₁).inv)) ▷
                G.χApp a (F.obj (E.obj (A.actObj b m))) := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact hp.symm
      _ = _ := by
        simp only [sqVPaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
  have hM := merge_bracketing R.toActionData a (G.χApp b (F.obj (E.obj m))) (K.map p₁) (K.map q₁)
    (K.mapComp p₁ q₁)
  have hC := CompositeAssoc.core_bracketing
    (k := G.χApp (MC.tensorObj a b) (F.obj (E.obj m)))
    ((K.mapComp _ _).inv ≫ K.map₂ μ ≫ (K.mapComp₃ _ _ _).hom)
    ((K.mapComp _ _).inv ≫ K.map₂ (F.ω a b (E.obj m)).hom ≫ (K.mapComp₃ _ _ _).hom)
    ((K.mapComp _ _).inv ≫ K.map₂ (F.χNat (𝟙 a) (E.χApp b m)).inv ≫ (K.mapComp _ _).hom)
    ((K.mapComp _ _).inv ≫ K.map₂ M₀)
    (K.mapComp (F.χApp a (E.obj (A.actObj b m))) (F.map (E.χApp a (A.actObj b m)))).symm
    (G.ω a b (F.obj (E.obj m))).hom
    (G.χNat (𝟙 a) p₁).inv (G.χNat (𝟙 a) q₁).inv (G.χNat (𝟙 a) (p₁ ≫ q₁)).inv
    ((R.mergeRight a (K.map p₁) (K.map q₁)).hom ≫
      R.act.map₂ (𝟙 (𝟙 a) ×ₘ (K.mapComp p₁ q₁).inv))
    (R.mergeRight a (G.χApp b (F.obj (E.obj m))) (K.map (p₁ ≫ q₁))).hom
    (R.act.map₂ (f := 𝟙 a ×ₘ (g₀ ≫ K.map (p₁ ≫ q₁))) (g := 𝟙 a ×ₘ ((g₀ ≫ K.map p₁) ≫ K.map q₁))
      (𝟙 (𝟙 a) ×ₘ (g₀ ◁ (K.mapComp p₁ q₁).hom ≫ (α_ g₀ (K.map p₁) (K.map q₁)).inv)))
    (R.mergeRight a (G.χApp b (F.obj (E.obj m))) (K.map p₁)).hom
    (R.mergeRight a (G.χApp b (F.obj (E.obj m)) ≫ K.map p₁) (K.map q₁)).hom
    hN hM
  let x₀ := F.χApp (MC.tensorObj a b) (E.obj m)
  let k₀ := F.map (E.χApp (MC.tensorObj a b) m)
  let z₀ := F.map (E.map (A.assocApp a b m))
  let s₁ := F.χApp a (E.obj (A.actObj b m))
  let s₂ := F.map (E.χApp a (A.actObj b m))
  let g₁ := G.χApp a (F.obj (E.obj (A.actObj b m)))
  let gt := G.χApp (MC.tensorObj a b) (F.obj (E.obj m))
  let Rα := R.assocApp a b (G.obj (F.obj (E.obj m)))
  have hL : @Eq ((gt ≫ K.map (x₀ ≫ k₀)) ≫ K.map z₀ ⟶
        Rα ≫ R.actHom (𝟙 a) (g₀ ≫ K.map (p₁ ≫ q₁)) ≫ g₁ ≫ K.map (s₁ ≫ s₂))
      (compω (E.comp F) G a b m).hom
      (𝟙 _ ⊗≫ gt ◁ ((K.mapComp (x₀ ≫ k₀) z₀).inv ≫ K.map₂ (compω E F a b m).hom ≫
          (K.mapComp₃ (D.assocApp a b (F.obj (E.obj m))) (D.actHom (𝟙 a) (p₁ ≫ q₁))
            (s₁ ≫ s₂)).hom) ⊗≫
        (G.ω a b (F.obj (E.obj m))).hom ▷
          (K.map (D.actHom (𝟙 a) (p₁ ≫ q₁)) ≫ K.map (s₁ ≫ s₂)) ⊗≫
        (Rα ≫ R.actHom (𝟙 a) g₀) ◁ (G.χNat (𝟙 a) (p₁ ≫ q₁)).inv ▷ K.map (s₁ ≫ s₂) ⊗≫
        Rα ◁ (R.mergeRight a g₀ (K.map (p₁ ≫ q₁))).hom ▷ (g₁ ≫ K.map (s₁ ≫ s₂)) ⊗≫ 𝟙 _) :=
    compω_hom (E.comp F) G a b m
  let y₁ := F.χApp a (B.actObj b (E.obj m))
  let w₀ := F.map (B.actHom (𝟙 a) (E.χApp b m))
  let ct := compχApp F G (MC.tensorObj a b) (E.obj m)
  let cb := compχApp F G b (E.obj m)
  let c₁ := compχApp F G a (E.obj (A.actObj b m))
  have hR : @Eq ((ct ≫ K.map k₀) ≫ K.map z₀ ⟶
        Rα ≫ R.actHom (𝟙 a) (cb ≫ K.map q₁) ≫ c₁ ≫ K.map s₂)
      (compω E (F.comp G) a b m).hom
      (𝟙 _ ⊗≫ ct ◁ ((K.mapComp _ _).inv ≫ K.map₂ μ ≫ (K.mapComp₃ _ _ _).hom) ⊗≫
        (compω F G a b (E.obj m)).hom ▷ (K.map w₀ ≫ K.map s₂) ⊗≫
        (Rα ≫ R.actHom (𝟙 a) cb) ◁ (compχNat F G (𝟙 a) (E.χApp b m)).inv ▷ K.map s₂ ⊗≫
        Rα ◁ (R.mergeRight a cb (K.map q₁)).hom ▷ (c₁ ≫ K.map s₂) ⊗≫ 𝟙 _) := by
    erw [compω_hom E (F.comp G) a b m,
      CompositeAssoc.comp_merge₃ F.toPseudofunctor G.toPseudofunctor (E.ω a b m).hom]
    rfl
  refine (congrArg (fun z => ((α_ gt (K.map x₀) (K.map k₀)).hom ≫
      gt ◁ (K.mapComp x₀ k₀).inv) ▷ K.map z₀ ≫ z ≫
      Rα ◁ (R.act.map₂ (f := 𝟙 a ×ₘ (g₀ ≫ K.map (p₁ ≫ q₁)))
          (g := 𝟙 a ×ₘ ((g₀ ≫ K.map p₁) ≫ K.map q₁))
          (𝟙 (𝟙 a) ×ₘ (g₀ ◁ (K.mapComp p₁ q₁).hom ≫ (α_ g₀ (K.map p₁) (K.map q₁)).inv)) ▷
            (g₁ ≫ K.map (s₁ ≫ s₂)) ≫
        R.actHom (𝟙 a) ((g₀ ≫ K.map p₁) ≫ K.map q₁) ◁
          (g₁ ◁ (K.mapComp s₁ s₂).hom ≫ (α_ g₁ (K.map s₁) (K.map s₂)).inv))) hL).trans
    (Eq.trans ?_ hR.symm)
  rw [compω_hom F G a b (E.obj m)]
  simp only [compχNat, pasteNat, Pseudofunctor.mapSquare, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv]
  dsimp only [Iso.symm_hom, Iso.symm_inv] at hC
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) hC).trans ?_)
  · calc
      _ = 𝟙 _ ⊗≫ gt ◁ (𝟙 (K.map x₀ ≫ K.map k₀ ≫ K.map z₀) ⊗≫
            (K.mapComp x₀ k₀).inv ▷ K.map z₀ ⊗≫
            ((K.mapComp (x₀ ≫ k₀) z₀).inv ≫ K.map₂ (compω E F a b m).hom ≫
              (K.mapComp₃ (D.assocApp a b (F.obj (E.obj m))) (D.actHom (𝟙 a) (p₁ ≫ q₁))
                (s₁ ≫ s₂)).hom)) ⊗≫
            (G.ω a b (F.obj (E.obj m))).hom ▷
              (K.map (D.actHom (𝟙 a) (p₁ ≫ q₁)) ≫ K.map (s₁ ≫ s₂)) ⊗≫
            (Rα ≫ R.actHom (𝟙 a) g₀) ◁ (G.χNat (𝟙 a) (p₁ ≫ q₁)).inv ▷ K.map (s₁ ≫ s₂) ⊗≫
            Rα ◁ (R.mergeRight a g₀ (K.map (p₁ ≫ q₁))).hom ▷ (g₁ ≫ K.map (s₁ ≫ s₂)) ⊗≫
            Rα ◁ R.act.map₂ (f := 𝟙 a ×ₘ (g₀ ≫ K.map (p₁ ≫ q₁)))
              (g := 𝟙 a ×ₘ ((g₀ ≫ K.map p₁) ≫ K.map q₁))
              (𝟙 (𝟙 a) ×ₘ (g₀ ◁ (K.mapComp p₁ q₁).hom ≫ (α_ g₀ (K.map p₁) (K.map q₁)).inv)) ▷
              (g₁ ≫ K.map (s₁ ≫ s₂)) ⊗≫
            (Rα ≫ R.actHom (𝟙 a) ((g₀ ≫ K.map p₁) ≫ K.map q₁) ≫ g₁) ◁
              (K.mapComp s₁ s₂).hom ⊗≫ 𝟙 _ := by
        dsimp only [x₀, k₀, z₀, s₁, s₂, g₁, gt, Rα, g₀, p₁, q₁, K]
        bicategory
      _ = _ := by
        simp only [PrelaxFunctor.map₂_id, Category.comp_id] at hI
        dsimp only [x₀, k₀, z₀, s₁, s₂, g₁, gt, Rα, g₀, p₁, q₁, K] at hI ⊢
        erw [hI]
        bicategory
  · dsimp only [x₀, k₀, z₀, s₁, s₂, w₀, ct, cb, c₁, compχApp, ActionData.mergeRight, g₁, gt, Rα, g₀,
      p₁, q₁, K, μ]
    simp only [Iso.trans_hom]
    bicategory

/-- The cells `γ` of the two bracketings of a composite correspond. -/
theorem compγ_bracketing (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    (G : ModuleTwoFunctor D R) (m : M) :
    (compγ (E.comp F) G m).hom ≫
        (assocχIso E F G MC.tensorUnit.unit m).hom ▷ G.map (F.map (E.map (A.unitApp m))) =
      (compγ E (F.comp G) m).hom := by
  let u := MC.tensorUnit.unit
  let x := F.χApp u (E.obj m)
  let y := F.map (E.χApp u m)
  let z := F.map (E.map (A.unitApp m))
  let g := G.χApp u (F.obj (E.obj m))
  let η := F.map₂ (E.γ m).hom ≫ (F.mapComp _ _).hom
  change ((G.γ (F.obj (E.obj m))).hom ≫ g ◁ (G.map₂ ((F.γ (E.obj m)).hom ≫ x ◁ η ≫
      (α_ x y z).inv) ≫ (G.mapComp (x ≫ y) z).hom) ≫ (α_ _ _ _).inv) ≫
      (g ◁ (G.mapComp x y).hom ≫ (α_ g _ _).inv) ▷ G.map z =
    ((G.γ (F.obj (E.obj m))).hom ≫ g ◁ (G.map₂ (F.γ (E.obj m)).hom ≫ (G.mapComp x _).hom) ≫
        (α_ _ _ _).inv) ≫ (g ≫ G.map x) ◁ (G.map₂ (F.map₂ (E.γ m).hom) ≫
          G.map₂ (F.mapComp _ _).hom ≫ (G.mapComp y z).hom) ≫ (α_ _ _ _).inv
  simp [η, SymBicatComp.core_map₂_associator_inv, G.toPseudofunctor.map₂_whisker_left]

/-- The squares of `χ` of the two bracketings of a composite correspond. -/
theorem compχNat_bracketing (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    (G : ModuleTwoFunctor D R) {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (compχNat (E.comp F) G f x) (compχNat E (F.comp G) f x)
      (assocχIso E F G c m).hom (assocχIso E F G c' m').hom := by
  have h := ((SquareComm.mapComp_hom G.toPseudofunctor (F.χNat f (E.map x))
      (F.toPseudofunctor.mapSquare (E.χNat f x))).whiskerLeft (G.χNat f (F.map (E.map x)))).comp
    (SquareComm.associator_inv (G.χNat f (F.map (E.map x)))
      (G.toPseudofunctor.mapSquare (F.χNat f (E.map x)))
      (G.toPseudofunctor.mapSquare (F.toPseudofunctor.mapSquare (E.χNat f x))))
  have e : (F.toPseudofunctor.comp G.toPseudofunctor).mapSquare (E.χNat f x) =
      G.toPseudofunctor.mapSquare (F.toPseudofunctor.mapSquare (E.χNat f x)) :=
    SymBicatComp.comp_mapSquare _ _ _
  change SquareComm _ (pasteNat (compχNat F G f (E.map x))
    ((F.toPseudofunctor.comp G.toPseudofunctor).mapSquare (E.χNat f x))) _ _
  rw [e]
  exact h

end ModuleTwoFunctor

end HigherFusion
