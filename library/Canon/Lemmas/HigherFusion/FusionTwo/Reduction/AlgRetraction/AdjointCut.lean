/-
A left adjoint of a forgetful 1-morphism with free action.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.IdempotentLoop
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.ComponentCutSimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits

/-!
# Left adjoints against free actions

Let `g` forget augmented objects with free action, and let `L` be left adjoint to it with `L ≫ g`
as large as `𝟙 Y ⊗ a`. Then `L` followed by the compatible part of `g` is the identity.

* `HigherFusion.Reduction.nonempty_adjoint_split_iso_id`,
  `HigherFusion.Reduction.nonempty_adjoint_cut_iso_id`: the identity.
* `HigherFusion.Reduction.nonempty_component_conj`,
  `HigherFusion.Reduction.finrank_end_of_conj`: the size of a component.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Free

variable {D : Type u} [Bicategory.{w, v} D] {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {Z W : D} {tZ : Z ⟶ Z} {tW : W ⟶ W} {εZ : tZ ⟶ 𝟙 Z} {εW : tW ⟶ 𝟙 W} {G : Z ⟶ W}
  {σ : G ≫ tW ≅ tZ ≫ G} {μW : tW ≫ tW ⟶ tW} {ηW : 𝟙 W ⟶ tW} {c : 𝟙 W ⟶ tW ≫ tW}
  (hW : IsAlgebra μW ηW εW) (hunit : ηW ▷ tW ≫ μW = (λ_ tW).hom) (hc : IsCasimir μW ηW c)
  {F : W ⟶ Z} {e : F ≫ G ≅ tW}
  (he : (α_ F G tW).hom ≫ F ◁ leftAct σ εZ ≫ e.hom = e.hom ▷ tW ≫ μW)

include hW hunit hc he k in
/-- When a left adjoint `L` of `G` has `L ≫ G` as large as the monad, `L` followed by the image of
the projection is the identity. -/
theorem nonempty_adjoint_split_iso_id {L : W ⟶ Z} (adj : Bicategory.Adjunction L G)
    [FiniteDimensional k (L ≫ G ⟶ L ≫ G)]
    (hd : Module.finrank k (L ≫ G ⟶ L ≫ G) ≤ Module.finrank k (tW ⟶ tW))
    {q : Z ⟶ W} {i : q ⟶ G} {p : G ⟶ q} (hip : i ≫ p = 𝟙 q)
    (hpi : p ≫ i = projection σ εZ εW c) : Nonempty (L ≫ q ≅ 𝟙 W) := by
  let a := leftAct σ εZ
  let x : L ⟶ F :=
    (λ_ L).inv ≫ (ηW ≫ e.inv) ▷ L ⊗≫ F ◁ adj.counit ≫ (ρ_ F).hom
  have hx : adj.unit ≫ x ▷ G = ηW ≫ e.inv := by
    calc _ = 𝟙 _ ⊗≫ (𝟙 W ◁ adj.unit ≫ (ηW ≫ e.inv) ▷ (L ≫ G)) ⊗≫ F ◁ adj.counit ▷ G ⊗≫ 𝟙 _ := by
          simp only [x]; bicategory
      _ = 𝟙 _ ⊗≫ (ηW ≫ e.inv) ⊗≫ F ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  let φ : L ≫ G ⟶ tW := x ▷ G ≫ e.hom
  let s₀ : tW ⟶ L ≫ G := (λ_ tW).inv ≫ adj.unit ▷ tW ≫ (α_ L G tW).hom ≫ L ◁ a
  have hs : s₀ ≫ φ = 𝟙 tW := by
    calc _ = (λ_ tW).inv ≫ adj.unit ▷ tW ≫ (α_ L G tW).hom ≫ (L ◁ a ≫ x ▷ G) ≫ e.hom := by
          simp only [s₀, φ, Category.assoc]
      _ = (λ_ tW).inv ≫ (adj.unit ≫ x ▷ G) ▷ tW ≫ (α_ F G tW).hom ≫ F ◁ a ≫ e.hom := by
          rw [whisker_exchange]; simp
      _ = (λ_ tW).inv ≫ (ηW ≫ e.inv ≫ e.hom) ▷ tW ≫ μW := by
          rw [he, hx]; simp
      _ = _ := by rw [Iso.inv_hom_id, Category.comp_id, hunit, Iso.inv_hom_id]
  have : IsIso φ := (⟨s₀, φ, hs⟩ : Retract tW (L ≫ G)).isIso_r_of_finrank hd
  have : IsIso (x ▷ G) := IsIso.of_isIso_comp_right (x ▷ G) e.hom
  -- along `x` the two images agree
  have h₁ : (L ◁ i ≫ x ▷ G ≫ F ◁ p) = x ▷ q := by
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, hip, Bicategory.whiskerLeft_id,
      Category.comp_id]
  let inv₁ : F ≫ q ⟶ L ≫ q := F ◁ i ≫ inv (x ▷ G) ≫ L ◁ p
  let j : L ≫ q ≅ F ≫ q :=
    { hom := x ▷ q
      inv := inv₁
      hom_inv_id := by
        simp only [inv₁]
        rw [← whisker_exchange_assoc, IsIso.hom_inv_id_assoc, ← Bicategory.whiskerLeft_comp, hip,
          Bicategory.whiskerLeft_id]
      inv_hom_id := by
        simp only [inv₁, Category.assoc]
        rw [whisker_exchange, IsIso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp, hip,
          Bicategory.whiskerLeft_id] }
  -- along `F` the image is the identity
  have hu := factor_aug hW hc
  have hπ : F ◁ p ≫ F ◁ i = e.hom ≫ εW ≫ (c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ≫ e.inv := by
    rw [← Bicategory.whiskerLeft_comp, hpi, ← cancel_mono e.hom]
    simp [projection_free hW hc he]
  refine ⟨j ≪≫ ⟨F ◁ i ≫ e.hom ≫ εW, (c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ≫ e.inv ≫ F ◁ p, ?_, ?_⟩⟩
  · calc _ = F ◁ i ≫ (e.hom ≫ εW ≫ (c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ≫ e.inv) ≫ F ◁ p := by simp
      _ = (F ◁ i ≫ F ◁ p) ≫ (F ◁ i ≫ F ◁ p) := by rw [← hπ]; simp
      _ = _ := by simp [← Bicategory.whiskerLeft_comp, hip]
  · calc _ = (c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ≫ e.inv ≫ (F ◁ p ≫ F ◁ i) ≫ e.hom ≫ εW := by simp
      _ = ((c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ≫ εW) ≫ ((c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ≫ εW) := by
          rw [hπ]; simp
      _ = _ := by rw [hu, Category.comp_id]

end Free

section Pseudofunctor

/-- An image of the left unit law. -/
theorem map_unit_law {B : Type*} [Bicategory B] {D : Type*} [Bicategory D] (T : B ⥤ᵖ D) {X : B}
    {t : X ⟶ X} {μ : t ≫ t ⟶ t} {η : 𝟙 X ⟶ t} (h : η ▷ t ≫ μ = (λ_ t).hom) :
    ((T.mapId X).inv ≫ T.map₂ η) ▷ T.map t ≫ (T.mapComp t t).inv ≫ T.map₂ μ =
      (λ_ (T.map t)).hom := by
  have e := congrArg T.map₂ h
  simp [T.map₂_whisker_right, T.map₂_left_unitor] at e
  rw [comp_whiskerRight, Category.assoc, ← cancel_epi ((T.mapId X).hom ▷ T.map t)]
  simpa using e

end Pseudofunctor

open ModuleTwoFunctor

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {k : Type w₀} [Field k]
  [∀ p q : M, Preadditive (p ⟶ q)] [∀ p q : M, Linear k (p ⟶ q)] [LocallyLinear k M]

/-- Conjugating by equivalences keeps the number of endomorphisms. -/
theorem finrank_end_of_conj {X X' Y Y' : M} {f : X' ⟶ X} {h : Y' ⟶ Y} (hf : IsEquivalence f)
    (hh : IsEquivalence h) {x : X ⟶ Y} {y : X' ⟶ Y'} (i : f ≫ x ≅ y ≫ h) :
    Module.finrank k (x ⟶ x) = Module.finrank k (y ⟶ y) := by
  have := precomp_additive k Y f
  have := postcomp_additive k X' h
  have : (precomp Y f).Linear k := ⟨fun θ r => LocallyLinear.whiskerLeft_smul _ _ _⟩
  have : (postcomp X' h).Linear k := ⟨fun θ r => LocallyLinear.smul_whiskerRight _ _ _⟩
  have h₁ := (LinearEquiv.ofBijective ((precomp Y f).mapLinearMap k (X := x) (Y := x))
    ⟨fun _ _ e => hf.whiskerLeft_injective e, fun z => hf.exists_whiskerLeft_eq z⟩).finrank_eq
  obtain ⟨_, _⟩ := hh.isFullyFaithful X'
  have h₂ := (LinearEquiv.ofBijective ((postcomp X' h).mapLinearMap k (X := y) (Y := y))
    ⟨(postcomp X' h).map_injective, (postcomp X' h).map_surjective⟩).finrank_eq
  exact h₁.trans ((Linear.homCongr k i i).finrank_eq.trans h₂.symm)

omit [∀ p q : M, Preadditive (p ⟶ q)] in
/-- Out of the regular module to itself the component at `Y` of a transformation is conjugate to
`𝟙 Y` tensored with its component at the unit. -/
theorem nonempty_component_conj {θ : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶
      ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)}
    {t : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit}
    (j : θ.trans.app MC.tensorUnit.unit ≅ t) (Y : M) :
    Nonempty (MC.tensorUnit.rApp Y ≫ θ.trans.app Y ≅
      MC.tensorHom (𝟙 Y) t ≫ MC.tensorUnit.rApp Y) := by
  let κ : 𝟙 _ ≫ θ.trans.app (MC.tensorObj Y MC.tensorUnit.unit) ≅
      MC.tensorHom (𝟙 Y) (θ.trans.app MC.tensorUnit.unit) ≫ 𝟙 _ :=
    θ.comparison Y MC.tensorUnit.unit
  exact ⟨θ.trans.naturality (MC.tensorUnit.rApp Y) ≪≫
    whiskerRightIso ((λ_ _).symm ≪≫ κ ≪≫ ρ_ _ ≪≫ MC.tensorHomIso (Iso.refl _) j) _⟩

variable {a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} {μ : a ≫ a ⟶ a}
  {η : 𝟙 MC.tensorUnit.unit ⟶ a} {c₀ : 𝟙 MC.tensorUnit.unit ⟶ a ≫ a}
  {m n : (endMonad MC.toTensorAssociator μ η).Alg}

/-- A left adjoint of a forgetful 1-morphism with free action, followed by the compatible part, is
the identity. -/
theorem nonempty_adjoint_cut_iso_id (hc₀ : IsCasimir μ η c₀) (hlin : MC.IsLinear k)
    (hC : IsFiniteSemisimpleTwoCategory M k) (hunit : η ▷ a ≫ μ = (λ_ a).hom)
    {g : n.obj ⟶ m.obj}
    {F : (partialObj MC.tensor MC.tensorUnit.unit).obj m.obj ⟶
      (partialObj MC.tensor MC.tensorUnit.unit).obj n.obj}
    {e : F ≫ (partialObj MC.tensor MC.tensorUnit.unit).map g ≅
      (endMonad MC.toTensorAssociator μ η).t.app m.obj}
    (he : (α_ F _ _).hom ≫
        F ◁ leftAct ((endMonad MC.toTensorAssociator μ η).t.naturality g) n.aug ≫ e.hom =
      e.hom ▷ _ ≫ (endMonad MC.toTensorAssociator μ η).mul m.obj)
    {L : m.obj ⟶ n.obj} (adj : Bicategory.Adjunction L g)
    (hd : Module.finrank k (L ≫ g ⟶ L ≫ g) ≤
      Module.finrank k (MC.tensorHom (𝟙 m.obj) a ⟶ MC.tensorHom (𝟙 m.obj) a))
    {q : n.obj ⟶ m.obj} {i : q ⟶ g} {p : g ⟶ q} (hip : i ≫ p = 𝟙 q)
    (hpi : p ≫ i = cut MC c₀ n m g) : Nonempty (L ≫ q ≅ 𝟙 m.obj) := by
  let P := partialObj MC.tensor MC.tensorUnit.unit
  have hE := isEquivalence_partialObj_mapFunctor MC m.obj m.obj
  have : (P.mapFunctor m.obj m.obj).Additive :=
    additive_partialObj MC k hlin MC.tensorUnit.unit m.obj m.obj
  have : (P.mapFunctor m.obj m.obj).Linear k := ⟨fun x r => partialObj_map₂_smul hlin r x⟩
  have : FiniteDimensional k (P.map L ≫ P.map g ⟶ P.map L ≫ P.map g) :=
    (hC.isFiniteSemisimple _ _).2.1 _ _
  have h := (LinearEquiv.ofBijective ((P.mapFunctor m.obj m.obj).mapLinearMap k
    (X := L ≫ g) (Y := L ≫ g))
    ⟨(P.mapFunctor m.obj m.obj).map_injective, (P.mapFunctor m.obj m.obj).map_surjective⟩).finrank_eq
  obtain ⟨j⟩ := nonempty_adjoint_split_iso_id (k := k) m.isAlgebra
    (map_unit_law MC.tensor
      (t := (𝟙 m.obj ×ₘ a : (m.obj, MC.tensorUnit.unit) ⟶ (m.obj, MC.tensorUnit.unit)))
      (μ := (λ_ (𝟙 m.obj)).hom ×ₘ μ) (η := 𝟙 (𝟙 m.obj) ×ₘ η)
      (Prod.ext (by simp [unitors_equal]) hunit))
    (isCasimir_endCasimir MC hc₀ m.obj) he (P.mapAdjunction adj)
    (((Linear.homCongr k (P.mapComp L g) (P.mapComp L g)).finrank_eq.symm.trans h.symm).le.trans hd)
    (i := P.map₂ i) (p := P.map₂ p) (by rw [← P.map₂_comp, hip, P.map₂_id])
    (by rw [← P.map₂_comp, hpi]; exact map₂_cut MC c₀ n m g)
  exact ⟨(P.mapFunctor m.obj m.obj).preimageIso (P.mapComp L q ≪≫ j ≪≫ (P.mapId m.obj).symm)⟩

end HigherFusion.Reduction

end
