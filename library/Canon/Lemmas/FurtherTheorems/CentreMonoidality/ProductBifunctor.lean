/-
Products of functors of two variables on Deligne products of semisimple categories.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DeligneSemisimple
import Canon.Lemmas.TensorCat.Dual.RexParameter

/-!
# The product of two functors of two variables

Let `S`, `T` and `U` be Deligne products `X₁ ⊠ X₂`, `Y₁ ⊠ Y₂` and `Z₁ ⊠ Z₂` of semisimple
categories. Functors of two variables `G₁ : X₁ × Y₁ → Z₁` and `G₂ : X₂ × Y₂ → Z₂`, linear in each
variable, have a product `(x₁ ⊠ x₂, y₁ ⊠ y₂) ↦ G₁ (x₁, y₁) ⊠ G₂ (x₂, y₂)`.

* `FurtherTheorems.CentreMonoidality.exists_productBifunctor`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct TensorCat

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k]

section Parameter

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {J : Type u} [Category.{v} J] [Preadditive J] [Linear k J]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] {T : C × D ⥤ E}

/-- A functor of two variables, one of them in a Deligne product, is linear in the other variable
when it is so at the objects `T c`. -/
theorem isBilinearCurried_of_obj (hT : IsDeligneProduct k T) (G : J ⥤ E ⥤ L)
    (hG : ∀ j, (G.obj j).Additive ∧ (G.obj j).Linear k)
    (h : ∀ c, (G.flip.obj (T.obj c)).Additive ∧ (G.flip.obj (T.obj c)).Linear k) :
    IsBilinearCurried k G := by
  have key : ∀ {j j' : J} (f : j ⟶ j') (p : E) {n : ℕ} {X : Fin n → C} {Y : Fin n → D}
      {π : ∀ i, p ⟶ T.obj (X i, Y i)} {ι : ∀ i, T.obj (X i, Y i) ⟶ p}, ∑ i, π i ≫ ι i = 𝟙 p →
        (G.map f).app p = ∑ i, (G.obj j).map (π i) ≫ (G.flip.obj (T.obj (X i, Y i))).map f ≫
          (G.obj j').map (ι i) := by
    intro j j' f p n X Y π ι hs
    have := (hG j').1
    rw [← Category.comp_id ((G.map f).app p), ← (G.obj j').map_id, ← hs, Functor.map_sum,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Functor.map_comp, ← (G.map f).naturality_assoc]
    rfl
  refine ⟨fun f f' p => ?_, fun a f p => ?_, fun j _ _ g g' => ?_, fun j _ _ a g => ?_⟩
  · obtain ⟨n, X, Y, π, ι, hs⟩ := hT.exists_sum_comp_eq_id p
    have := fun c => (h c).1
    simp only [key _ p hs, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
      Finset.sum_add_distrib]
  · obtain ⟨n, X, Y, π, ι, hs⟩ := hT.exists_sum_comp_eq_id p
    have := fun c => (h c).2
    simp only [key _ p hs, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum]
  · have := (hG j).1
    exact (G.obj j).map_add
  · have := (hG j).2
    exact (G.obj j).map_smul a g

end Parameter

section Product

variable {X₁ : Type u} [Category.{v} X₁] [Preadditive X₁] [Linear k X₁]
  {X₂ : Type u} [Category.{v} X₂] [Preadditive X₂] [Linear k X₂]
  {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  {Y₁ : Type u} [Category.{v} Y₁] [Preadditive Y₁] [Linear k Y₁]
  {Y₂ : Type u} [Category.{v} Y₂] [Preadditive Y₂] [Linear k Y₂]
  {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  {Z₁ : Type u} [Category.{v} Z₁] [Preadditive Z₁] [Linear k Z₁]
  {Z₂ : Type u} [Category.{v} Z₂] [Preadditive Z₂] [Linear k Z₂]
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]

/-- The functor `((x₁, x₂), (y₁, y₂)) ↦ U (G₁ (x₁, y₁), G₂ (x₂, y₂))`. -/
def pairBifunctor (G₁ : X₁ ⥤ Y₁ ⥤ Z₁) (G₂ : X₂ ⥤ Y₂ ⥤ Z₂) (U : Z₁ × Z₂ ⥤ Z) :
    X₁ × X₂ ⥤ Y₁ × Y₂ ⥤ Z where
  obj x := (G₁.obj x.1).prod (G₂.obj x.2) ⋙ U
  map f := Functor.whiskerRight (NatTrans.prod (G₁.map f.1) (G₂.map f.2)) U
  map_id x := by
    ext y
    change U.map (Prod.mkHom ((G₁.map (𝟙 x.1)).app y.1) ((G₂.map (𝟙 x.2)).app y.2)) = _
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact U.map_id _
  map_comp f g := by
    ext y
    change U.map (Prod.mkHom ((G₁.map (f.1 ≫ g.1)).app y.1) ((G₂.map (f.2 ≫ g.2)).app y.2)) =
      U.map (Prod.mkHom _ _) ≫ U.map (Prod.mkHom _ _)
    rw [← U.map_comp, Functor.map_comp, Functor.map_comp]
    rfl

/-- The functor `(x₁, x₂) ↦ U (H₁ x₁, H₂ x₂)` is linear in each variable. -/
theorem isBilinearCurried_prod_comp {U : Z₁ × Z₂ ⥤ Z} (hU : IsDeligneProduct k U) (H₁ : X₁ ⥤ Z₁)
    (H₂ : X₂ ⥤ Z₂) (h₁ : H₁.Additive ∧ H₁.Linear k) (h₂ : H₂.Additive ∧ H₂.Linear k) :
    IsBilinearCurried k (Functor.curry.obj (H₁.prod H₂ ⋙ U)) := by
  obtain ⟨_, _⟩ := h₁
  obtain ⟨_, _⟩ := h₂
  have hb := hU.isBilinearCurried
  have hl : ∀ {x x' : X₁} (f : x ⟶ x') (y : X₂),
      ((Functor.curry.obj (H₁.prod H₂ ⋙ U)).map f).app y =
        ((Functor.curry.obj U).map (H₁.map f)).app (H₂.obj y) := fun f y => by
    change U.map (Prod.mkHom (H₁.map f) (H₂.map (𝟙 y))) = U.map (Prod.mkHom (H₁.map f) (𝟙 _))
    rw [H₂.map_id]
  have hr : ∀ (x : X₁) {y y' : X₂} (g : y ⟶ y'),
      ((Functor.curry.obj (H₁.prod H₂ ⋙ U)).obj x).map g =
        ((Functor.curry.obj U).obj (H₁.obj x)).map (H₂.map g) := fun x _ _ g => by
    change U.map (Prod.mkHom (H₁.map (𝟙 x)) (H₂.map g)) = U.map (Prod.mkHom (𝟙 _) (H₂.map g))
    rw [H₁.map_id]
  refine ⟨fun f f' y => ?_, fun a f y => ?_, fun x _ _ g g' => ?_, fun x _ _ a g => ?_⟩
  · rw [hl, hl, hl, H₁.map_add, hb.add_left]
  · rw [hl, hl, H₁.map_smul, hb.smul_left]
  · rw [hr, hr, hr, H₂.map_add, hb.add_right]
  · rw [hr, hr, H₂.map_smul, hb.smul_right]

variable [IsLocallyFinite k X₁] [IsSemisimple X₁] [IsLocallyFinite k X₂] [IsSemisimple X₂]
  [IsLocallyFinite k X] [IsSemisimple X] [IsLocallyFinite k Y₁] [IsSemisimple Y₁]
  [IsLocallyFinite k Y₂] [IsSemisimple Y₂] [IsLocallyFinite k Y] [IsSemisimple Y]
  [IsLocallyFinite k Z]
  {S : X₁ × X₂ ⥤ X} {T : Y₁ × Y₂ ⥤ Y} {U : Z₁ × Z₂ ⥤ Z}

/-- Functors of two variables between the factors of Deligne products of semisimple categories,
linear in each variable, have a product, linear in each variable. -/
theorem exists_productBifunctor (hS : IsDeligneProduct k S) (hT : IsDeligneProduct k T)
    (hU : IsDeligneProduct k U) (G₁ : X₁ ⥤ Y₁ ⥤ Z₁) [IsBilinearCurried k G₁]
    (G₂ : X₂ ⥤ Y₂ ⥤ Z₂) [IsBilinearCurried k G₂] :
    ∃ G : X ⥤ Y ⥤ Z, IsRightExactBilinear k G ∧
      Nonempty (S ⋙ G ⋙ (Functor.whiskeringLeft (Y₁ × Y₂) Y Z).obj T ≅
        pairBifunctor G₁ G₂ U) := by
  have hZ : ∃ a : Abelian Z, a.toPreadditive = ‹Preadditive Z› := IsLocallyFinite.abelian (k := k)
  let F := pairBifunctor G₁ G₂ U
  have hF : ∀ x, IsBilinearCurried k (Functor.curry.obj (F.obj x)) := fun x =>
    isBilinearCurried_prod_comp hU (G₁.obj x.1) (G₂.obj x.2)
      ⟨IsBilinearCurried.additive_obj (k := k) _ _, IsBilinearCurried.linear_obj _ _⟩
      ⟨IsBilinearCurried.additive_obj (k := k) _ _, IsBilinearCurried.linear_obj _ _⟩
  have hF' : ∀ y, IsBilinearCurried k (Functor.curry.obj (F.flip.obj y)) := fun y =>
    isBilinearCurried_prod_comp hU (G₁.flip.obj y.1) (G₂.flip.obj y.2)
      ⟨IsBilinearCurried.additive_obj (k := k) _ _, IsBilinearCurried.linear_obj _ _⟩
      ⟨IsBilinearCurried.additive_obj (k := k) _ _, IsBilinearCurried.linear_obj _ _⟩
  obtain ⟨H, hH, ⟨e₁⟩⟩ := hT.isDeligneTensorProduct.exists_functor_iso_uncurry hZ F fun x =>
    have := hF x
    isRightExactBilinear_of_isSemisimple hZ _
  rw [Functor.uncurry_obj_curry_obj] at e₁
  have hF'' : ∀ y, IsRightExactBilinear k (Functor.curry.obj (F.flip.obj y)) := fun y =>
    have := hF' y
    isRightExactBilinear_of_isSemisimple hZ _
  have hL : ∀ x₂, IsBilinearCurried k (Prod.sectL X₁ x₂ ⋙ H) := fun x₂ =>
    isBilinearCurried_of_obj hT _ (fun x₁ => ⟨(hH (x₁, x₂)).1, (hH (x₁, x₂)).2.1⟩) fun c => by
      have i : (Prod.sectL X₁ x₂ ⋙ H).flip.obj (T.obj c) ≅
          (Functor.curry.obj (F.flip.obj c)).flip.obj x₂ :=
        NatIso.ofComponents (fun x₁ => (e₁.app (x₁, x₂)).app c) fun f =>
          congrArg (fun t => t.app c) (e₁.hom.naturality ((Prod.sectL X₁ x₂).map f))
      have h := IsRightExactLinear.of_iso i.symm ((hF'' c).2 x₂)
      exact ⟨h.1, h.2.1⟩
  have hR : ∀ x₁, IsBilinearCurried k (Prod.sectR x₁ X₂ ⋙ H) := fun x₁ =>
    isBilinearCurried_of_obj hT _ (fun x₂ => ⟨(hH (x₁, x₂)).1, (hH (x₁, x₂)).2.1⟩) fun c => by
      have i : (Prod.sectR x₁ X₂ ⋙ H).flip.obj (T.obj c) ≅
          (Functor.curry.obj (F.flip.obj c)).obj x₁ :=
        NatIso.ofComponents (fun x₂ => (e₁.app (x₁, x₂)).app c) fun f =>
          congrArg (fun t => t.app c) (e₁.hom.naturality ((Prod.sectR x₁ X₂).map f))
      have h := IsRightExactLinear.of_iso i.symm ((hF'' c).1 x₁)
      exact ⟨h.1, h.2.1⟩
  have hH' : ∀ y, IsBilinearCurried k (Functor.curry.obj (H.flip.obj y)) := fun y =>
    { add_left := fun f f' x₂ => (hL x₂).add_left f f' y
      smul_left := fun a f x₂ => (hL x₂).smul_left a f y
      add_right := fun x₁ _ _ g g' => (hR x₁).add_left g g' y
      smul_right := fun x₁ _ _ a g => (hR x₁).smul_left a g y }
  obtain ⟨K, hK, ⟨e₂⟩⟩ := hS.isDeligneTensorProduct.exists_functor_iso_uncurry hZ H.flip fun y =>
    have := hH' y
    isRightExactBilinear_of_isSemisimple hZ _
  rw [Functor.uncurry_obj_curry_obj] at e₂
  have e₂' : S ⋙ K.flip ≅ H := (flipFunctor _ _ _).mapIso e₂
  have hK' : IsBilinearCurried k K := isBilinearCurried_of_obj hS K
    (fun y => ⟨(hK y).1, (hK y).2.1⟩) fun c =>
      have h := IsRightExactLinear.of_iso (e₂'.app c).symm (hH c)
      ⟨h.1, h.2.1⟩
  exact ⟨K.flip, isRightExactBilinear_of_isSemisimple hZ _, ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e₂' _ ≪≫ e₁⟩⟩

end Product

end FurtherTheorems.CentreMonoidality
