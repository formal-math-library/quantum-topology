import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.LineatorGenerators
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.TC.Product

/-!
# Half-braidings on a Deligne product of finite tensor categories

A half-braiding on an object of a Deligne product `C ⊠ D` of finite tensor categories is
determined by its values at the objects `U ⊠ V`, and a half-braiding of an object `X` of `C`
gives one on `X ⊠ 𝟙`.
-/

namespace Published2.DeligneCentre

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v₁ v₂ u₁ u₂

section Crossing

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (F : B ⥤ E) [F.Monoidal]

/-- The crossing `F Z ⊗ F U ≅ F U ⊗ F Z` that a monoidal functor `F` makes of a half-braiding
on `Z`. -/
def crossing {Z : B} (b : HalfBraiding Z) (U : B) : F.obj Z ⊗ F.obj U ≅ F.obj U ⊗ F.obj Z :=
  Functor.Monoidal.μIso F Z U ≪≫ F.mapIso (b.β U) ≪≫ (Functor.Monoidal.μIso F U Z).symm

theorem crossing_naturality {Z : B} (b : HalfBraiding Z) {U V : B} (f : U ⟶ V) :
    F.obj Z ◁ F.map f ≫ (crossing F b V).hom = (crossing F b U).hom ≫ F.map f ▷ F.obj Z := by
  simp only [crossing, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [μ_natural_right_assoc, ← Functor.map_comp_assoc, b.naturality, Functor.map_comp_assoc,
    δ_natural_left]

theorem crossing_tensor {Z : B} (b : HalfBraiding Z) (U V : B) :
    F.obj Z ◁ μ F U V ≫ (crossing F b (U ⊗ V)).hom =
      (α_ _ _ _).inv ≫ (crossing F b U).hom ▷ F.obj V ≫ (α_ _ _ _).hom ≫
        F.obj U ◁ (crossing F b V).hom ≫ (α_ _ _ _).inv ≫ μ F U V ▷ F.obj Z := by
  simp only [crossing, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, b.monoidal, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc]
  rw [Category.comp_id]

/-- A monoidal functor takes a morphism over `P ⊗ Q ⟶ Q ⊗ P` to one over its image. -/
theorem μ_map_comm {P Q R S : B} {m : P ⊗ Q ⟶ R} {m' : Q ⊗ P ⟶ S} {g : R ⟶ S}
    {b : P ⊗ Q ⟶ Q ⊗ P} (h : m ≫ g = b ≫ m') :
    (μ F P Q ≫ F.map m) ≫ F.map g = (μ F P Q ≫ F.map b ≫ δ F Q P) ≫ μ F Q P ≫ F.map m' := by
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, h]

variable {Z U V W : E}

/-- A composite of two morphisms that commute with the crossings with an object `U` does so. -/
theorem comp_comm {f : Z ⟶ V} {g : V ⟶ W} {a : Z ⊗ U ⟶ U ⊗ Z} {b : V ⊗ U ⟶ U ⊗ V}
    {c : W ⊗ U ⟶ U ⊗ W} (hf : f ▷ U ≫ b = a ≫ U ◁ f) (hg : g ▷ U ≫ c = b ≫ U ◁ g) :
    (f ≫ g) ▷ U ≫ c = a ≫ U ◁ (f ≫ g) := by
  rw [comp_whiskerRight, Category.assoc, hg, reassoc_of% hf, MonoidalCategory.whiskerLeft_comp]

/-- The composite crossing of `Z` with `U ⊗ V` is natural in `V`. -/
private theorem hexagon_naturality_right (c : Z ⊗ U ⟶ U ⊗ Z) {b : Z ⊗ V ⟶ V ⊗ Z}
    {b' : Z ⊗ W ⟶ W ⊗ Z} {f : V ⟶ W} (h : Z ◁ f ≫ b' = b ≫ f ▷ Z) :
    Z ◁ U ◁ f ≫ (α_ _ _ _).inv ≫ c ▷ W ≫ (α_ _ _ _).hom ≫ U ◁ b' ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ c ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ b ≫ (α_ _ _ _).inv) ≫ (U ◁ f) ▷ Z := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]
  simp only [Category.assoc]

/-- The composite crossing of `Z` with `U ⊗ V` is natural in `U`. -/
private theorem hexagon_naturality_left {c : Z ⊗ U ⟶ U ⊗ Z} {c' : Z ⊗ W ⟶ W ⊗ Z}
    (b : Z ⊗ V ⟶ V ⊗ Z) {f : U ⟶ W} (h : Z ◁ f ≫ c' = c ≫ f ▷ Z) :
    Z ◁ f ▷ V ≫ (α_ _ _ _).inv ≫ c' ▷ V ≫ (α_ _ _ _).hom ≫ W ◁ b ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ c ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ b ≫ (α_ _ _ _).inv) ≫ (f ▷ V) ▷ Z := by
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp only [Category.assoc]

end Crossing

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, u} k}
  (T : FinTensorCat.Product C D E)

/-- Two half-braidings on an object of `C ⊠ D` are equal when they agree at the objects
`U ⊠ V`. -/
theorem halfBraiding_ext {Z : E.carrier} {b b' : HalfBraiding Z}
    (h : ∀ p, (b.β (T.functor.obj p)).hom = (b'.β (T.functor.obj p)).hom) : b = b' := by
  let F : ∀ _ : HalfBraiding Z, tensorLeft Z ⟶ tensorRight Z := fun c =>
    { app := fun U => (c.β U).hom, naturality := fun _ _ f => c.naturality f }
  have e : F b = F b' := T.isDeligneTensorProduct.natTrans_ext E.isFiniteAbelian.abelian
    (E.tensor_bilinear.1 Z) (E.tensor_bilinear.2 Z) fun m n => h (m, n)
  have e' : b.β = b'.β := by
    ext U
    exact congrArg (fun t => t.app U) e
  cases b
  cases b'
  congr

/-- A morphism of objects of `C ⊠ D` commutes with half-braidings on them when it does at the
objects `U ⊠ V`. -/
theorem comm_of_forall {Z Z' : E.carrier} {b : HalfBraiding Z} {b' : HalfBraiding Z'} {f : Z ⟶ Z'}
    (h : ∀ p, f ▷ T.functor.obj p ≫ (b'.β (T.functor.obj p)).hom =
      (b.β (T.functor.obj p)).hom ≫ T.functor.obj p ◁ f) (U : E.carrier) :
    f ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ f := by
  let s : tensorLeft Z ⟶ tensorRight Z' :=
    { app := fun U => f ▷ U ≫ (b'.β U).hom
      naturality := fun U V g => by
        change Z ◁ g ≫ _ = _ ≫ g ▷ Z'
        rw [whisker_exchange_assoc, b'.naturality, Category.assoc] }
  let t : tensorLeft Z ⟶ tensorRight Z' :=
    { app := fun U => (b.β U).hom ≫ U ◁ f
      naturality := fun U V g => by
        change Z ◁ g ≫ _ = _ ≫ g ▷ Z'
        rw [b.naturality_assoc, ← whisker_exchange, Category.assoc] }
  have e : s = t := T.isDeligneTensorProduct.natTrans_ext E.isFiniteAbelian.abelian
    (E.tensor_bilinear.1 Z) (E.tensor_bilinear.2 Z') fun m n => h (m, n)
  exact congrArg (fun r => r.app U) e

/-- A half-braiding on an object `Z` of `C × D` gives one on its image in `C ⊠ D`. -/
theorem exists_halfBraiding {Z : C.carrier × D.carrier} (b : HalfBraiding Z) :
    ∃ c : HalfBraiding (T.functor.obj Z),
      ∀ p, (c.β (T.functor.obj p)).hom = (crossing T.functor b p).hom := by
  have hE := E.isFiniteAbelian.abelian
  have hl := E.tensor_bilinear.1
  have hr := E.tensor_bilinear.2
  obtain ⟨γ, hγ⟩ := T.isDeligneTensorProduct.exists_natTrans_app hE (hl (T.functor.obj Z))
    (hr (T.functor.obj Z)) (fun m n => (crossing T.functor b (m, n)).hom) (by
      intro m m' n n' f g
      have e : (((Functor.curry.obj T.functor).map f).app n ≫
          ((Functor.curry.obj T.functor).obj m').map g) = T.functor.map (Prod.mkHom f g) := by
        simp [← Functor.map_comp]
      rw [e]
      exact crossing_naturality T.functor b (U := (m, n)) (V := (m', n')) (Prod.mkHom f g))
  have : IsIso γ := T.isDeligneTensorProduct.isIso_of_isIso_app hE (hl _) (hr _) γ (by
    intro m n
    rw [hγ]
    infer_instance)
  have hγ' : ∀ p, γ.app (T.functor.obj p) = (crossing T.functor b p).hom := fun p => hγ p.1 p.2
  have h1 : ∀ p q, γ.app (T.functor.obj p ⊗ T.functor.obj q) =
      (α_ _ _ _).inv ≫ γ.app (T.functor.obj p) ▷ T.functor.obj q ≫ (α_ _ _ _).hom ≫
        T.functor.obj p ◁ γ.app (T.functor.obj q) ≫ (α_ _ _ _).inv := by
    intro p q
    rw [← cancel_mono (μ T.functor p q ▷ T.functor.obj Z)]
    refine (γ.naturality (μ T.functor p q)).symm.trans ?_
    rw [hγ' (p ⊗ q), hγ' p, hγ' q]
    refine (crossing_tensor T.functor b p q).trans ?_
    simp only [Category.assoc]
  -- both sides are natural in the two variables, and right exact linear
  have h2 : ∀ p V, γ.app (T.functor.obj p ⊗ V) =
      (α_ _ _ _).inv ≫ γ.app (T.functor.obj p) ▷ V ≫ (α_ _ _ _).hom ≫
        T.functor.obj p ◁ γ.app V ≫ (α_ _ _ _).inv := by
    intro p V
    let s : tensorLeft (T.functor.obj p) ⋙ tensorLeft (T.functor.obj Z) ⟶
        tensorLeft (T.functor.obj p) ⋙ tensorRight (T.functor.obj Z) :=
      Functor.whiskerLeft _ γ
    let t : tensorLeft (T.functor.obj p) ⋙ tensorLeft (T.functor.obj Z) ⟶
        tensorLeft (T.functor.obj p) ⋙ tensorRight (T.functor.obj Z) :=
      { app := fun V => (α_ _ _ _).inv ≫ γ.app (T.functor.obj p) ▷ V ≫ (α_ _ _ _).hom ≫
          T.functor.obj p ◁ γ.app V ≫ (α_ _ _ _).inv
        naturality := by
          intro V W f
          have h : T.functor.obj Z ◁ f ≫ γ.app W = γ.app V ≫ f ▷ T.functor.obj Z := γ.naturality f
          exact hexagon_naturality_right _ h }
    have e : s = t := T.isDeligneTensorProduct.natTrans_ext hE ((hl _).comp (hl _))
      ((hl _).comp (hr _)) fun m n => h1 p (m, n)
    exact congrArg (fun r => r.app V) e
  have h3 : ∀ U V, γ.app (U ⊗ V) =
      (α_ _ _ _).inv ≫ γ.app U ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ γ.app V ≫ (α_ _ _ _).inv := by
    intro U V
    let s : tensorRight V ⋙ tensorLeft (T.functor.obj Z) ⟶
        tensorRight V ⋙ tensorRight (T.functor.obj Z) :=
      Functor.whiskerLeft _ γ
    let t : tensorRight V ⋙ tensorLeft (T.functor.obj Z) ⟶
        tensorRight V ⋙ tensorRight (T.functor.obj Z) :=
      { app := fun U => (α_ _ _ _).inv ≫ γ.app U ▷ V ≫ (α_ _ _ _).hom ≫
          U ◁ γ.app V ≫ (α_ _ _ _).inv
        naturality := by
          intro U W f
          have h : T.functor.obj Z ◁ f ≫ γ.app W = γ.app U ≫ f ▷ T.functor.obj Z := γ.naturality f
          exact hexagon_naturality_left _ h }
    have e : s = t := T.isDeligneTensorProduct.natTrans_ext hE ((hr _).comp (hl _))
      ((hr _).comp (hr _)) fun m n => h2 (m, n) V
    exact congrArg (fun r => r.app U) e
  exact ⟨⟨fun U => (asIso γ).app U, fun U V => h3 U V, fun f => γ.naturality f⟩, hγ'⟩

end Published2.DeligneCentre
