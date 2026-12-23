/-
A pseudofunctor conjugated to a point, as a functor between modules of endomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit

/-!
# The action of endomorphisms along a conjugated pseudofunctor

Let `F : B ⥤ᵖ C` and let `e : a ≌ F o`. The functor `x ↦ e ≫ F x` on the 1-morphisms out of `o`
commutes with precomposition by endomorphisms, these being carried by the monoidal functor
`p ↦ e ≫ F p ≫ e⁻¹`.

## Main definitions and results

* `HigherFusion.Reduction.transfer`: the functor `x ↦ e ≫ F x`.
* `HigherFusion.Reduction.transferAct`: its compatibility with precomposition.
* `HigherFusion.Reduction.transferAct_comp`, `HigherFusion.Reduction.transferAct_one`: the two
  laws of a module functor over `F.endFunctor o ⋙ e.endFunctor`.
* `HigherFusion.Reduction.shiftAct_comp`: the action of endomorphisms of `a` through a section
  of that monoidal functor is associative.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion.Reduction

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Bicategory.{w, v} C]
  (F : B ⥤ᵖ C) {o : B} {a : C} (e : Bicategory.Equivalence a (F.obj o))

/-- The functor `x ↦ e ≫ F x`. -/
@[simps]
def transfer (c : B) : (o ⟶ c) ⥤ (a ⟶ F.obj c) where
  obj x := e.hom ≫ F.map x
  map η := e.hom ◁ F.map₂ η

/-- Contraction of `e⁻¹ ≫ e`: the action of a conjugate on a 1-morphism out of `a` through `e`. -/
def conjugateAct {d : C} (p : F.obj o ⟶ F.obj o) (x : F.obj o ⟶ d) :
    (e.hom ≫ p ≫ e.inv) ≫ e.hom ≫ x ≅ e.hom ≫ p ≫ x :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫
    whiskerLeftIso p ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit x ≪≫ λ_ x))

theorem conjugateAct_naturality_left {d : C} {p p' : F.obj o ⟶ F.obj o} (η : p ⟶ p')
    (x : F.obj o ⟶ d) :
    (e.hom ◁ η ▷ e.inv) ▷ (e.hom ≫ x) ≫ (conjugateAct F e p' x).hom =
      (conjugateAct F e p x).hom ≫ e.hom ◁ η ▷ x := by
  simp only [conjugateAct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ (η ▷ (e.inv ≫ e.hom) ≫ p' ◁ e.counit.hom) ▷ x ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ (p ◁ e.counit.hom ≫ η ▷ 𝟙 _) ▷ x ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

theorem conjugateAct_naturality_right {d : C} (p : F.obj o ⟶ F.obj o) {x x' : F.obj o ⟶ d}
    (θ : x ⟶ x') :
    (e.hom ≫ p ≫ e.inv) ◁ e.hom ◁ θ ≫ (conjugateAct F e p x').hom =
      (conjugateAct F e p x).hom ≫ e.hom ◁ p ◁ θ := by
  simp only [conjugateAct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ p ◁ ((e.inv ≫ e.hom) ◁ θ ≫ e.counit.hom ▷ x') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ p ◁ (e.counit.hom ▷ x ≫ 𝟙 _ ◁ θ) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

theorem conjugateAct_comp {d : C} (p q : F.obj o ⟶ F.obj o) (x : F.obj o ⟶ d) :
    (e.endFunctorCompIso p q).hom ▷ (e.hom ≫ x) ≫ (conjugateAct F e (p ≫ q) x).hom =
      (α_ _ _ _).hom ≫ (e.hom ≫ p ≫ e.inv) ◁ (conjugateAct F e q x).hom ≫
        (conjugateAct F e p (q ≫ x)).hom ≫ e.hom ◁ (α_ p q x).inv := by
  simp only [conjugateAct, Equivalence.endFunctorCompIso, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ p ◁ (e.counit.hom ▷ (q ≫ e.inv ≫ e.hom) ≫
        𝟙 _ ◁ q ◁ e.counit.hom) ▷ x ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ p ◁ ((e.inv ≫ e.hom) ◁ q ◁ e.counit.hom ≫
        e.counit.hom ▷ (q ≫ 𝟙 _)) ▷ x ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

theorem conjugateAct_one {d : C} (x : F.obj o ⟶ d) :
    (e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm).hom ▷ (e.hom ≫ x) ≫
        (conjugateAct F e (𝟙 _) x).hom =
      (λ_ _).hom ≫ e.hom ◁ (λ_ x).inv := by
  simp only [conjugateAct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ leftZigzag e.unit.hom e.counit.hom ▷ x ⊗≫ 𝟙 _ := by
        simp only [leftZigzag]
        bicategory
    _ = _ := by
        rw [e.left_triangle_hom]
        bicategory

/-- The transfer commutes with precomposition by endomorphisms of `o`. -/
def transferAct {c : B} (p : o ⟶ o) (x : o ⟶ c) :
    (e.hom ≫ F.map p ≫ e.inv) ≫ e.hom ≫ F.map x ≅ e.hom ≫ F.map (p ≫ x) :=
  conjugateAct F e (F.map p) (F.map x) ≪≫ whiskerLeftIso e.hom (F.mapComp p x).symm

theorem transferAct_naturality {c : B} {p p' : o ⟶ o} (η : p ⟶ p') {x x' : o ⟶ c} (θ : x ⟶ x') :
    ((e.hom ◁ F.map₂ η ▷ e.inv) ▷ (e.hom ≫ F.map x) ≫
        (e.hom ≫ F.map p' ≫ e.inv) ◁ e.hom ◁ F.map₂ θ) ≫ (transferAct F e p' x').hom =
      (transferAct F e p x).hom ≫ e.hom ◁ F.map₂ (η ▷ x ≫ p' ◁ θ) := by
  simp only [transferAct, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [reassoc_of% (conjugateAct_naturality_right F e (F.map p') (F.map₂ θ)),
    reassoc_of% (conjugateAct_naturality_left F e (F.map₂ η) (F.map x))]
  simp only [← Bicategory.whiskerLeft_comp, F.map₂_comp, F.map₂_whisker_left,
    F.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc]

/-- The transfer of a composite of endomorphisms. -/
theorem transferAct_comp {c : B} (p q : o ⟶ o) (x : o ⟶ c) :
    ((e.endFunctorCompIso (F.map p) (F.map q)).hom ≫
        e.hom ◁ (F.mapComp p q).inv ▷ e.inv) ▷ (e.hom ≫ F.map x) ≫
        (transferAct F e (p ≫ q) x).hom =
      (α_ _ _ _).hom ≫ (e.hom ≫ F.map p ≫ e.inv) ◁ (transferAct F e q x).hom ≫
        (transferAct F e p (q ≫ x)).hom ≫ e.hom ◁ F.map₂ (α_ p q x).inv := by
  simp only [transferAct, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (conjugateAct_naturality_left F e (F.mapComp p q).inv (F.map x)),
    reassoc_of% (conjugateAct_comp F e (F.map p) (F.map q) (F.map x)),
    reassoc_of% (conjugateAct_naturality_right F e (F.map p) (F.mapComp q x).inv)]
  simp only [← Bicategory.whiskerLeft_comp]
  have h : (α_ (F.map p) (F.map q) (F.map x)).inv ≫ (F.mapComp p q).inv ▷ F.map x ≫
      (F.mapComp (p ≫ q) x).inv =
      F.map p ◁ (F.mapComp q x).inv ≫ (F.mapComp p (q ≫ x)).inv ≫ F.map₂ (α_ p q x).inv := by
    refine (cancel_mono (F.map₂Iso (α_ p q x)).hom).1 ?_
    change _ ≫ F.map₂ (α_ p q x).hom = _ ≫ F.map₂ (α_ p q x).hom
    simp only [Category.assoc]
    rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, Category.comp_id, F.map₂_associator]
    simp
  rw [h]

/-- The transfer at an identity. -/
theorem transferAct_one {c : B} (x : o ⟶ c) :
    ((e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm).hom ≫
        e.hom ◁ (F.mapId o).inv ▷ e.inv) ▷ (e.hom ≫ F.map x) ≫
        (transferAct F e (𝟙 o) x).hom ≫ e.hom ◁ F.map₂ (λ_ x).hom =
      (λ_ _).hom := by
  simp only [transferAct, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (conjugateAct_naturality_left F e (F.mapId o).inv (F.map x))]
  have h := conjugateAct_one F e (F.map x)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Bicategory.comp_whiskerRight,
    Category.assoc] at h
  rw [reassoc_of% h]
  simp only [← Bicategory.whiskerLeft_comp, F.map₂_left_unitor]
  simp

/-- An endomorphism `p` of `a` that is the conjugate of an endomorphism `j` of `o` acts on the
transfer as `j`. -/
def shiftAct {c : B} {p : a ⟶ a} {j : o ⟶ o} (ν : e.hom ≫ F.map j ≫ e.inv ≅ p) (x : o ⟶ c) :
    p ≫ e.hom ≫ F.map x ≅ e.hom ≫ F.map (j ≫ x) :=
  whiskerRightIso ν.symm _ ≪≫ transferAct F e j x

theorem shiftAct_naturality {c : B} {p p' : a ⟶ a} {j j' : o ⟶ o}
    (ν : e.hom ≫ F.map j ≫ e.inv ≅ p) (ν' : e.hom ≫ F.map j' ≫ e.inv ≅ p') {η : p ⟶ p'}
    {η' : j ⟶ j'} (h : e.hom ◁ F.map₂ η' ▷ e.inv ≫ ν'.hom = ν.hom ≫ η) {x x' : o ⟶ c}
    (θ : x ⟶ x') :
    (η ▷ (e.hom ≫ F.map x) ≫ p' ◁ e.hom ◁ F.map₂ θ) ≫ (shiftAct F e ν' x').hom =
      (shiftAct F e ν x).hom ≫ e.hom ◁ F.map₂ (η' ▷ x ≫ j' ◁ θ) := by
  have h' : η ≫ ν'.inv = ν.inv ≫ e.hom ◁ F.map₂ η' ▷ e.inv := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [shiftAct, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← Bicategory.comp_whiskerRight_assoc, h',
    Bicategory.comp_whiskerRight_assoc, ← transferAct_naturality F e η' θ]
  simp only [Category.assoc]

theorem shiftAct_whiskerLeft {c : B} {p : a ⟶ a} {j : o ⟶ o}
    (ν : e.hom ≫ F.map j ≫ e.inv ≅ p) {x x' : o ⟶ c} (θ : x ⟶ x') :
    p ◁ e.hom ◁ F.map₂ θ ≫ (shiftAct F e ν x').hom =
      (shiftAct F e ν x).hom ≫ e.hom ◁ F.map₂ (j ◁ θ) := by
  simpa using shiftAct_naturality F e ν ν (η := 𝟙 p) (η' := 𝟙 j) (by simp) θ

/-- Acting through a section compatible with composition is associative. -/
theorem shiftAct_comp {c : B} {p q : a ⟶ a} {i j l : o ⟶ o}
    (νp : e.hom ≫ F.map i ≫ e.inv ≅ p) (νq : e.hom ≫ F.map j ≫ e.inv ≅ q)
    (νl : e.hom ≫ F.map l ≫ e.inv ≅ p ≫ q) (μ : i ≫ j ⟶ l)
    (h : ((e.endFunctorCompIso (F.map i) (F.map j)).hom ≫
        e.hom ◁ (F.mapComp i j).inv ▷ e.inv) ≫ e.hom ◁ F.map₂ μ ▷ e.inv ≫ νl.hom =
      νp.hom ▷ (e.hom ≫ F.map j ≫ e.inv) ≫ p ◁ νq.hom) (x : o ⟶ c) :
    (α_ p q _).hom ≫ p ◁ (shiftAct F e νq x).hom ≫ (shiftAct F e νp (j ≫ x)).hom ≫
        e.hom ◁ F.map₂ ((α_ i j x).inv ≫ μ ▷ x) =
      (shiftAct F e νl x).hom := by
  have h' : νl.inv = p ◁ νq.inv ≫ νp.inv ▷ (e.hom ≫ F.map j ≫ e.inv) ≫
      (((e.endFunctorCompIso (F.map i) (F.map j)).hom ≫
        e.hom ◁ (F.mapComp i j).inv ▷ e.inv) ≫ e.hom ◁ F.map₂ μ ▷ e.inv) := by
    rw [← cancel_mono νl.hom, Iso.inv_hom_id]
    simp only [Category.assoc] at h ⊢
    rw [h, ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Category.id_comp, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  have hn := transferAct_naturality F e μ (𝟙 x)
  simp only [F.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at hn
  have hc := transferAct_comp F e i j x
  simp only [Bicategory.comp_whiskerRight, Category.assoc] at hc
  simp only [shiftAct, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    Bicategory.whiskerLeft_comp]
  rw [h']
  simp only [Bicategory.comp_whiskerRight, Category.assoc, hn, reassoc_of% hc, F.map₂_comp,
    Bicategory.whiskerLeft_comp]
  calc _ = (α_ p q _).hom ≫ p ◁ νq.inv ▷ (e.hom ≫ F.map x) ≫
        (p ◁ (transferAct F e j x).hom ≫ νp.inv ▷ (e.hom ≫ F.map (j ≫ x))) ≫
        (transferAct F e i (j ≫ x)).hom ≫
          e.hom ◁ F.map₂ (α_ i j x).inv ≫ e.hom ◁ F.map₂ (μ ▷ x) := by
        simp only [Category.assoc]
    _ = _ := by
        rw [whisker_exchange]
        simp

/-- Acting through a section compatible with the identities is unital. -/
theorem shiftAct_one {c : B} {j : o ⟶ o} (ν : e.hom ≫ F.map j ≫ e.inv ≅ 𝟙 a) (u : 𝟙 o ⟶ j)
    (v : j ⟶ 𝟙 o) (huv : u ≫ v = 𝟙 _)
    (h : ((e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm).hom ≫
        e.hom ◁ (F.mapId o).inv ▷ e.inv) ≫ e.hom ◁ F.map₂ u ▷ e.inv ≫ ν.hom = 𝟙 _) (x : o ⟶ c) :
    (shiftAct F e ν x).hom ≫ e.hom ◁ F.map₂ (v ▷ x ≫ (λ_ x).hom) = (λ_ _).hom := by
  have h' : ν.inv = ((e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm).hom ≫
      e.hom ◁ (F.mapId o).inv ▷ e.inv) ≫ e.hom ◁ F.map₂ u ▷ e.inv := by
    rw [← cancel_mono ν.hom, Iso.inv_hom_id, Category.assoc, h]
  have hn := transferAct_naturality F e u (𝟙 x)
  simp only [F.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at hn
  simp only [shiftAct, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [h', Bicategory.comp_whiskerRight, Category.assoc, reassoc_of% hn,
    ← Bicategory.whiskerLeft_comp, ← F.map₂_comp, ← Bicategory.comp_whiskerRight_assoc, huv,
    Bicategory.id_whiskerRight, Category.id_comp]
  exact transferAct_one F e x

end HigherFusion.Reduction

end
