/-
Families of 1-morphisms indexed by the 1-morphisms from covering objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Lift
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Families over covering objects

A family of 1-morphisms out of the values `F (R i)`, indexed by the 1-morphisms `R i ⟶ X` and
compatible with the 1-morphisms between the objects `R i`, comes from a 1-morphism out of `F X` when
the objects cover `X`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ObjectFamily`: families.
* `FurtherProofs.EmergentFermions.ObjectFamily.exists_realisation`: the 1-morphism of a family.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {ι : Type*}

/-- Composition through the summands of a direct sum, after a 1-morphism. -/
theorem sum_whiskerLeft_biproduct [∀ a b : N, Preadditive (a ⟶ b)] (k : Type w) [Field k]
    [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N] {a b T : N} (f : a ⟶ b) {J : Type*}
    [Fintype J] (S : J → (b ⟶ T)) [HasBiproduct S] {x y : a ⟶ T} (u : ∀ n, x ⟶ f ≫ S n)
    (v : ∀ n, f ≫ S n ⟶ y) :
    (∑ n, u n ≫ f ◁ biproduct.ι S n) ≫ ∑ n, f ◁ biproduct.π S n ≫ v n = ∑ n, u n ≫ v n := by
  have h {n m : J} (hnm : n ≠ m) : f ◁ biproduct.ι S n ≫ f ◁ biproduct.π S m = 0 := by
    have h0 := LocallyLinear.whiskerLeft_smul (k := k) f 0 (0 : S n ⟶ S m)
    rw [← Bicategory.whiskerLeft_comp, biproduct.ι_π_ne _ hnm]
    simpa using h0
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun n _ =>
    (Finset.sum_eq_single n (fun m _ hm => ?_) (by simp)).trans ?_
  · simp only [Category.assoc, reassoc_of% (h hm), zero_comp, comp_zero]
  · simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc f, biproduct.ι_π_self,
      Bicategory.whiskerLeft_id, Category.id_comp]

/-- A family of 1-morphisms out of the values of `F` at given objects, indexed by the 1-morphisms
from these objects to `X`. -/
structure ObjectFamily (R : ι → M) (F : M ⥤ᵖ N) (X : M) (T : N) where
  /-- The underlying functors. -/
  functor (i : ι) : (R i ⟶ X) ⥤ (F.obj (R i) ⟶ T)
  /-- The action of the 1-morphisms between the given objects. -/
  act {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X) :
    F.map a ≫ (functor j).obj x ≅ (functor i).obj (a ≫ x)
  act_naturality_left {i j : ι} {a b : R i ⟶ R j} (η : a ⟶ b) (x : R j ⟶ X) :
    F.map₂ η ▷ (functor j).obj x ≫ (act b x).hom = (act a x).hom ≫ (functor i).map (η ▷ x)
  act_naturality_right {i j : ι} (a : R i ⟶ R j) {x y : R j ⟶ X} (θ : x ⟶ y) :
    F.map a ◁ (functor j).map θ ≫ (act a y).hom = (act a x).hom ≫ (functor i).map (a ◁ θ)
  act_assoc {i j l : ι} (a : R i ⟶ R j) (b : R j ⟶ R l) (x : R l ⟶ X) :
    (F.mapComp a b).hom ▷ (functor l).obj x ≫ (α_ _ _ _).hom ≫ F.map a ◁ (act b x).hom ≫
        (act a (b ≫ x)).hom =
      (act (a ≫ b) x).hom ≫ (functor i).map (α_ a b x).hom

attribute [reassoc] ObjectFamily.act_naturality_left ObjectFamily.act_naturality_right
  ObjectFamily.act_assoc

namespace ObjectFamily

variable {R : ι → M} {F : M ⥤ᵖ N} {X : M} {T : N} (W : ObjectFamily R F X T)

/-- 2-morphisms from a 1-morphism to a family. -/
structure IsTo {g : F.obj X ⟶ T} (u : ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ g ⟶ (W.functor i).obj x) :
    Prop where
  naturality {i : ι} {x y : R i ⟶ X} (η : x ⟶ y) :
    F.map₂ η ▷ g ≫ u y = u x ≫ (W.functor i).map η
  comm {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X) :
    F.map a ◁ u x ≫ (W.act a x).hom = (α_ _ _ _).inv ≫ (F.mapComp a x).inv ▷ g ≫ u (a ≫ x)

/-- 2-morphisms from a family to a 1-morphism. -/
structure IsFrom {g : F.obj X ⟶ T}
    (u : ∀ {i : ι} (x : R i ⟶ X), (W.functor i).obj x ⟶ F.map x ≫ g) : Prop where
  naturality {i : ι} {x y : R i ⟶ X} (η : x ⟶ y) :
    (W.functor i).map η ≫ u y = u x ≫ F.map₂ η ▷ g
  comm {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X) :
    (W.act a x).hom ≫ u (a ≫ x) = F.map a ◁ u x ≫ (α_ _ _ _).inv ≫ (F.mapComp a x).inv ▷ g

variable {W} in
/-- 2-morphisms to a family, after a 2-morphism. -/
theorem IsTo.comp {g : F.obj X ⟶ T}
    {u : ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ g ⟶ (W.functor i).obj x} (hu : W.IsTo u)
    {g' : F.obj X ⟶ T} (i : g' ⟶ g) : W.IsTo fun x => F.map x ◁ i ≫ u x where
  naturality η := by rw [← whisker_exchange_assoc, hu.naturality, Category.assoc]
  comm a x := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, hu.comm,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]

variable {W} in
/-- 2-morphisms from a family, before a 2-morphism. -/
theorem IsFrom.comp {g : F.obj X ⟶ T}
    {u : ∀ {i : ι} (x : R i ⟶ X), (W.functor i).obj x ⟶ F.map x ≫ g} (hu : W.IsFrom u)
    {g' : F.obj X ⟶ T} (i : g ⟶ g') : W.IsFrom fun x => u x ≫ F.map x ◁ i where
  naturality η := by rw [reassoc_of% (hu.naturality η), ← whisker_exchange, Category.assoc]
  comm a x := by
    rw [reassoc_of% (hu.comm a x), Bicategory.whiskerLeft_comp, Category.assoc,
      ← whisker_exchange, associator_inv_naturality_right_assoc]

variable (c : ObjectCover R X)

/-- The value of a family at a composite through an object of a cover. -/
def through (n : c.index) {i : ι} (x : R i ⟶ X) :
    F.map x ≫ F.map (c.back n) ≫ (W.functor _).obj (c.point n) ≅
      (W.functor i).obj ((x ≫ c.back n) ≫ c.point n) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp x (c.back n)).symm _ ≪≫
    W.act (x ≫ c.back n) (c.point n)

/-- The values at composites are natural. -/
theorem through_naturality (n : c.index) {i : ι} {x y : R i ⟶ X} (η : x ⟶ y) :
    F.map₂ η ▷ (F.map (c.back n) ≫ (W.functor _).obj (c.point n)) ≫ (W.through c n y).hom =
      (W.through c n x).hom ≫ (W.functor i).map (η ▷ c.back n ▷ c.point n) := by
  simp only [through, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    ← W.act_naturality_left]
  simp

/-- The values at composites are compatible with the action. -/
theorem through_comm (n : c.index) {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ X) :
    F.map a ◁ (W.through c n x).hom ≫ (W.act a _).hom =
      (α_ _ _ _).inv ≫ (F.mapComp a x).inv ▷ _ ≫ (W.through c n (a ≫ x)).hom ≫
        (W.functor i).map ((α_ a x _).hom ▷ _ ≫ (α_ a (x ≫ _) _).hom) := by
  simp only [through, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    Functor.map_comp, ← W.act_naturality_left_assoc, ← W.act_assoc]
  simp

/-- The value at a point of a cover, carried to the family. -/
theorem isTo_through (n : c.index) :
    W.IsTo (g := F.map (c.back n) ≫ (W.functor _).obj (c.point n)) fun x =>
      (W.through c n x).hom ≫ (W.functor _).map ((α_ _ _ _).hom ≫ x ◁ c.ret n ≫ (ρ_ x).hom) where
  naturality {i x y} η := by
    rw [reassoc_of% (W.through_naturality c n η), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    congr 2
    simp only [Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp
  comm {i j} a x := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, W.act_naturality_right,
      reassoc_of% (W.through_comm c n a x), ← Functor.map_comp]
    congr 4
    simp

/-- A family, carried to its value at a point of a cover. -/
theorem isFrom_through (n : c.index) :
    W.IsFrom (g := F.map (c.back n) ≫ (W.functor _).obj (c.point n)) fun x =>
      (W.functor _).map ((ρ_ x).inv ≫ x ◁ c.sec n ≫ (α_ _ _ _).inv) ≫ (W.through c n x).inv where
  naturality {i x y} η := by
    rw [← cancel_mono (W.through c n y).hom]
    simp only [Category.assoc, W.through_naturality c n η, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, ← Functor.map_comp]
    congr 1
    simp only [← associator_inv_naturality_left, whisker_exchange_assoc]
    simp
  comm {i j} a x := by
    rw [← cancel_mono ((W.through c n (a ≫ x)).hom ≫
      (W.functor i).map ((α_ a x _).hom ▷ _ ≫ (α_ a (x ≫ _) _).hom))]
    simp only [Category.assoc, ← W.through_comm c n a x, Iso.inv_hom_id_assoc,
      ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Category.comp_id, W.act_naturality_right]
    rw [← Functor.map_comp]
    congr 2
    simp

variable {W} [∀ a b : N, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : N, Linear k (a ⟶ b)]
  [LocallyLinear k N]

include k in
/-- A family that is a retract of a 1-morphism is one. -/
theorem exists_of_retract (hc : c.Splits F) (hT : IsIdempotentComplete (F.obj X ⟶ T))
    {S : F.obj X ⟶ T} {b : ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ S ⟶ (W.functor i).obj x}
    {a : ∀ {i : ι} (x : R i ⟶ X), (W.functor i).obj x ⟶ F.map x ≫ S} (hb : W.IsTo b)
    (ha : W.IsFrom a) (hab : ∀ {i : ι} (x : R i ⟶ X), a x ≫ b x = 𝟙 _) :
    ∃ (g : F.obj X ⟶ T) (σ : ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ g ≅ (W.functor i).obj x),
      W.IsTo fun x => (σ x).hom := by
  obtain ⟨E, hE⟩ := c.exists_lift (F := F) (g := S) (h := S) (w := fun x => b x ≫ a x)
    (fun η => by rw [reassoc_of% (hb.naturality η), ha.naturality, Category.assoc])
    (fun d x => by
      have h : b (d ≫ x) = (F.mapComp d x).hom ▷ S ≫ (α_ _ _ _).hom ≫ F.map d ◁ b x ≫
        (W.act d x).hom := by simp [hb.comm d x]
      simp [h, ha.comm d x]) k hc
  have hEE : E ≫ E = E := c.hom_ext k hc fun i => by
    simp [hE, reassoc_of% (hab (c.point i))]
  obtain ⟨g, i, e, hie, hei⟩ := hT.idempotents_split _ E hEE
  refine ⟨g, fun x => ⟨F.map x ◁ i ≫ b x, a x ≫ F.map x ◁ e, ?_, ?_⟩, hb.comp i⟩
  · have h : F.map x ◁ i ≫ (F.map x ◁ E) ≫ F.map x ◁ e = 𝟙 _ := by
      rw [← hei]
      simp [← Bicategory.whiskerLeft_comp, hie]
    simpa [hE] using h
  · have h : a x ≫ F.map x ◁ (e ≫ i) ≫ b x = 𝟙 _ := by
      rw [hei, hE]
      simp [hab x]
    simpa using h

include k in
/-- 2-morphisms to a family can be added. -/
theorem IsTo.sum {J : Type*} [Fintype J] {g : F.obj X ⟶ T}
    {u : J → ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ g ⟶ (W.functor i).obj x}
    (hu : ∀ n, W.IsTo (u n)) : W.IsTo fun x => ∑ n, u n x where
  naturality η := by
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, (hu _).naturality]
  comm a x := by
    simp only [whiskerLeft_sum (k := k), Preadditive.comp_sum, Preadditive.sum_comp, (hu _).comm]

include k in
/-- 2-morphisms from a family can be added. -/
theorem IsFrom.sum {J : Type*} [Fintype J] {g : F.obj X ⟶ T}
    {u : J → ∀ {i : ι} (x : R i ⟶ X), (W.functor i).obj x ⟶ F.map x ≫ g}
    (hu : ∀ n, W.IsFrom (u n)) : W.IsFrom fun x => ∑ n, u n x where
  naturality η := by
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, (hu _).naturality]
  comm a x := by
    simp only [whiskerLeft_sum (k := k), Preadditive.comp_sum, Preadditive.sum_comp, (hu _).comm]

include k in
/-- Families over covering objects are 1-morphisms. -/
theorem exists_realisation (hc : c.Splits F) [HasFiniteBiproducts (F.obj X ⟶ T)]
    (hT : IsIdempotentComplete (F.obj X ⟶ T))
    (hW : ∀ {i : ι} (x : R i ⟶ X),
      ∑ n, (W.functor i).map ((ρ_ x).inv ≫ x ◁ c.part n ≫ (ρ_ x).hom) = 𝟙 _) :
    ∃ (g : F.obj X ⟶ T) (σ : ∀ {i : ι} (x : R i ⟶ X), F.map x ≫ g ≅ (W.functor i).obj x),
      W.IsTo fun x => (σ x).hom := by
  let S (n : c.index) : F.obj X ⟶ T := F.map (c.back n) ≫ (W.functor _).obj (c.point n)
  refine exists_of_retract c k hc hT
    (IsTo.sum k fun n => (W.isTo_through c n).comp (biproduct.π S n))
    (IsFrom.sum k fun n => (W.isFrom_through c n).comp (biproduct.ι S n)) fun x => ?_
  rw [sum_whiskerLeft_biproduct k, ← hW x]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [← Functor.map_comp]

end ObjectFamily

end FurtherProofs.EmergentFermions

end
