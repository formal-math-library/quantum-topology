/-
Morphisms of readings from morphisms of the objects that are read.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Family
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Reading

/-!
# Morphisms of covered readings

Let an object with a reading be covered by the given objects, in the bicategory of readings. Then
the 1- and 2-morphisms from it to another reading are those of the objects that are read.

## Main results

* `FurtherProofs.EmergentFermions.Reading.cell_ext`,
  `FurtherProofs.EmergentFermions.Reading.exists_cell_map_eq`: 2-morphisms.
* `FurtherProofs.EmergentFermions.Reading.exists_hom`: 1-morphisms.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory Limits

noncomputable section

namespace FurtherProofs.EmergentFermions.Reading

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D} {P Q : Reading K}

/-- The action of an identity. -/
theorem act_id (P : Reading K) {i : ι} (x : R i ⟶ P.obj) :
    (P.act (𝟙 (R i)) x).hom ≫ (P.point i).map (λ_ x).hom =
      (K.mapId i).hom ▷ (P.point i).obj x ≫ (λ_ _).hom := by
  have h : (K.map i i).obj (𝟙 (R i)) ◁ ((P.act (𝟙 (R i)) x).hom ≫ (P.point i).map (λ_ x).hom) =
      (K.map i i).obj (𝟙 (R i)) ◁ ((K.mapId i).hom ▷ (P.point i).obj x ≫ (λ_ _).hom) := by
    rw [← cancel_epi ((K.mapComp (𝟙 (R i)) (𝟙 (R i))).hom ▷ (P.point i).obj x ≫ (α_ _ _ _).hom),
      ← cancel_mono (P.act (𝟙 _) x).hom]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc, P.act_naturality_right]
    rw [reassoc_of% (P.act_assoc (𝟙 _) (𝟙 _) x), ← Functor.map_comp, triangle,
      ← P.act_naturality_left, ← K.mapComp_id_right]
    simp
  rw [← whiskerLeft_iff, ← cancel_epi ((K.mapId i).hom ▷ _), ← whisker_exchange, h,
    whisker_exchange]

/-- The square of a 1-morphism from a given object. -/
def squareAt {i : ι} (p : ofObject K i ⟶ P) {j : ι} (x : R j ⟶ R i) :
    (K.map j i).obj x ≫ Hom.image p ≅ (P.point j).obj (x ≫ Hom.map p) :=
  Hom.square p x

theorem squareAt_naturality {i : ι} (p : ofObject K i ⟶ P) {j : ι} {x y : R j ⟶ R i}
    (η : x ⟶ y) : (K.map j i).map η ▷ Hom.image p ≫ (squareAt p y).hom =
      (squareAt p x).hom ≫ (P.point j).map (η ▷ Hom.map p) :=
  Hom.square_naturality p η

theorem squareAt_act {i : ι} (p : ofObject K i ⟶ P) {l j : ι} (a : R l ⟶ R j) (x : R j ⟶ R i) :
    (K.map l j).obj a ◁ (squareAt p x).hom ≫ (P.act a (x ≫ Hom.map p)).hom =
      (α_ _ _ _).inv ≫ (K.mapComp a x).inv ▷ Hom.image p ≫ (squareAt p (a ≫ x)).hom ≫
        (P.point l).map (α_ a x (Hom.map p)).hom :=
  Hom.square_act p a x

theorem squareAt_comm {i : ι} {p q : ofObject K i ⟶ P} (s : p ⟶ q) {j : ι} (x : R j ⟶ R i) :
    (K.map j i).obj x ◁ Cell.image s ≫ (squareAt q x).hom =
      (squareAt p x).hom ≫ (P.point j).map (x ◁ Cell.map s) :=
  Cell.comm s x

/-- The image of a 1-morphism from a given object is its point. -/
def imageIso {i : ι} (p : ofObject K i ⟶ P) : Hom.image p ≅ (P.point i).obj (Hom.map p) :=
  (λ_ (Hom.image p)).symm ≪≫ whiskerRightIso (K.mapId i).symm _ ≪≫ squareAt p (𝟙 (R i)) ≪≫
    (P.point i).mapIso (λ_ (Hom.map p))

theorem imageIso_naturality {i : ι} {p q : ofObject K i ⟶ P} (s : p ⟶ q) :
    Cell.image s ≫ (imageIso q).hom = (imageIso p).hom ≫ (P.point i).map (Cell.map s) := by
  simp only [imageIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.mapIso_hom,
    Category.assoc, ← Functor.map_comp]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, reassoc_of% (squareAt_comm s (𝟙 _)),
    ← Functor.map_comp, leftUnitor_naturality]

theorem imageIso_comp {i : ι} (p : ofObject K i ⟶ P) (f : P ⟶ Q) :
    (imageIso (p ≫ f)).hom =
      (imageIso p).hom ▷ Hom.image f ≫ (Hom.square f (Hom.map p)).hom := by
  have h := Hom.square_naturality f (λ_ (Hom.map p)).hom
  change (λ_ (Hom.image p ≫ Hom.image f)).inv ≫ (K.mapId i).inv ▷ (Hom.image p ≫ Hom.image f) ≫
    ((α_ _ _ _).inv ≫ (squareAt p (𝟙 _)).hom ▷ Hom.image f ≫
      (Hom.square f (𝟙 _ ≫ Hom.map p)).hom ≫
        (Q.point i).map (α_ (𝟙 _) (Hom.map p) (Hom.map f)).hom) ≫
          (Q.point i).map (λ_ (Hom.map p ≫ Hom.map f)).hom = _
  simp only [imageIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.mapIso_hom,
    Category.assoc, comp_whiskerRight, h, ← Functor.map_comp]
  simp

theorem square_ofObject {i j : ι} (x : R i ⟶ R j) (p : ofObject K j ⟶ P) :
    (squareAt p x).hom = (K.map i j).obj x ◁ (imageIso p).hom ≫ (P.act x (Hom.map p)).hom := by
  have h := squareAt_act p x (𝟙 _)
  have h₁ := squareAt_naturality p (ρ_ x).hom
  have h₂ := K.mapComp_id_right x
  simp only [imageIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.mapIso_hom,
    Category.assoc, Bicategory.whiskerLeft_comp, P.act_naturality_right]
  rw [reassoc_of% h, ← Functor.map_comp, triangle, ← h₁, ← h₂]
  simp

theorem imageIso_ofPoint {i : ι} (x : R i ⟶ P.obj) : (imageIso (ofPoint P x)).hom = 𝟙 _ := by
  change (λ_ ((P.point i).obj x)).inv ≫ (K.mapId i).inv ▷ (P.point i).obj x ≫
    (P.act (𝟙 _) x).hom ≫ (P.point i).map (λ_ x).hom = _
  rw [act_id]
  simp

/-- The image of a composite of 1-morphisms from given objects. -/
theorem imageIso_ofObject_comp {i j : ι} (a : ofObject K i ⟶ ofObject K j)
    (p : ofObject K j ⟶ P) : (imageIso (a ≫ p)).hom =
      Hom.image a ◁ (imageIso p).hom ≫ (imageIso a).hom ▷ (P.point j).obj (Hom.map p) ≫
        (P.act (Hom.map a) (Hom.map p)).hom := by
  rw [imageIso_comp, whisker_exchange_assoc]
  exact congrArg _ (square_ofObject (i := i) (j := j) (Hom.map a) p)

/-- The image of a composite with a 1-morphism from a given object. -/
def compIso {i : ι} (x : ofObject K i ⟶ P) (f : P ⟶ Q) :
    Hom.image x ≫ Hom.image f ≅ (Q.point i).obj (Hom.map x ≫ Hom.map f) :=
  imageIso (x ≫ f)

theorem compIso_naturality_left {i : ι} {x y : ofObject K i ⟶ P} (η : x ⟶ y) (f : P ⟶ Q) :
    Cell.image η ▷ Hom.image f ≫ (compIso y f).hom =
      (compIso x f).hom ≫ (Q.point i).map (Cell.map η ▷ Hom.map f) :=
  imageIso_naturality (η ▷ f)

theorem compIso_naturality_right {i : ι} (x : ofObject K i ⟶ P) {f g : P ⟶ Q} (s : f ⟶ g) :
    Hom.image x ◁ Cell.image s ≫ (compIso x g).hom =
      (compIso x f).hom ≫ (Q.point i).map (Hom.map x ◁ Cell.map s) :=
  imageIso_naturality (x ◁ s)

theorem compIso_comp {i j : ι} (a : ofObject K i ⟶ ofObject K j) (x : ofObject K j ⟶ P)
    (f : P ⟶ Q) : (α_ _ _ _).hom ≫ Hom.image a ◁ (compIso x f).hom ≫
      (imageIso a).hom ▷ (Q.point j).obj (Hom.map x ≫ Hom.map f) ≫
        (Q.act (Hom.map a) (Hom.map x ≫ Hom.map f)).hom =
      (compIso (a ≫ x) f).hom ≫ (Q.point i).map (α_ (Hom.map a) (Hom.map x) (Hom.map f)).hom :=
  (congrArg (fun z => (α_ (Hom.image a) (Hom.image x) (Hom.image f)).hom ≫ z)
    (imageIso_ofObject_comp a (x ≫ f))).symm.trans (imageIso_naturality (α_ a x f).hom)

/-- The value at a point of a 2-morphism of the objects that are read. -/
def valueAt {f g : P ⟶ Q} (u : Hom.map f ⟶ Hom.map g) {i : ι} (x : ofObject K i ⟶ P) :
    Hom.image x ≫ Hom.image f ⟶ Hom.image x ≫ Hom.image g :=
  (compIso x f).hom ≫ (Q.point i).map (Hom.map x ◁ u) ≫ (compIso x g).inv

theorem valueAt_map {f g : P ⟶ Q} (s : f ⟶ g) {i : ι} (x : ofObject K i ⟶ P) :
    valueAt (Cell.map s) x = Hom.image x ◁ Cell.image s := by
  rw [valueAt, ← reassoc_of% (compIso_naturality_right x s), Iso.hom_inv_id, Category.comp_id]

theorem valueAt_naturality {f g : P ⟶ Q} (u : Hom.map f ⟶ Hom.map g) {i : ι}
    {x y : ofObject K i ⟶ P} (η : x ⟶ y) :
    Cell.image η ▷ Hom.image f ≫ valueAt u y = valueAt u x ≫ Cell.image η ▷ Hom.image g := by
  rw [← cancel_mono (compIso y g).hom, Category.assoc, Category.assoc, compIso_naturality_left,
    valueAt, valueAt, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    reassoc_of% (compIso_naturality_left η f), Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp, whisker_exchange]

theorem valueAt_comp {f g : P ⟶ Q} (u : Hom.map f ⟶ Hom.map g) {i j : ι}
    (a : ofObject K i ⟶ ofObject K j) (x : ofObject K j ⟶ P) :
    (α_ _ _ _).hom ≫ Hom.image a ◁ valueAt u x = valueAt u (a ≫ x) ≫ (α_ _ _ _).hom := by
  have hf := compIso_comp a x f
  have hg := compIso_comp a x g
  change (α_ _ _ _).hom ≫ Hom.image a ◁ valueAt u x = ((compIso (a ≫ x) f).hom ≫
    (Q.point i).map ((Hom.map a ≫ Hom.map x) ◁ u) ≫ (compIso (a ≫ x) g).inv) ≫ (α_ _ _ _).hom
  generalize compIso (a ≫ x) f = A at *
  generalize compIso (a ≫ x) g = B at *
  rw [← cancel_mono (Hom.image a ◁ (compIso x g).hom ≫
    (imageIso a).hom ▷ (Q.point j).obj (Hom.map x ≫ Hom.map g) ≫
      (Q.act (Hom.map a) (Hom.map x ≫ Hom.map g)).hom)]
  simp only [valueAt, Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc, hg]
  rw [Iso.inv_hom_id_assoc, whisker_exchange_assoc, Q.act_naturality_right, reassoc_of% hf,
    ← Functor.map_comp, ← Functor.map_comp, associator_naturality_right]

theorem compIso_ofPoint {i : ι} (x : R i ⟶ P.obj) (f : P ⟶ Q) :
    (compIso (ofPoint P x) f).hom = (Hom.square f x).hom := by
  have h := imageIso_comp (ofPoint P x) f
  rw [imageIso_ofPoint, id_whiskerRight, Category.id_comp] at h
  exact h

/-- The images of the composites with a 1-morphism of the objects that are read. -/
@[simps, reducible]
def homFamily (g : P.obj ⟶ Q.obj) : ObjectFamily (ofObject K) (target K) P Q.image where
  functor i :=
    { obj := fun x => (Q.point i).obj (Hom.map x ≫ g)
      map := fun θ => (Q.point i).map (Cell.map θ ▷ g)
      map_id := fun x => by
        change (Q.point i).map (𝟙 (Hom.map x) ▷ g) = _
        rw [id_whiskerRight, CategoryTheory.Functor.map_id]
      map_comp := fun θ θ' => by
        change (Q.point i).map ((Cell.map θ ≫ Cell.map θ') ▷ g) = _
        rw [comp_whiskerRight, Functor.map_comp] }
  act {i j} a x := whiskerRightIso (imageIso a) _ ≪≫ Q.act (Hom.map a) (Hom.map x ≫ g) ≪≫
    (Q.point i).mapIso (α_ _ _ _).symm
  act_naturality_left {i j a b} η x := by
    change Cell.image η ▷ (Q.point j).obj (Hom.map x ≫ g) ≫ (imageIso b).hom ▷ _ ≫
        (Q.act (Hom.map b) (Hom.map x ≫ g)).hom ≫ (Q.point i).map (α_ _ _ _).inv =
      ((imageIso a).hom ▷ _ ≫ (Q.act (Hom.map a) (Hom.map x ≫ g)).hom ≫
        (Q.point i).map (α_ _ _ _).inv) ≫ (Q.point i).map ((Cell.map η ▷ Hom.map x) ▷ g)
    rw [← comp_whiskerRight_assoc, imageIso_naturality η, comp_whiskerRight_assoc,
      Q.act_naturality_left_assoc, ← Functor.map_comp]
    simp [← Functor.map_comp]
  act_naturality_right {i j} a x y θ := by
    change Hom.image a ◁ (Q.point j).map (Cell.map θ ▷ g) ≫ (imageIso a).hom ▷ _ ≫
        (Q.act (Hom.map a) (Hom.map y ≫ g)).hom ≫ (Q.point i).map (α_ _ _ _).inv =
      ((imageIso a).hom ▷ _ ≫ (Q.act (Hom.map a) (Hom.map x ≫ g)).hom ≫
        (Q.point i).map (α_ _ _ _).inv) ≫ (Q.point i).map ((Hom.map a ◁ Cell.map θ) ▷ g)
    rw [whisker_exchange_assoc, Q.act_naturality_right_assoc]
    simp [← Functor.map_comp]
  act_assoc {i j l} a b x := by
    have h := imageIso_ofObject_comp a b
    change 𝟙 _ ▷ (Q.point l).obj (Hom.map x ≫ g) ≫ (α_ _ _ _).hom ≫
        Hom.image a ◁ ((imageIso b).hom ▷ _ ≫ (Q.act (Hom.map b) (Hom.map x ≫ g)).hom ≫
          (Q.point j).map (α_ _ _ _).inv) ≫ (imageIso a).hom ▷ _ ≫
            (Q.act (Hom.map a) ((Hom.map b ≫ Hom.map x) ≫ g)).hom ≫
              (Q.point i).map (α_ _ _ _).inv =
      ((imageIso (a ≫ b)).hom ▷ _ ≫ (Q.act (Hom.map a ≫ Hom.map b) (Hom.map x ≫ g)).hom ≫
        (Q.point i).map (α_ _ _ _).inv) ≫
          (Q.point i).map ((α_ (Hom.map a) (Hom.map b) (Hom.map x)).hom ▷ g)
    have h' : (K.map i j).obj (Hom.map a) ◁ (Q.act (Hom.map b) (Hom.map x ≫ g)).hom ≫
        (Q.act (Hom.map a) (Hom.map b ≫ Hom.map x ≫ g)).hom =
      (α_ _ _ _).inv ≫ (K.mapComp (Hom.map a) (Hom.map b)).inv ▷ _ ≫
        (Q.act (Hom.map a ≫ Hom.map b) (Hom.map x ≫ g)).hom ≫ (Q.point i).map (α_ _ _ _).hom := by
      rw [← Q.act_assoc]
      simp
    rw [h]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight, id_whiskerRight,
      Category.id_comp]
    rw [whisker_exchange_assoc, Q.act_naturality_right_assoc, whisker_exchange_assoc,
      reassoc_of% h', associator_inv_naturality_left_assoc,
      associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]
    simp [← Functor.map_comp]

/-- The 2-morphisms of points as 2-morphisms from the given objects. -/
@[simps, reducible]
def ofPointMap (P : Reading K) {i : ι} {x y : R i ⟶ P.obj} (η : x ⟶ y) :
    ofPoint P x ⟶ ofPoint P y where
  map := η
  image := (P.point i).map η
  comm z := P.act_naturality_right z η

/-- The action on points as a 2-morphism from the given objects. -/
@[simps, reducible]
def ofPointComp (P : Reading K) {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ P.obj) :
    ofPoint (ofObject K j) a ≫ ofPoint P x ⟶ ofPoint P (a ≫ x) where
  map := 𝟙 (a ≫ x)
  image := (P.act a x).hom
  comm {l} z := by
    change (K.map l i).obj z ◁ (P.act a x).hom ≫ (P.act z (a ≫ x)).hom =
      ((α_ _ _ _).inv ≫ (K.mapComp z a).inv ▷ (P.point j).obj x ≫ (P.act (z ≫ a) x).hom ≫
        (P.point l).map (α_ z a x).hom) ≫ (P.point l).map (z ◁ 𝟙 (a ≫ x))
    rw [← P.act_assoc]
    simp

variable (k : Type w) [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [LocallyLinear k D] (c : ObjectCover (ofObject K) P) (hc : c.Splits (target K))

include k hc

/-- 2-morphisms out of a covered reading are determined on the objects that are read. -/
theorem cell_ext {f g : P ⟶ Q} {s t : f ⟶ g} (h : Cell.map s = Cell.map t) : s = t :=
  Cell.ext h (c.hom_ext k hc fun n => (valueAt_map s (c.point n)).symm.trans
    ((congrArg (fun u => valueAt u (c.point n)) h).trans (valueAt_map t (c.point n))))

/-- 2-morphisms of the objects that are read come from the covered readings. -/
theorem exists_cell_map_eq {f g : P ⟶ Q} (u : Hom.map f ⟶ Hom.map g) :
    ∃ s : f ⟶ g, Cell.map s = u := by
  obtain ⟨ω, hω⟩ := c.exists_lift (F := target K) (w := fun x => valueAt u x)
    (fun η => valueAt_naturality u η) (fun a x => by
      change 𝟙 _ ▷ Hom.image f ≫ (α_ _ _ _).hom ≫ Hom.image a ◁ valueAt u x =
        valueAt u (a ≫ x) ≫ 𝟙 _ ▷ Hom.image g ≫ (α_ _ _ _).hom
      rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp, valueAt_comp]) k hc
  refine ⟨⟨u, ω, fun {i} x => ?_⟩, rfl⟩
  have h : (P.point i).obj x ◁ ω = (compIso (ofPoint P x) f).hom ≫ (Q.point i).map (x ◁ u) ≫
    (compIso (ofPoint P x) g).inv := hω (ofPoint P x)
  rw [← compIso_ofPoint, ← compIso_ofPoint, h, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- 1-morphisms of the objects that are read come from the covered readings. -/
theorem exists_hom [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
    [LocallyLinear k M] (hc' : c.Splits (source K)) (hQ : ∀ i, (Q.point i).Additive)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    (g : P.obj ⟶ Q.obj) : ∃ f : P ⟶ Q, Hom.map f = g := by
  obtain ⟨G, σ, hσ⟩ := ObjectFamily.exists_realisation (W := homFamily g) c k hc (hD _ _)
    fun {i} x => by
      have := hQ i
      have h := c.sum_map₂_part k hc' x
      change ∑ n, (Q.point i).map ((source K).map₂ ((ρ_ x).inv ≫ x ◁ c.part n ≫ (ρ_ x).hom) ▷ g) =
        𝟙 _
      rw [← CategoryTheory.Functor.map_sum, ← sum_whiskerRight (k := k), h, id_whiskerRight,
        CategoryTheory.Functor.map_id]
  refine ⟨⟨g, G, fun x => σ (ofPoint P x), fun {i x y} η => hσ.naturality (ofPointMap P η),
    fun {i j} a x => ?_⟩, rfl⟩
  have h : (K.map i j).obj a ◁ (σ (ofPoint P x)).hom ≫
      (imageIso (ofPoint (ofObject K j) a)).hom ▷ _ ≫ (Q.act a (x ≫ g)).hom ≫
        (Q.point i).map (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ 𝟙 _ ▷ G ≫ (σ (ofPoint (ofObject K j) a ≫ ofPoint P x)).hom :=
    hσ.comm (ofPoint (ofObject K j) a) (ofPoint P x)
  have e : (Q.point i).map (𝟙 (a ≫ x) ▷ g) = 𝟙 _ := by
    rw [id_whiskerRight, CategoryTheory.Functor.map_id]
  have h' : (P.act a x).hom ▷ G ≫ (σ (ofPoint P (a ≫ x))).hom =
      (σ (ofPoint (ofObject K j) a ≫ ofPoint P x)).hom :=
    (hσ.naturality (ofPointComp P a x)).trans ((congrArg (_ ≫ ·) e).trans (Category.comp_id _))
  rw [imageIso_ofPoint, id_whiskerRight, Category.id_comp, id_whiskerRight, Category.id_comp] at h
  rw [reassoc_of% h', ← reassoc_of% h, ← Functor.map_comp]
  simp

end FurtherProofs.EmergentFermions.Reading

end
