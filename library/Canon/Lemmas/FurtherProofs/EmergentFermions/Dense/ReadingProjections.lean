/-
Readings detected by 1-morphisms to objects with readings.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Reading

/-!
# Readings over projections

Let `X` be an object of `M` and `T` an object of `D` with 1-morphisms to objects with readings, such
that 2-morphisms to `T` are determined after them. If there are 1-morphisms to `T` over the points
of `X`, and 2-morphisms over those between them, then `X` has a reading in `T`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Reading.Projections`: the data.
* `FurtherProofs.EmergentFermions.Reading.Projections.reading`: the reading.
* `FurtherProofs.EmergentFermions.Reading.Projections.proj`: its projections.
* `FurtherProofs.EmergentFermions.Reading.Projections.exists_cell`: 2-morphisms to it.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions.Reading

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D}

/-- Objects of `M` and `D` with 1-morphisms to readings that detect 2-morphisms, and with values of
the points. -/
structure Projections {J : Type} (P : J → Reading K) where
  /-- The object to be read. -/
  obj : M
  /-- The object in which it is read. -/
  image : D
  /-- The 1-morphisms in `M`. -/
  map (n : J) : obj ⟶ (P n).obj
  /-- The 1-morphisms in `D`. -/
  mapImage (n : J) : image ⟶ (P n).image
  ext {a : D} {f g : a ⟶ image} {η θ : f ⟶ g} (h : ∀ n, η ▷ mapImage n = θ ▷ mapImage n) : η = θ
  /-- The values of the points. -/
  value {i : ι} (x : R i ⟶ obj) : K.obj i ⟶ image
  /-- Their images are the values of the images. -/
  valueIso {i : ι} (x : R i ⟶ obj) (n : J) :
    value x ≫ mapImage n ≅ ((P n).point i).obj (x ≫ map n)
  exists_map {i : ι} {x y : R i ⟶ obj} (θ : x ⟶ y) : ∃ η : value x ⟶ value y,
    ∀ n, η ▷ mapImage n ≫ (valueIso y n).hom =
      (valueIso x n).hom ≫ ((P n).point i).map (θ ▷ map n)
  exists_act {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ obj) :
    ∃ η : (K.map i j).obj a ≫ value x ≅ value (a ≫ x),
      ∀ n, η.hom ▷ mapImage n ≫ (valueIso (a ≫ x) n).hom =
        (α_ _ _ _).hom ≫ (K.map i j).obj a ◁ (valueIso x n).hom ≫
          ((P n).act a (x ≫ map n)).hom ≫ ((P n).point i).map (α_ a x (map n)).inv

namespace Projections

variable {J : Type} {P : J → Reading K} (L : Projections P)

/-- The value of a 2-morphism. -/
def valueMap {i : ι} {x y : R i ⟶ L.obj} (θ : x ⟶ y) : L.value x ⟶ L.value y :=
  (L.exists_map θ).choose

@[reassoc]
theorem valueMap_whiskerRight {i : ι} {x y : R i ⟶ L.obj} (θ : x ⟶ y) (n : J) :
    L.valueMap θ ▷ L.mapImage n ≫ (L.valueIso y n).hom =
      (L.valueIso x n).hom ≫ ((P n).point i).map (θ ▷ L.map n) :=
  (L.exists_map θ).choose_spec n

/-- The action of the 1-morphisms between the given objects. -/
def valueAct {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ L.obj) :
    (K.map i j).obj a ≫ L.value x ≅ L.value (a ≫ x) :=
  (L.exists_act a x).choose

@[reassoc]
theorem valueAct_whiskerRight {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ L.obj) (n : J) :
    (L.valueAct a x).hom ▷ L.mapImage n ≫ (L.valueIso (a ≫ x) n).hom =
      (α_ _ _ _).hom ≫ (K.map i j).obj a ◁ (L.valueIso x n).hom ≫
        ((P n).act a (x ≫ L.map n)).hom ≫ ((P n).point i).map (α_ a x (L.map n)).inv :=
  (L.exists_act a x).choose_spec n

/-- 2-morphisms to a value agree if their images do. -/
theorem value_ext {i : ι} {z : K.obj i ⟶ L.image} {x : R i ⟶ L.obj} {η θ : z ⟶ L.value x}
    (h : ∀ n, η ▷ L.mapImage n ≫ (L.valueIso x n).hom =
      θ ▷ L.mapImage n ≫ (L.valueIso x n).hom) : η = θ :=
  L.ext fun n => (cancel_mono _).1 (h n)

/-- The reading. -/
@[simps, reducible]
def reading : Reading K where
  obj := L.obj
  image := L.image
  point i :=
    { obj := L.value
      map := L.valueMap
      map_id x := L.value_ext fun n => by
        rw [valueMap_whiskerRight]
        simp
      map_comp θ θ' := L.value_ext fun n => by
        rw [valueMap_whiskerRight]
        simp [valueMap_whiskerRight, valueMap_whiskerRight_assoc] }
  act := L.valueAct
  act_naturality_left η x := L.value_ext fun n => by
    simp only [comp_whiskerRight, Category.assoc]
    rw [valueAct_whiskerRight, valueMap_whiskerRight, valueAct_whiskerRight_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, (P n).act_naturality_left_assoc]
    simp [← Functor.map_comp]
  act_naturality_right a x y θ := L.value_ext fun n => by
    simp only [comp_whiskerRight, Category.assoc]
    rw [valueAct_whiskerRight, valueMap_whiskerRight, valueAct_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc,
      valueMap_whiskerRight, Bicategory.whiskerLeft_comp_assoc, (P n).act_naturality_right_assoc]
    simp [← Functor.map_comp]
  act_assoc a b x := L.value_ext fun n => by
    simp only [comp_whiskerRight, Category.assoc]
    rw [valueAct_whiskerRight, valueMap_whiskerRight, valueAct_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc,
      valueAct_whiskerRight]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc, (P n).act_naturality_right_assoc]
    rw [pentagon_assoc, associator_naturality_left_assoc, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, (P n).act_assoc_assoc]
    simp [← Functor.map_comp]

/-- The functors of the reading are additive if those of the given readings are. -/
theorem additive_reading [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)]
    [IsLocallyAdditive M] [IsLocallyAdditive D] (h : ∀ n i, ((P n).point i).Additive) (i : ι) :
    (L.reading.point i).Additive where
  map_add {x y η θ} := L.value_ext fun n => by
    have := h n i
    change L.valueMap (η + θ) ▷ _ ≫ _ = (L.valueMap η + L.valueMap θ) ▷ _ ≫ _
    rw [valueMap_whiskerRight, IsLocallyAdditive.add_whiskerRight,
      IsLocallyAdditive.add_whiskerRight, CategoryTheory.Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp, valueMap_whiskerRight, valueMap_whiskerRight]

/-- The projections. -/
@[simps, reducible]
def proj (n : J) : L.reading ⟶ P n where
  map := L.map n
  image := L.mapImage n
  square x := L.valueIso x n
  square_naturality η := L.valueMap_whiskerRight η n
  square_act {i j} a x := by
    change (K.map i j).obj a ◁ (L.valueIso x n).hom ≫ ((P n).act a (x ≫ L.map n)).hom =
      (α_ _ _ _).inv ≫ (L.valueAct a x).hom ▷ L.mapImage n ≫ (L.valueIso (a ≫ x) n).hom ≫
        ((P n).point i).map (α_ a x (L.map n)).hom
    rw [valueAct_whiskerRight_assoc]
    simp [← Functor.map_comp]

variable {L} {Q : Reading K} {f g : Q ⟶ L.reading}

theorem cell_comm {i : ι} {X : M} {W : D} (x : R i ⟶ X) {z : K.obj i ⟶ W} {f g : X ⟶ L.obj}
    {f' g' : W ⟶ L.image} (u : z ≫ f' ≅ L.value (x ≫ f)) (v : z ≫ g' ≅ L.value (x ≫ g))
    {s : f ⟶ g} {t : f' ⟶ g'}
    (h : ∀ n, z ◁ t ▷ L.mapImage n ≫ (α_ _ _ _).inv ≫ v.hom ▷ L.mapImage n ≫
      (L.valueIso (x ≫ g) n).hom ≫ ((P n).point i).map (α_ x g (L.map n)).hom =
        ((α_ _ _ _).inv ≫ u.hom ▷ L.mapImage n ≫ (L.valueIso (x ≫ f) n).hom ≫
          ((P n).point i).map (α_ x f (L.map n)).hom) ≫
            ((P n).point i).map (x ◁ s ▷ L.map n)) :
    z ◁ t ≫ v.hom = u.hom ≫ L.valueMap (x ◁ s) := by
  refine L.value_ext fun n => ?_
  rw [← cancel_mono (((P n).point i).map (α_ x g (L.map n)).hom)]
  simp only [comp_whiskerRight, Category.assoc, whisker_assoc, h, valueMap_whiskerRight_assoc]
  simp [← Functor.map_comp]

/-- A pair of 2-morphisms to the reading is one of readings if its images are. -/
theorem exists_cell {s : Hom.map f ⟶ Hom.map g} {t : Hom.image f ⟶ Hom.image g}
    (γ : ∀ n, f ≫ L.proj n ⟶ g ≫ L.proj n) (hs : ∀ n, s ▷ L.map n = Cell.map (γ n))
    (ht : ∀ n, t ▷ L.mapImage n = Cell.image (γ n)) :
    ∃ u : f ⟶ g, (∀ n, u ▷ L.proj n = γ n) ∧ Cell.map u = s ∧ Cell.image u = t :=
  ⟨⟨s, t, fun {i} x => cell_comm x (Hom.square f x) (Hom.square g x) fun n => by
    have h := Cell.comm (γ n) x
    rw [← hs, ← ht] at h
    exact h⟩, fun n => Cell.ext (hs n) (ht n), rfl, rfl⟩

end Projections

end FurtherProofs.EmergentFermions.Reading

end
