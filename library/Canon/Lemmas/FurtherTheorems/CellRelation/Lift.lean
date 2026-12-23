/-
Pseudofunctors, transformations and adjoint equivalences lift along full relations between cells.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.FurtherTheorems.CellRelation.Transformation

/-!
# Lifting along a full relation between cells

A relation between the cells of two bicategories `C` and `D` is full if every 1-cell of `D` between
related objects and every 2-cell of `D` between related 1-cells is related to a cell of `C`.  Then
adjoint equivalences of `D` lift to `C`, and pseudofunctors to `D` lift to `C` once related objects
are given.  The relation between the bicategories of pseudofunctors to `C` and to `D` which is given
componentwise is full as well, so transformations and adjoint equivalences of pseudofunctors lift.

## Main definitions

* `FurtherTheorems.CellRelation.Full`: the relation is full.
* `FurtherTheorems.CellRelation.lift₁`, `lift₂`, `liftIso`, `liftEquivalence`: related 1-cells,
  2-cells, invertible 2-cells and adjoint equivalences of `C` for those of `D`.
* `FurtherTheorems.CellRelation.liftFunctor`: related pseudofunctors.
* `FurtherTheorems.CellRelation.functors`: the relation between the bicategories of pseudofunctors.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FurtherTheorems.CellRelation

attribute [local instance] Functor.obj Functor.map Functor.map₂ Functor.mapId Functor.mapComp
  Trans.app Trans.naturality

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
  (R : CellRelation C D)

/-- The relation is full: 1-cells of `D` between related objects and 2-cells of `D` between related
1-cells are related to cells of `C`. -/
class Full : Prop where
  exists_hom {a b : C} {a' b' : D} (ha : R.obj a a') (hb : R.obj b b') (f' : a' ⟶ b') :
    ∃ f : a ⟶ b, R.hom f f'
  exists_cell {a b : C} {f g : a ⟶ b} {a' b' : D} {f' g' : a' ⟶ b'} (hf : R.hom f f')
    (hg : R.hom g g') (η' : f' ⟶ g') : ∃ η : f ⟶ g, R.cell η η'

section Lift

variable [R.Full] {a b : C} {a' b' : D}

/-- A 1-cell of `C` which is related to `f'`. -/
noncomputable def lift₁ [ha : R.Obj a a'] [hb : R.Obj b b'] (f' : a' ⟶ b') : a ⟶ b :=
  (Full.exists_hom ha.out hb.out f').choose

instance hom_lift₁ [ha : R.Obj a a'] [hb : R.Obj b b'] (f' : a' ⟶ b') :
    R.Hom (R.lift₁ f' : a ⟶ b) f' :=
  ⟨(Full.exists_hom ha.out hb.out f').choose_spec⟩

variable {f g : a ⟶ b} {f' g' : a' ⟶ b'}

/-- The 2-cell of `C` which is related to `η'`. -/
noncomputable def lift₂ [hf : R.Hom f f'] [hg : R.Hom g g'] (η' : f' ⟶ g') : f ⟶ g :=
  (Full.exists_cell hf.out hg.out η').choose

instance cell_lift₂ [hf : R.Hom f f'] [hg : R.Hom g g'] (η' : f' ⟶ g') :
    R.Cell (R.lift₂ η' : f ⟶ g) η' :=
  ⟨(Full.exists_cell hf.out hg.out η').choose_spec⟩

/-- The invertible 2-cell of `C` which is related to `e'`. -/
noncomputable def liftIso [R.Hom f f'] [R.Hom g g'] (e' : f' ≅ g') : f ≅ g where
  hom := R.lift₂ e'.hom
  inv := R.lift₂ e'.inv
  hom_inv_id := R.eq_iff_eq.2 e'.hom_inv_id
  inv_hom_id := R.eq_iff_eq.2 e'.inv_hom_id

instance iso_liftIso [R.Hom f f'] [R.Hom g g'] (e' : f' ≅ g') : R.Iso (R.liftIso e' : f ≅ g) e' :=
  ⟨(R.cell_lift₂ e'.hom).out, (R.cell_lift₂ e'.inv).out⟩

/-- An adjoint equivalence of `C` which is related to `e'`. -/
noncomputable def liftEquivalence [R.Obj a a'] [R.Obj b b'] (e' : a' ≌ b') : a ≌ b where
  hom := R.lift₁ e'.hom
  inv := R.lift₁ e'.inv
  unit := R.liftIso e'.unit
  counit := R.liftIso e'.counit
  left_triangle := by
    ext
    exact R.eq_iff_eq.2 (congrArg CategoryTheory.Iso.hom e'.left_triangle)

instance [R.Obj a a'] [R.Obj b b'] (e' : a' ≌ b') :
    R.Hom (R.liftEquivalence e' : a ≌ b).hom e'.hom :=
  R.hom_lift₁ e'.hom

/-- A 1-cell which is related to an equivalence is an equivalence. -/
theorem isEquivalence_of_hom [R.Obj a a'] [R.Obj b b'] (e' : a' ≌ b') (f : a ⟶ b)
    [R.Hom f e'.hom] : IsEquivalence f :=
  ⟨R.lift₁ e'.inv, ⟨R.liftIso e'.unit⟩, ⟨R.liftIso e'.counit⟩⟩

/-- A pseudofunctor to `C` with given values on objects which is related to `F'`. -/
noncomputable def liftFunctor (F' : B ⥤ᵖ D) (obj : B → C) [∀ a, R.Obj (obj a) (F'.obj a)] :
    B ⥤ᵖ C where
  obj := obj
  map f := R.lift₁ (F'.map f)
  map₂ η := R.lift₂ (F'.map₂ η)
  map₂_id f := R.eq_iff_eq.2 (F'.map₂_id f)
  map₂_comp η θ := R.eq_iff_eq.2 (F'.map₂_comp η θ)
  mapId a := R.liftIso (F'.mapId a)
  mapComp f g := R.liftIso (F'.mapComp f g)
  map₂_whisker_left f _ _ η := R.eq_iff_eq.2 (F'.map₂_whisker_left f η)
  map₂_whisker_right η h := R.eq_iff_eq.2 (F'.map₂_whisker_right η h)
  map₂_associator f g h := R.eq_iff_eq.2 (F'.map₂_associator f g h)
  map₂_left_unitor f := R.eq_iff_eq.2 (F'.map₂_left_unitor f)
  map₂_right_unitor f := R.eq_iff_eq.2 (F'.map₂_right_unitor f)

instance (F' : B ⥤ᵖ D) (obj : B → C) [h : ∀ a, R.Obj (obj a) (F'.obj a)] :
    R.Functor (R.liftFunctor F' obj) F' :=
  have hobj (a : B) : R.Obj ((R.liftFunctor F' obj).obj a) (F'.obj a) := h a
  have hmap {a b : B} (f : a ⟶ b) : R.Hom ((R.liftFunctor F' obj).map f) (F'.map f) :=
    R.hom_lift₁ (F'.map f)
  { obj := hobj
    map := hmap
    map₂ η := R.cell_lift₂ (F'.map₂ η)
    mapId a := R.iso_liftIso (F'.mapId a)
    mapComp f g := R.iso_liftIso (F'.mapComp f g) }

end Lift

variable (B) in
/-- The relation between the bicategories of pseudofunctors to `C` and to `D`: two pseudofunctors
are related if they send every cell to related cells, two transformations if their cells are
related, and two modifications if their components are. -/
def functors : CellRelation (B ⥤ᵖ C) (B ⥤ᵖ D) where
  obj F F' := R.Functor F F'
  hom {F G F' G'} θ θ' := R.Functor F F' ∧ R.Functor G G' ∧ R.Trans θ θ'
  cell m m' := ∀ a, R.Cell (m.as.app a) (m'.as.app a)
  id₁ h := ⟨h, h, inferInstance⟩
  comp₁ := by
    rintro _ _ _ θ κ _ _ _ θ' κ' ⟨_, _, _⟩ ⟨_, _, _⟩
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  id₂ := by
    rintro _ _ θ _ _ θ' ⟨_, _, _⟩ a
    exact inferInstanceAs (R.Cell (𝟙 (θ.app a)) (𝟙 (θ'.app a)))
  comp₂ := by
    intro _ _ _ _ _ m n _ _ _ _ _ m' n' hm hn a
    have := hm a
    have := hn a
    exact inferInstanceAs (R.Cell (m.as.app a ≫ n.as.app a) (m'.as.app a ≫ n'.as.app a))
  whiskerLeft := by
    rintro _ _ _ θ _ _ m _ _ _ θ' _ _ m' ⟨_, _, _⟩ hm a
    have := hm a
    exact inferInstanceAs (R.Cell (θ.app a ◁ m.as.app a) (θ'.app a ◁ m'.as.app a))
  whiskerRight := by
    rintro _ _ _ _ _ m θ _ _ _ _ _ m' θ' hm ⟨_, _, _⟩ a
    have := hm a
    exact inferInstanceAs (R.Cell (m.as.app a ▷ θ.app a) (m'.as.app a ▷ θ'.app a))
  associator_hom := by
    rintro _ _ _ _ θ κ ι _ _ _ _ θ' κ' ι' ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ a
    exact inferInstanceAs (R.Cell (α_ (θ.app a) (κ.app a) (ι.app a)).hom
      (α_ (θ'.app a) (κ'.app a) (ι'.app a)).hom)
  associator_inv := by
    rintro _ _ _ _ θ κ ι _ _ _ _ θ' κ' ι' ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ a
    exact inferInstanceAs (R.Cell (α_ (θ.app a) (κ.app a) (ι.app a)).inv
      (α_ (θ'.app a) (κ'.app a) (ι'.app a)).inv)
  leftUnitor_hom := by
    rintro _ _ θ _ _ θ' ⟨_, _, _⟩ a
    exact inferInstanceAs (R.Cell (λ_ (θ.app a)).hom (λ_ (θ'.app a)).hom)
  leftUnitor_inv := by
    rintro _ _ θ _ _ θ' ⟨_, _, _⟩ a
    exact inferInstanceAs (R.Cell (λ_ (θ.app a)).inv (λ_ (θ'.app a)).inv)
  rightUnitor_hom := by
    rintro _ _ θ _ _ θ' ⟨_, _, _⟩ a
    exact inferInstanceAs (R.Cell (ρ_ (θ.app a)).hom (ρ_ (θ'.app a)).hom)
  rightUnitor_inv := by
    rintro _ _ θ _ _ θ' ⟨_, _, _⟩ a
    exact inferInstanceAs (R.Cell (ρ_ (θ.app a)).inv (ρ_ (θ'.app a)).inv)
  eq_iff := by
    intro _ _ _ _ m n _ _ _ _ m' n' hm hn
    constructor <;> rintro rfl <;> ext a <;> have := hm a <;> have := hn a
    · exact (R.eq_iff_eq (η := m.as.app a)).1 rfl
    · exact (R.eq_iff_eq (η' := m'.as.app a)).2 rfl

instance [R.Full] : (R.functors B).Full where
  exists_hom := by
    intro F G F' G' hF hG θ'
    have : R.Functor F F' := hF
    have : R.Functor G G' := hG
    refine ⟨⟨fun a => R.lift₁ (θ'.app a), fun f => R.liftIso (θ'.naturality f),
      fun η => R.eq_iff_eq.2 (θ'.naturality_naturality η),
      fun a => R.eq_iff_eq.2 (θ'.naturality_id a),
      fun f g => R.eq_iff_eq.2 (θ'.naturality_comp f g)⟩, hF, hG, ⟨fun a => ?_, fun f => ?_⟩⟩
    · exact R.hom_lift₁ (θ'.app a)
    · exact R.iso_liftIso (θ'.naturality f)
  exists_cell := by
    rintro F G θ κ F' G' θ' κ' ⟨_, _, _⟩ ⟨_, _, _⟩ m'
    exact ⟨⟨fun a => R.lift₂ (m'.as.app a), fun f => R.eq_iff_eq.2 (m'.as.naturality f)⟩,
      fun a => R.cell_lift₂ (m'.as.app a)⟩

/-- An adjoint equivalence between pseudofunctors to `D` is related to one between related
pseudofunctors to `C`. -/
theorem exists_equivalence [R.Full] {F G : B ⥤ᵖ C} {F' G' : B ⥤ᵖ D} [hF : R.Functor F F']
    [hG : R.Functor G G'] (e' : F' ≌ G') : ∃ e : F ≌ G, R.Trans e.hom e'.hom :=
  have : (R.functors B).Obj F F' := ⟨hF⟩
  have : (R.functors B).Obj G G' := ⟨hG⟩
  ⟨(R.functors B).liftEquivalence e', ((R.functors B).hom_lift₁ e'.hom).out.2.2⟩

end FurtherTheorems.CellRelation
