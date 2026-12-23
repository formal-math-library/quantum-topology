import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverIdentity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.OverMaps

/-!
# Restriction of coherent sections along braided functors

Let `t : E ⥤ E'` be a braided functor and `F` a diagram of linear Gray categories over `E'`. The
coherent sections of the restrictions of its members to `E` are the restriction of its coherent
sections.

## Main definitions

* `restrictedMap t hF`: the comparison over `E`, with the identity as underlying functor.

## Main results

* `restrictedMap_value`: it preserves values;
* `restricted_ext`: morphisms over `E` to the restriction are determined by their functors and
  their values.
-/

universe w u v₁ v₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram MultifusionClassification
open RelativeProduct (cell_unitIso_restrictCentral cell_mulIso_restrictCentral)

variable {k : Type w} [Field k] {ι : Type} {E : Type v₁} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type v₂} [Category.{u} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] (t : E ⥤ E')
  [t.Braided] [t.Additive] [t.Linear k] {P : Type u} [SmallCategory P]
  {F : P ⥤ CentralCat.{w, u} k ι E'}
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful)

include hF in
theorem faithful_restrictOver {p q : P} (u : p ⟶ q) (i j : ι)
    (x y : ((F ⋙ restrictOver t).obj p).toGrayCat.hom i j) :
    ((((F ⋙ restrictOver t).map u).functor.fn i j).map x y).Faithful :=
  hF u i j x y

theorem cell_compatIso_restrictHom {X Y : CentralCat.{w, u} k ι E'} (Φ : X ⟶ Y) (i : ι) (e : E) :
    cell (compatIso (restrictHom t Φ) i e).hom = cell (compatIso Φ i (t.obj e)).hom :=
  congrArg cell (restrictIso_app t Φ i e)

variable [Finite (ConnectedComponents P)]

/-- The central functor to the coherent sections of restrictions. -/
def restrictedFn (i : ι) : E ⥤ (centralSections F hF).EndUnit i :=
  sectionsFn (F ⋙ restrictOver t) (faithful_restrictOver t hF) i

/-- The values of the central functors to coherent sections of restrictions. -/
def restrictedIso (i : ι) (e : E) :
    (restrictedFn t hF i).obj e ≅ (sectionsFn F hF i).obj (t.obj e) :=
  endUnitIso (D := centralDiagram F hF) (f := (restrictedFn t hF i).obj e)
    (g := (sectionsFn F hF i).obj (t.obj e))
    (fun p => Iso.refl (((F.obj p).central.fn i).obj (t.obj e))) fun {p q} u => by
      have h₁ := cell_centralSquare F hF i (t.obj e) u
      have h₂ := (cell_centralSquare (F ⋙ restrictOver t) (faithful_restrictOver t hF) i e u).trans
        (cell_compatIso_restrictHom t (F.map u) i e)
      let C := Cells ((F.obj q).toGrayCat.hom i i)
      refine (congrArg₂ (fun a b : C => a * b) ((congrArg cell (TwoDiagram.act₂_id _ u _)).trans
        (cell_id _)) h₁).trans ((one_mul _).trans (h₂.symm.trans ?_))
      exact ((congrArg (_ * ·) (cell_id _)).trans (mul_one _)).symm

theorem mapFun_restrictedIso (p : P) (i : ι) (e : E) :
    mapFun ((centralValue F hF p).fn i i) (cell (restrictedIso t hF i e).hom) = 1 :=
  cell_id _

open MonoidalCategory

/-- The comparison of the identity with the value at the unit. -/
def restrictedUnit (i : ι) : 𝟙 ((centralSections F hF).unit i) ≅ (restrictedFn t hF i).obj (𝟙_ E) :=
  sectionsUnit (F ⋙ restrictOver t) (faithful_restrictOver t hF) i

/-- The comparison of composites with the values at tensor products. -/
def restrictedMul (i : ι) (e e' : E) : (restrictedFn t hF i).obj e ≫ (restrictedFn t hF i).obj e' ≅
    (restrictedFn t hF i).obj (e ⊗ e') :=
  sectionsMul (F ⋙ restrictOver t) (faithful_restrictOver t hF) i e e'

/-- The half-braidings. -/
def restrictedHalf (e : E) {i j : ι} (x : (centralSections F hF).hom i j) :
    ((centralSections F hF).actRight x).obj ((restrictedFn t hF i).obj e) ≅
      ((centralSections F hF).actLeft x).obj ((restrictedFn t hF j).obj e) :=
  sectionsHalf (F ⋙ restrictOver t) (faithful_restrictOver t hF) e x

section

variable (p : P) (i : ι)

theorem mapFun_restrictedFn {e e' : E} (a : e ⟶ e') :
    mapFun ((centralValue F hF p).fn i i) (cell ((restrictedFn t hF i).map a)) =
      cell (((F.obj p).central.fn i).map (t.map a)) := rfl

theorem mapFun_sectionsFn {e e' : E'} (a : e ⟶ e') :
    mapFun ((centralValue F hF p).fn i i) (cell ((sectionsFn F hF i).map a)) =
      cell (((F.obj p).central.fn i).map a) := rfl

theorem mapFun_restrictedUnit : mapFun ((centralValue F hF p).fn i i)
    (cell (restrictedUnit t hF i).hom) =
      cell (unitIso (restrictCentral t (F.obj p).central) i).hom := rfl

theorem mapFun_sectionsUnit : mapFun ((centralValue F hF p).fn i i)
    (cell (sectionsUnit F hF i).hom) = cell (unitIso (F.obj p).central i).hom := rfl

theorem mapFun_restrictedMul (e e' : E) : mapFun ((centralValue F hF p).fn i i)
    (cell (restrictedMul t hF i e e').hom) =
      cell (mulIso (restrictCentral t (F.obj p).central) i e e').hom := rfl

theorem mapFun_sectionsMul (e e' : E') : mapFun ((centralValue F hF p).fn i i)
    (cell (sectionsMul F hF i e e').hom) = cell (mulIso (F.obj p).central i e e').hom := rfl

end

theorem restrictedMap_natural (i : ι) {e e' : E} (a : e ⟶ e') :
    cell ((restrictedFn t hF i).map a) * cell (restrictedIso t hF i e').hom =
      cell (restrictedIso t hF i e).hom * cell ((sectionsFn F hF i).map (t.map a)) := by
  refine word_ext hF ((restrictedFn t hF i).map a ≫ (restrictedIso t hF i e').hom)
    ((restrictedIso t hF i e).hom ≫ (sectionsFn F hF i).map (t.map a)) (cell_comp _ _).symm
      (cell_comp _ _).symm fun p => ?_
  rw [map_mul, map_mul, mapFun_restrictedIso, mapFun_restrictedIso, mul_one, one_mul,
    mapFun_restrictedFn, mapFun_sectionsFn]

theorem restrictedMap_unit (i : ι) :
    cell (restrictedUnit t hF i).hom * cell (restrictedIso t hF i (𝟙_ E)).hom =
      cell (sectionsUnit F hF i).hom *
        cell ((sectionsFn F hF i).map (Functor.LaxMonoidal.ε t)) := by
  refine word_ext hF ((restrictedUnit t hF i).hom ≫ (restrictedIso t hF i (𝟙_ E)).hom)
    ((sectionsUnit F hF i).hom ≫ (sectionsFn F hF i).map (Functor.LaxMonoidal.ε t))
      (cell_comp _ _).symm (cell_comp _ _).symm fun p => ?_
  rw [map_mul, map_mul, mapFun_restrictedIso, mul_one, mapFun_restrictedUnit,
    mapFun_sectionsUnit, mapFun_sectionsFn, cell_unitIso_restrictCentral]

theorem restrictedMap_mul (i : ι) (e e' : E) :
    cell (restrictedMul t hF i e e').hom * cell (restrictedIso t hF i (e ⊗ e')).hom =
      right ((restrictedFn t hF i).obj e') (cell (restrictedIso t hF i e).hom) *
        left ((sectionsFn F hF i).obj (t.obj e)) (cell (restrictedIso t hF i e').hom) *
          (cell (sectionsMul F hF i (t.obj e) (t.obj e')).hom *
            cell ((sectionsFn F hF i).map (Functor.LaxMonoidal.μ t e e'))) := by
  refine word_ext hF ((restrictedMul t hF i e e').hom ≫ (restrictedIso t hF i (e ⊗ e')).hom)
    (Bicategory.whiskerRight (restrictedIso t hF i e).hom _ ≫
      Bicategory.whiskerLeft _ (restrictedIso t hF i e').hom ≫
        (sectionsMul F hF i (t.obj e) (t.obj e')).hom ≫
          (sectionsFn F hF i).map (Functor.LaxMonoidal.μ t e e'))
    (cell_comp _ _).symm ?_ fun p => ?_
  · rw [cell_comp, cell_comp, cell_comp, ← right_cell, ← left_cell, mul_assoc]
  · rw [map_mul, map_mul, map_mul, map_mul, mapFun_right, mapFun_left, ← mapFun_cell, ← mapFun_cell,
      mapFun_restrictedIso, mapFun_restrictedIso, mapFun_restrictedIso, map_one,
      map_one, mul_one, one_mul, one_mul, mapFun_restrictedMul, mapFun_sectionsMul,
      mapFun_sectionsFn, cell_mulIso_restrictCentral]

theorem restrictedMap_half (e : E) {i j : ι} (x : (centralSections F hF).hom i j) :
    cell (restrictedHalf t hF e x).hom *
        tensorLeft (centralSections F hF) x (cell (restrictedIso t hF j e).hom) =
      tensorRight (centralSections F hF) x (cell (restrictedIso t hF i e).hom) *
        cell (sectionsHalf F hF (t.obj e) x).hom := by
  refine word_ext hF ((restrictedHalf t hF e x).hom ≫
      ((centralSections F hF).actLeft x).map (restrictedIso t hF j e).hom)
    (((centralSections F hF).actRight x).map (restrictedIso t hF i e).hom ≫
      (sectionsHalf F hF (t.obj e) x).hom) ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_actLeft]
  · rw [cell_comp, cell_actRight]
  · rw [map_mul, map_mul, mapFun_tensorLeft, mapFun_tensorRight, mapFun_restrictedIso,
      mapFun_restrictedIso, map_one, map_one, mul_one, one_mul]
    exact (mapFun_half (F ⋙ restrictOver t) (faithful_restrictOver t hF) e x p).trans
      (mapFun_half F hF (t.obj e) x p).symm

/-- Coherent sections of restrictions are restrictions of coherent sections. -/
def restrictedMap : sectionsOver (F ⋙ restrictOver t) (faithful_restrictOver t hF) ⟶
    restricted t (sectionsOver F hF) :=
  centralHom (X := sectionsOver (F ⋙ restrictOver t) (faithful_restrictOver t hF))
    (Y := restricted t (sectionsOver F hF)) (𝟙 (centralSections F hF))
    (fun i e => restrictedIso t hF i e) (fun i _ _ a => restrictedMap_natural t hF i a)
    (fun i => (restrictedMap_unit t hF i).trans
      (cell_unitIso_restrictCentral (sectionsCore F hF).toCentralFunctor i).symm)
    (fun i e e' => (restrictedMap_mul t hF i e e').trans (congrArg (_ * ·)
      (cell_mulIso_restrictCentral (sectionsCore F hF).toCentralFunctor i e e').symm))
    (fun e _ _ x => restrictedMap_half t hF e x)

theorem restrictedMap_value (p : P) : restrictedMap t hF ≫ restrictHom t (valueOver F hF p) =
    valueOver (F ⋙ restrictOver t) (faithful_restrictOver t hF) p := by
  refine centralHom_ext (Category.id_comp (centralValue F hF p)) fun i e => ?_
  refine (Cells.cell_compatIso_comp _ _ i e).trans (Eq.trans ?_
    (cell_valueOver (F ⋙ restrictOver t) (faithful_restrictOver t hF) p i e).symm)
  let C := Cells ((F.obj p).toGrayCat.hom i i)
  exact (congrArg₂ (fun a b : C => a * b) (mapFun_restrictedIso t hF p i e)
    ((cell_compatIso_restrictHom t _ i e).trans (cell_valueOver F hF p i _))).trans (one_mul 1)

theorem mapFun_compatIso_restricted {X : CentralCat.{w, u} k ι E}
    (Ψ : X ⟶ restricted t (sectionsOver F hF)) (p : P) (i : ι) (e : E) :
    mapFun ((centralValue F hF p).fn i i) (cell (compatIso Ψ i e).hom) =
      cell (compatIso (Ψ ≫ restrictHom t (valueOver F hF p)) i e).hom := by
  refine Eq.symm ((Cells.cell_compatIso_comp _ _ i e).trans ?_)
  exact (congrArg (_ * ·) ((cell_compatIso_restrictHom t _ i e).trans
    (cell_valueOver F hF p i _))).trans (mul_one _)

/-- Morphisms over `E` to restrictions of coherent sections with the same functor and the same
values are equal. -/
theorem restricted_ext {X : CentralCat.{w, u} k ι E}
    {Ψ Ψ' : X ⟶ restricted t (sectionsOver F hF)} (h : Ψ.functor = Ψ'.functor)
    (h' : ∀ p, Ψ ≫ restrictHom t (valueOver F hF p) =
      Ψ' ≫ restrictHom t (valueOver F hF p)) : Ψ = Ψ' := by
  refine centralHom_ext h fun i e => ?_
  have e (p : P) := (mapFun_compatIso_restricted t hF Ψ p i e).trans
    ((congrArg (fun Θ => cell (compatIso Θ i e).hom) (h' p)).trans
      (mapFun_compatIso_restricted t hF Ψ' p i e).symm)
  obtain ⟨Φ, c⟩ := Ψ
  obtain ⟨Φ', c'⟩ := Ψ'
  obtain rfl : Φ = Φ' := h
  exact word_ext hF _ _ rfl rfl e

end FurtherProofs.CoherentSections
