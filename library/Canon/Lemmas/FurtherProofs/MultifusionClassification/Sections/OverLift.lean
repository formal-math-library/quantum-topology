import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.CentralFunctor

/-!
# Morphisms over `E` to coherent sections

## Main definitions

* `valueOver F hF p`: the value of coherent sections at an object, as a morphism over `E`;
* `liftOver`: the morphism over `E` to coherent sections of a strict functor and its values.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {P : Type u} [SmallCategory P]
  [Finite (ConnectedComponents P)] (F : P ⥤ CentralCat.{w, u} k ι E)
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful)

theorem mul_cell_id {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) (x : Cells B) :
    x * cell (𝟙 f) = x := by
  rw [cell_id, mul_one]

theorem cell_id_mul {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) (x : Cells B) :
    cell (𝟙 f) * x = x := by
  rw [cell_id, one_mul]

theorem cell_eqToIso_comp {B : Type*} [Bicategory B] {a b : B} {f f' g : a ⟶ b} (h : f = f')
    (η : f' ≅ g) : cell (eqToIso h ≪≫ η).hom = cell η.hom := by
  subst h
  rw [eqToIso_refl, Iso.refl_trans]

/-- The value at an object as a morphism over `E`. -/
def valueOver (p : P) : sectionsOver F hF ⟶ F.obj p :=
  centralHom (X := sectionsOver F hF) (centralValue F hF p)
    (fun i e => Iso.refl (((F.obj p).central.fn i).obj e))
    (fun _ _ _ _ => (mul_cell_id _ _).trans (cell_id_mul _ _).symm)
    (fun _ => mul_cell_id _ _)
    (fun i e e' => by
      refine (mul_cell_id _ _).trans (Eq.symm ((congrArg₂ (fun a b => right _ a * left _ b * _)
        (cell_id _) (cell_id _)).trans ?_))
      rw [map_one, map_one, one_mul, one_mul]
      rfl)
    (fun e i j x => by
      refine (congrArg₂ (fun a b => a * tensorLeft _ _ b) (mapFun_half F hF e x p)
        (cell_id _)).trans (Eq.symm
          ((congrArg (fun a => tensorRight _ _ a * _) (cell_id _)).trans ?_))
      rw [map_one, map_one, one_mul, mul_one])

theorem cell_valueOver (p : P) (i : ι) (e : E) : cell (compatIso (valueOver F hF p) i e).hom = 1 :=
  cell_id _

theorem mapFun_functor_comp {D D' D'' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D') (Ψ : D' ⟶ D'')
    {i j : ι} (x : Cells (D.hom i j)) :
    mapFun (LinearGrayCat.Functor.fn (Φ ≫ Ψ) i j) x = mapFun (Ψ.fn i j) (mapFun (Φ.fn i j) x) := by
  have h : mapFun (LinearGrayCat.Functor.fn (Φ ≫ Ψ) i j) =
      (mapFun (Ψ.fn i j)).comp (mapFun (Φ.fn i j)) := hom_ext fun _ => rfl
  exact DFunLike.congr_fun h x

variable {F} in
/-- The element of a square of an endomorphism of the unit section. -/
def squareWord {i : ι} (z : (centralSections F hF).EndUnit i) {p q : P} (u : p ⟶ q) :
    Cells ((F.obj q).toGrayCat.hom i i) :=
  cell (Section.Hom.naturality z u).hom

section Lift

variable {F} {X : CentralCat.{w, u} k ι E} (Φ : X.toGrayCat ⟶ centralSections F hF)
  (c : ∀ p, X ⟶ F.obj p) (hc : ∀ p, Φ ≫ centralValue F hF p = (c p).functor)

include hc in
theorem lift_mapFun (p : P) {i j : ι} (x : Cells (X.toGrayCat.hom i j)) :
    mapFun ((centralValue F hF p).fn i j) (mapFun (Φ.fn i j) x) =
      mapFun ((c p).functor.fn i j) x := by
  rw [← mapFun_functor_comp, hc]

include hc in
theorem lift_endMap (p : P) {i : ι} (z : X.toGrayCat.EndUnit i) :
    ((centralValue F hF p).endMap i).obj ((Φ.endMap i).obj z) =
      ((c p).functor.endMap i).obj z := by
  rw [← hc]
  exact (Functor.congr_obj (Φ.endMap_comp_eq (centralValue F hF p) i) z).symm

/-- The value at an object of an isomorphism of a morphism to coherent sections. -/
def liftApp (p : P) (i : ι) (e : E) :
    ((centralValue F hF p).endMap i).obj ((Φ.endMap i).obj ((X.central.fn i).obj e)) ≅
      ((F.obj p).central.fn i).obj e :=
  eqToIso (lift_endMap hF Φ c hc p _) ≪≫ compatIso (c p) i e

theorem cell_liftApp (p : P) (i : ι) (e : E) :
    cell (liftApp hF Φ c hc p i e).hom = cell (compatIso (c p) i e).hom :=
  cell_eqToIso_comp _ _

variable (hs : ∀ {p q : P} (u : p ⟶ q) (i : ι) (e : E),
  mapFun ((F.map u).functor.fn i i) (cell (compatIso (c p) i e).hom) *
      cell (compatIso (F.map u) i e).hom =
    squareWord hF ((Φ.endMap i).obj ((X.central.fn i).obj e)) u * cell (compatIso (c q) i e).hom)

/-- The isomorphisms of a morphism to coherent sections from its values. -/
def liftIso (i : ι) (e : E) :
    (Φ.endMap i).obj ((X.central.fn i).obj e) ≅ (sectionsFn F hF i).obj e :=
  endUnitIso (fun p => liftApp hF Φ c hc p i e) fun {p q} u => by
    let m (a b : Cells ((F.obj q).toGrayCat.hom i i)) := a * b
    have h₁ := congrArg (mapFun ((F.map u).functor.fn i i)) (cell_liftApp hF Φ c hc p i e)
    refine (congrArg₂ m h₁ (cell_centralSquare F hF i e u)).trans ((hs u i e).trans ?_)
    exact congrArg (m _) (cell_liftApp hF Φ c hc q i e).symm

theorem mapFun_liftIso (p : P) (i : ι) (e : E) :
    mapFun ((centralValue F hF p).fn i i) (cell (liftIso hF Φ c hc hs i e).hom) =
      cell (compatIso (c p) i e).hom :=
  cell_liftApp hF Φ c hc p i e

open MonoidalCategory

theorem liftIso_natural (i : ι) {e e' : E} (a : e ⟶ e') :
    mapFun (Φ.fn i i) (cell ((X.central.fn i).map a)) * cell (liftIso hF Φ c hc hs i e').hom =
      cell (liftIso hF Φ c hc hs i e).hom * cell ((sectionsFn F hF i).map a) := by
  refine word_ext hF ((Φ.endMap i).map ((X.central.fn i).map a) ≫ (liftIso hF Φ c hc hs i e').hom)
    ((liftIso hF Φ c hc hs i e).hom ≫ (sectionsFn F hF i).map a) ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_endMap]
  · rw [cell_comp]
  · rw [map_mul, map_mul, lift_mapFun hF Φ c hc, mapFun_liftIso, mapFun_liftIso]
    exact compatIso_natural (c p) i a

theorem liftIso_unit (i : ι) :
    mapFun (Φ.fn i i) (cell (unitIso X.central i).hom) * cell (liftIso hF Φ c hc hs i (𝟙_ E)).hom =
      cell (sectionsUnit F hF i).hom := by
  refine word_ext hF (eqToHom (Φ.endMap_id i).symm ≫ (Φ.endMap i).map (unitIso X.central i).hom ≫
    (liftIso hF Φ c hc hs i (𝟙_ E)).hom) (sectionsUnit F hF i).hom ?_ rfl fun p => ?_
  · rw [cell_comp, cell_comp, cell_eqToHom, one_mul, cell_endMap]
  · rw [map_mul, lift_mapFun hF Φ c hc, mapFun_liftIso]
    exact compatIso_unit (c p) i

theorem liftIso_mul (i : ι) (e e' : E) :
    mapFun (Φ.fn i i) (cell (mulIso X.central i e e').hom) *
        cell (liftIso hF Φ c hc hs i (e ⊗ e')).hom =
      right ((Φ.endMap i).obj ((X.central.fn i).obj e')) (cell (liftIso hF Φ c hc hs i e).hom) *
        left ((sectionsFn F hF i).obj e) (cell (liftIso hF Φ c hc hs i e').hom) *
          cell (sectionsMul F hF i e e').hom := by
  refine word_ext hF (eqToHom (Φ.endMap_comp i _ _).symm ≫
      (Φ.endMap i).map (mulIso X.central i e e').hom ≫ (liftIso hF Φ c hc hs i (e ⊗ e')).hom)
    (Bicategory.whiskerRight (liftIso hF Φ c hc hs i e).hom _ ≫
      Bicategory.whiskerLeft _ (liftIso hF Φ c hc hs i e').hom ≫ (sectionsMul F hF i e e').hom)
    ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_comp, cell_eqToHom, one_mul, cell_endMap]
  · rw [cell_comp, cell_comp, ← right_cell, ← left_cell, mul_assoc]
  · have h : right ((((centralValue F hF p).fn i i).map _ _).obj
        ((Φ.endMap i).obj ((X.central.fn i).obj e'))) = _ :=
      congrArg right (lift_endMap hF Φ c hc p ((X.central.fn i).obj e'))
    rw [map_mul, map_mul, map_mul, lift_mapFun hF Φ c hc, mapFun_right, mapFun_left, ← mapFun_cell,
      ← mapFun_cell, mapFun_liftIso, mapFun_liftIso, mapFun_liftIso, h]
    exact compatIso_mul (c p) i e e'

theorem liftIso_half (e : E) {i j : ι} (x : X.toGrayCat.hom i j) :
    mapFun (Φ.fn i j) (cell (X.central.halfBraiding e x).hom) *
        tensorLeft (centralSections F hF) (Φ.obj i j x) (cell (liftIso hF Φ c hc hs j e).hom) =
      tensorRight (centralSections F hF) (Φ.obj i j x) (cell (liftIso hF Φ c hc hs i e).hom) *
        cell (sectionsHalf F hF e (Φ.obj i j x)).hom := by
  refine word_ext hF (((Φ.fn i j).map x x).map (X.central.halfBraiding e x).hom ≫
      eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) _) ≫
      ((centralSections F hF).actLeft (Φ.obj i j x)).map (liftIso hF Φ c hc hs j e).hom)
    (eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) _) ≫
      ((centralSections F hF).actRight (Φ.obj i j x)).map (liftIso hF Φ c hc hs i e).hom ≫
      (sectionsHalf F hF e (Φ.obj i j x)).hom) ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_comp, cell_eqToHom, one_mul, cell_actLeft, mapFun_cell]
  · rw [cell_comp, cell_comp, cell_eqToHom, one_mul, cell_actRight]
  · rw [map_mul, map_mul, lift_mapFun hF Φ c hc, mapFun_tensorLeft, mapFun_tensorRight,
      mapFun_liftIso, mapFun_liftIso, mapFun_half]
    have h : (centralValue F hF p).obj i j (Φ.obj i j x) = (c p).functor.obj i j x := by
      rw [← hc]; rfl
    rw [h]
    exact compatIso_half (c p) e x

/-- A morphism to coherent sections from a strict functor and its values. -/
def liftOver : X ⟶ sectionsOver F hF :=
  centralHom (Y := sectionsOver F hF) Φ (fun i e => liftIso hF Φ c hc hs i e)
    (fun i _ _ a => liftIso_natural hF Φ c hc hs i a) (fun i => liftIso_unit hF Φ c hc hs i)
    (fun i e e' => liftIso_mul hF Φ c hc hs i e e')
    (fun e _ _ x => liftIso_half hF Φ c hc hs e x)

/-- The values of a morphism to coherent sections. -/
theorem liftOver_valueOver (p : P) : liftOver hF Φ c hc hs ≫ valueOver F hF p = c p :=
  centralHom_ext (hc p) fun i e => (cell_compatIso_comp _ _ i e).trans
    ((congrArg _ (cell_valueOver F hF p i e)).trans
      ((mul_one _).trans (mapFun_liftIso hF Φ c hc hs p i e)))

end Lift

variable {F} in
/-- Morphisms over `E` to coherent sections with the same functor and the same values are equal. -/
theorem over_ext {X : CentralCat.{w, u} k ι E} {Ψ Ψ' : X ⟶ sectionsOver F hF}
    (h : Ψ.functor = Ψ'.functor)
    (h' : ∀ p, Ψ ≫ valueOver F hF p = Ψ' ≫ valueOver F hF p) : Ψ = Ψ' := by
  refine centralHom_ext h fun i e => ?_
  have key (Θ : X ⟶ sectionsOver F hF) (p : P) :
      mapFun ((centralValue F hF p).fn i i) (cell (compatIso Θ i e).hom) =
        cell (compatIso (Θ ≫ valueOver F hF p) i e).hom :=
    ((cell_compatIso_comp _ _ i e).trans
      ((congrArg _ (cell_valueOver F hF p i e)).trans (mul_one _))).symm
  have e (p : P) := (key Ψ p).trans ((congrArg (fun Θ => cell (compatIso Θ i e).hom) (h' p)).trans
    (key Ψ' p).symm)
  obtain ⟨Φ, c⟩ := Ψ
  obtain ⟨Φ', c'⟩ := Ψ'
  obtain rfl : Φ = Φ' := h
  exact word_ext hF _ _ rfl rfl e

end FurtherProofs.CoherentSections
