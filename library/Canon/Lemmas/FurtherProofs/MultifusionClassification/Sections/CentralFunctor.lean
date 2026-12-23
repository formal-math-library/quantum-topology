import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Central

/-!
# Coherent sections of linear Gray categories over a braided category

## Main definitions

* `sectionsCore F hF`: the central functor to the coherent sections of a functor `F` to linear Gray
  categories over `E`;
* `sectionsOver F hF`: the coherent sections as a linear Gray category over `E`.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {P : Type u} [SmallCategory P]
  [Finite (ConnectedComponents P)]

variable (F : P ⥤ CentralCat.{w, u} k ι E)
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful)

omit [Finite (ConnectedComponents P)] in
theorem centralFn_linear (i : ι) : (centralFn F hF i).Additive ∧ (centralFn F hF i).Linear k := by
  refine ⟨⟨fun {_ _ _ _} => Section.hom₂_ext fun p => ?_⟩,
    ⟨fun _ _ => Section.hom₂_ext fun p => ?_⟩⟩
  · have := ((F.obj p).central.linear i).1
    exact CategoryTheory.Functor.map_add _
  · have := ((F.obj p).central.linear i).2
    exact CategoryTheory.Functor.map_smul _ _ _

variable {F} in
/-- Words of parallel 2-morphisms of coherent sections with the same values are equal. -/
theorem word_ext {i j : ι} {x y : (centralSections F hF).hom i j} {f g : x ⟶ y} (η θ : f ⟶ g)
    {a b : Cells ((centralSections F hF).hom i j)} (ha : a = cell η) (hb : b = cell θ)
    (h : ∀ p, mapFun ((centralValue F hF p).fn i j) a = mapFun ((centralValue F hF p).fn i j) b) :
    a = b := by
  subst ha hb
  exact congrArg cell (Section.hom₂_ext fun p => cell_injective (h p))

open MonoidalCategory

/-- The functors of the central functor to coherent sections. -/
def sectionsFn (i : ι) : E ⥤ (centralSections F hF).EndUnit i := centralFn F hF i

/-- The comparison of the identity with the value at the unit. -/
def sectionsUnit (i : ι) :
    𝟙 ((centralSections F hF).unit i) ≅ (sectionsFn F hF i).obj (𝟙_ E) := centralUnit F hF i

/-- The comparison of composites with the values at tensor products. -/
def sectionsMul (i : ι) (e e' : E) : (sectionsFn F hF i).obj e ≫ (sectionsFn F hF i).obj e' ≅
    (sectionsFn F hF i).obj (e ⊗ e') := centralMul F hF i e e'

/-- The half-braidings. -/
def sectionsHalf (e : E) {i j : ι} (x : (centralSections F hF).hom i j) :
    ((centralSections F hF).actRight x).obj ((sectionsFn F hF i).obj e) ≅
      ((centralSections F hF).actLeft x).obj ((sectionsFn F hF j).obj e) := centralHalf F hF e x

theorem sections_associative (i : ι) (e e' e'' : E) :
    right ((sectionsFn F hF i).obj e'') (cell (sectionsMul F hF i e e').hom) *
          cell (sectionsMul F hF i (e ⊗ e') e'').hom *
          cell ((sectionsFn F hF i).map (α_ e e' e'').hom) =
      left ((sectionsFn F hF i).obj e) (cell (sectionsMul F hF i e' e'').hom) *
        cell (sectionsMul F hF i e (e' ⊗ e'')).hom := by
  refine word_ext _ (Bicategory.whiskerRight (sectionsMul F hF i e e').hom
      ((sectionsFn F hF i).obj e'') ≫ (sectionsMul F hF i (e ⊗ e') e'').hom ≫
        (sectionsFn F hF i).map (α_ e e' e'').hom)
    ((Bicategory.associator _ _ _).hom ≫ Bicategory.whiskerLeft ((sectionsFn F hF i).obj e)
      (sectionsMul F hF i e' e'').hom ≫ (sectionsMul F hF i e (e' ⊗ e'')).hom) ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_comp, ← right_cell, mul_assoc]
  · rw [cell_comp, cell_comp, ← left_cell, cell_associator_hom, one_mul]
  · rw [map_mul, map_mul, map_mul, mapFun_right, mapFun_left]
    exact (centralCore (F.obj p).central).associative i e e' e''

theorem sections_unit_left (i : ι) (e : E) :
    right ((sectionsFn F hF i).obj e) (cell (sectionsUnit F hF i).hom) *
      cell (sectionsMul F hF i (𝟙_ E) e).hom * cell ((sectionsFn F hF i).map (λ_ e).hom) = 1 := by
  refine word_ext _ (Bicategory.whiskerRight (sectionsUnit F hF i).hom ((sectionsFn F hF i).obj e) ≫
      (sectionsMul F hF i (𝟙_ E) e).hom ≫ (sectionsFn F hF i).map (λ_ e).hom)
    (Bicategory.leftUnitor _).hom ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_comp, ← right_cell, mul_assoc]
  · rw [cell_leftUnitor_hom]
  · rw [map_mul, map_mul, map_one, mapFun_right]
    exact (centralCore (F.obj p).central).unit_left i e

theorem sections_unit_right (i : ι) (e : E) :
    left ((sectionsFn F hF i).obj e) (cell (sectionsUnit F hF i).hom) *
      cell (sectionsMul F hF i e (𝟙_ E)).hom * cell ((sectionsFn F hF i).map (ρ_ e).hom) = 1 := by
  refine word_ext _ (Bicategory.whiskerLeft ((sectionsFn F hF i).obj e) (sectionsUnit F hF i).hom ≫
      (sectionsMul F hF i e (𝟙_ E)).hom ≫ (sectionsFn F hF i).map (ρ_ e).hom)
    (Bicategory.rightUnitor _).hom ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_comp, ← left_cell, mul_assoc]
  · rw [cell_rightUnitor_hom]
  · rw [map_mul, map_mul, map_one, mapFun_left]
    exact (centralCore (F.obj p).central).unit_right i e

theorem sections_braided (i : ι) (e e' : E) :
    cell (sectionsMul F hF i e e').hom * cell ((sectionsFn F hF i).map (β_ e e').hom) =
      crossInv (centralSections F hF) ((sectionsFn F hF i).obj e') ((sectionsFn F hF i).obj e) *
        cell (sectionsMul F hF i e' e).hom := by
  refine word_ext _ ((sectionsMul F hF i e e').hom ≫ (sectionsFn F hF i).map (β_ e e').hom)
    ((β_ ((sectionsFn F hF i).obj e) ((sectionsFn F hF i).obj e')).hom ≫
      (sectionsMul F hF i e' e).hom) ?_ ?_ fun p => ?_
  · rw [cell_comp]
  · exact (congrArg (· * _) (cell_braiding _ _ _)).symm.trans (cell_comp _ _).symm
  · rw [map_mul, map_mul, mapFun_crossInv (centralValue F hF p)]
    exact (centralCore (F.obj p).central).braided i e e'

theorem mapFun_half (e : E) {i j : ι} (x : (centralSections F hF).hom i j) (p : P) :
    mapFun ((centralValue F hF p).fn i j) (cell (sectionsHalf F hF e x).hom) =
      cell ((F.obj p).central.halfBraiding e ((centralValue F hF p).obj i j x)).hom :=
  cell_centralHalf F hF e x p

theorem sections_half_natural (e : E) {i j : ι} {x y : (centralSections F hF).hom i j}
    (f : x ⟶ y) : right f (cell (sectionsHalf F hF e x).hom) *
        crossInv (centralSections F hF) f ((sectionsFn F hF j).obj e) =
      cross (centralSections F hF) ((sectionsFn F hF i).obj e) f *
        left f (cell (sectionsHalf F hF e y).hom) := by
  refine word_ext _ (Bicategory.whiskerRight (sectionsHalf F hF e x).hom f ≫
      ((centralSections F hF).swapLeft ((sectionsFn F hF j).obj e) f).hom)
    (((centralSections F hF).swapRight ((sectionsFn F hF i).obj e) f).hom ≫
      Bicategory.whiskerLeft f (sectionsHalf F hF e y).hom) ?_ ?_ fun p => ?_
  · rw [cell_comp, ← right_cell, cell_swapLeft]
  · rw [cell_comp, ← left_cell, cell_swapRight]
  · rw [map_mul, map_mul, mapFun_crossInv (centralValue F hF p), mapFun_cross (centralValue F hF p),
      mapFun_right, mapFun_left, ← mapFun_cell, ← mapFun_cell, mapFun_half, mapFun_half]
    exact (centralCore (F.obj p).central).half_natural e _

theorem sections_half_tensor (e : E) {i j l : ι} (x : (centralSections F hF).hom i j)
    (y : (centralSections F hF).hom j l) :
    cell (sectionsHalf F hF e ((centralSections F hF).tensor x y)).hom =
      tensorRight (centralSections F hF) y (cell (sectionsHalf F hF e x).hom) *
        tensorLeft (centralSections F hF) x (cell (sectionsHalf F hF e y).hom) := by
  refine word_ext _ (sectionsHalf F hF e ((centralSections F hF).tensor x y)).hom
    (eqToHom ((centralSections F hF).actRight_tensor x y _) ≫
      (((centralSections F hF).right y).map x x).map (sectionsHalf F hF e x).hom ≫
      eqToHom ((centralSections F hF).act_middle x y _) ≫
      (((centralSections F hF).left x).map y y).map (sectionsHalf F hF e y).hom ≫
      eqToHom ((centralSections F hF).actLeft_tensor x y _).symm) rfl ?_ fun p => ?_
  · simp only [cell_comp, cell_eqToHom, one_mul, mul_one]
    rfl
  · rw [map_mul, mapFun_tensorRight, mapFun_tensorLeft, mapFun_half, mapFun_half, mapFun_half]
    exact (centralCore (F.obj p).central).half_tensor e _ _

theorem sections_half_hom {e e' : E} (a : e ⟶ e') {i j : ι} (x : (centralSections F hF).hom i j) :
    tensorRight (centralSections F hF) x (cell ((sectionsFn F hF i).map a)) *
        cell (sectionsHalf F hF e' x).hom =
      cell (sectionsHalf F hF e x).hom *
        tensorLeft (centralSections F hF) x (cell ((sectionsFn F hF j).map a)) := by
  refine word_ext _ (((centralSections F hF).actRight x).map ((sectionsFn F hF i).map a) ≫
      (sectionsHalf F hF e' x).hom)
    ((sectionsHalf F hF e x).hom ≫
      ((centralSections F hF).actLeft x).map ((sectionsFn F hF j).map a)) ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_actRight]
  · rw [cell_comp, cell_actLeft]
  · rw [map_mul, map_mul, mapFun_tensorRight, mapFun_tensorLeft, mapFun_half, mapFun_half]
    exact (centralCore (F.obj p).central).half_hom a _

theorem sections_half_mul (e e' : E) {i j : ι} (x : (centralSections F hF).hom i j) :
    tensorRight (centralSections F hF) x (cell (sectionsMul F hF i e e').hom) *
        cell (sectionsHalf F hF (e ⊗ e') x).hom =
      right (((centralSections F hF).actRight x).obj ((sectionsFn F hF i).obj e'))
          (cell (sectionsHalf F hF e x).hom) *
        left (((centralSections F hF).actLeft x).obj ((sectionsFn F hF j).obj e))
          (cell (sectionsHalf F hF e' x).hom) *
        tensorLeft (centralSections F hF) x (cell (sectionsMul F hF j e e').hom) := by
  refine word_ext _ (((centralSections F hF).actRight x).map (sectionsMul F hF i e e').hom ≫
      (sectionsHalf F hF (e ⊗ e') x).hom)
    (eqToHom ((centralSections F hF).actRight_comp x _ _) ≫
      Bicategory.whiskerRight (sectionsHalf F hF e x).hom _ ≫
      Bicategory.whiskerLeft _ (sectionsHalf F hF e' x).hom ≫
      eqToHom ((centralSections F hF).actLeft_comp x _ _).symm ≫
      ((centralSections F hF).actLeft x).map (sectionsMul F hF j e e').hom) ?_ ?_ fun p => ?_
  · rw [cell_comp, cell_actRight]
  · rw [cell_comp, cell_comp, cell_comp, cell_comp, cell_eqToHom, cell_eqToHom, one_mul, one_mul,
      cell_actLeft, ← right_cell, ← left_cell, mul_assoc]
  · have h₁ := congrArg right (Functor.congr_obj ((centralValue F hF p).actRight_comp_fn x)
      ((sectionsFn F hF i).obj e'))
    have h₂ := congrArg left (Functor.congr_obj ((centralValue F hF p).actLeft_comp_fn x)
      ((sectionsFn F hF j).obj e))
    rw [Functor.comp_obj] at h₁ h₂
    rw [map_mul, map_mul, map_mul, mapFun_tensorRight, mapFun_tensorLeft, mapFun_right, mapFun_left,
      ← mapFun_cell, ← mapFun_cell, mapFun_half, mapFun_half, mapFun_half, h₁, h₂]
    exact (centralCore (F.obj p).central).half_mul e e' _

/-- The central functor to coherent sections, with its laws as equations of words. -/
def sectionsCore : CentralCore (centralSections F hF) E where
  fn i := sectionsFn F hF i
  linear i := centralFn_linear F hF i
  unit i := sectionsUnit F hF i
  mul i e e' := sectionsMul F hF i e e'
  natural_left i _ _ a e := by
    refine word_ext _ (Bicategory.whiskerRight ((sectionsFn F hF i).map a)
      ((sectionsFn F hF i).obj e) ≫ (sectionsMul F hF i _ e).hom)
      ((sectionsMul F hF i _ e).hom ≫ (sectionsFn F hF i).map (a ▷ e)) ?_ ?_ fun p => ?_
    · rw [cell_comp, ← right_cell]
    · rw [cell_comp]
    · rw [map_mul, map_mul, mapFun_right]
      exact (centralCore (F.obj p).central).natural_left i a e
  natural_right i e _ _ a := by
    refine word_ext _ (Bicategory.whiskerLeft ((sectionsFn F hF i).obj e)
      ((sectionsFn F hF i).map a) ≫ (sectionsMul F hF i e _).hom)
      ((sectionsMul F hF i e _).hom ≫ (sectionsFn F hF i).map (e ◁ a)) ?_ ?_ fun p => ?_
    · rw [cell_comp, ← left_cell]
    · rw [cell_comp]
    · rw [map_mul, map_mul, mapFun_left]
      exact (centralCore (F.obj p).central).natural_right i e a
  associative i e e' e'' := sections_associative F hF i e e' e''
  unit_left i e := sections_unit_left F hF i e
  unit_right i e := sections_unit_right F hF i e
  braided i e e' := sections_braided F hF i e e'
  half e _ _ x := sectionsHalf F hF e x
  half_natural e _ _ _ _ f := sections_half_natural F hF e f
  half_tensor e _ _ _ x y := sections_half_tensor F hF e x y
  half_hom a _ _ x := sections_half_hom F hF a x
  half_mul e e' _ _ x := sections_half_mul F hF e e' x

/-- The coherent sections of a functor to linear Gray categories over `E`. -/
def sectionsOver : CentralCat.{w, u} k ι E where
  toGrayCat := centralSections F hF
  central := (sectionsCore F hF).toCentralFunctor

end FurtherProofs.CoherentSections
