/-
Monomial matrices over a linear Gray category with a central functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Corner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialCore

/-!
# Monomial matrices over a braided category

## Main definitions

* `monomialCat S X`: the monomial matrices with their central functor.
* `monomial S`: the monomial matrices with the matrix units on the diagonal, as a functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories Monomial

variable {k : Type w} [Field k] {ι : Type} [Finite ι] (S : Submonoid (Function.End ι))
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (X : CentralCat.{w, u} k ι E)

/-- Monomial matrices over a linear Gray category with a central functor. -/
def monomialCat : CentralCat.{w, u} k (Fin 1) E :=
  ⟨monomialMatrices S X.toGrayCat, (monomialCore S X).toCentralFunctor⟩

/-- The matrix units on the diagonal. -/
def monomialFrame [DecidableEq ι] (i : ι) :
    𝟙 ((monomialCat S X).toGrayCat.unit 0) ⟶ 𝟙 ((monomialCat S X).toGrayCat.unit 0) :=
  twoHom (σ := 1) fun l => if l = i then 𝟙 (𝟙 (X.toGrayCat.unit l)) else
    (0 : 𝟙 (X.toGrayCat.unit l) ⟶ 𝟙 (X.toGrayCat.unit l))

section

variable {X} {Y : CentralCat.{w, u} k ι E} (Ψ : X ⟶ Y)

/-- The image of a matrix of endomorphisms of units. -/
theorem endMap_hom (z : ∀ i, X.toGrayCat.EndUnit i) :
    ((monomialMap (S := S) Ψ.functor).endMap 0).obj (hom (σ := 1) z) =
      hom (σ := 1) fun i => (Ψ.functor.endMap i).obj (z i) :=
  castEnd_hom (σ := 1) (funext fun i => Ψ.functor.obj_unit i) _

/-- The isomorphisms of a morphism, as matrices. -/
def monomialIso (e : E) : ((monomialMap (S := S) Ψ.functor).endMap 0).obj ((monomialFn S X).obj e) ≅
    (monomialFn S Y).obj e :=
  eqToIso (endMap_hom S Ψ fun i => (X.central.fn i).obj e) ≪≫
    twoIso (σ := 1) fun i => Cells.compatIso Ψ i e

/-- The isomorphisms of a morphism, entry by entry. -/
theorem cell_monomialIso (e : E) : Cells.cell (monomialIso S Ψ e).hom =
    Cells.cell (twoHom (S := S) (σ := 1) fun i => (Cells.compatIso Ψ i e).hom) :=
  Cells.cell_eqToIso_trans _ (twoIso (σ := 1) fun i => Cells.compatIso Ψ i e)

/-- The isomorphisms of a morphism respect the comparisons of tensor products. -/
theorem monomialIso_mul (e e' : E) :
    Cells.mapFun ((monomialMap (S := S) Ψ.functor).fn 0 0) (Cells.cell (monomialMul S X e e').hom) *
        Cells.cell (monomialIso S Ψ (MonoidalCategory.tensorObj e e')).hom =
      Cells.right (((monomialMap (S := S) Ψ.functor).endMap 0).obj ((monomialFn S X).obj e'))
          (Cells.cell (monomialIso S Ψ e).hom) *
        Cells.left ((monomialFn S Y).obj e) (Cells.cell (monomialIso S Ψ e').hom) *
          Cells.cell (monomialMul S Y e e').hom := by
  let r (i : ι) := (Ψ.functor.endMap i).obj ((X.central.fn i).obj e')
  let l (i : ι) := (Y.central.fn i).obj e
  have hr : Cells.right (((monomialMap (S := S) Ψ.functor).endMap 0).obj ((monomialFn S X).obj e'))
      (Cells.cell (monomialIso S Ψ e).hom) =
        Cells.cell (twoHom (S := S) (σ := 1) fun i => (Cells.compatIso Ψ i e).hom ▷ r i) :=
    (congrArg₂ (fun f w => Cells.right f w) (endMap_hom S Ψ fun i => (X.central.fn i).obj e')
      (cell_monomialIso S Ψ e)).trans (Cells.right_cell (hom (σ := 1) r) (twoHom (σ := 1) _))
  have hl : Cells.left ((monomialFn S Y).obj e) (Cells.cell (monomialIso S Ψ e').hom) =
      Cells.cell (twoHom (S := S) (σ := 1) fun i => l i ◁ (Cells.compatIso Ψ i e').hom) :=
    (congrArg (Cells.left _) (cell_monomialIso S Ψ e')).trans
      (Cells.left_cell (hom (σ := 1) l) (twoHom (σ := 1) _))
  have h (i : ι) := (Ψ.compat.isMonoidal i).tensor e e'
  simp only [Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ, Category.assoc,
    MonoidalCategory.tensorHom_def] at h
  rw [cell_monomialIso, hr, hl]
  refine (word_twoHom (σ := 1) fun i => ?_).symm.trans ((Cells.cell_of_cell (cell_twoHom
    (σ := 1) fun i => congrArg cell (h i))).trans
      ((word_twoHom (σ := 1) (θ := fun i => (Cells.compatIso Ψ i e).hom ▷ r i ≫
        l i ◁ (Cells.compatIso Ψ i e').hom) fun i => ?_).trans
          (congrArg (· * _) (word_twoHom (σ := 1) fun i => cell_comp _ _))))
  · exact (cell_eqToHom_comp _ _).trans ((cell_comp _ _).trans
      (congrArg (· ++ _) (cell_castEnd _ _)))
  · exact (congrArg cell (Category.assoc _ _ _).symm).trans (cell_comp _ _)

/-- The isomorphisms of a morphism are natural. -/
theorem monomialIso_natural {e e' : E} (a : e ⟶ e') :
    Cells.mapFun ((monomialMap (S := S) Ψ.functor).fn 0 0) (Cells.cell ((monomialFn S X).map a)) *
        Cells.cell (monomialIso S Ψ e').hom =
      Cells.cell (monomialIso S Ψ e).hom * Cells.cell ((monomialFn S Y).map a) := by
  rw [cell_monomialIso, cell_monomialIso]
  refine (word_twoHom (σ := 1) fun i => ?_).symm.trans ((congrArg Cells.cell
    (congrArg (twoHom (σ := 1)) (funext fun i => (Ψ.compat.iso i).hom.naturality a))).trans
      (word_twoHom (σ := 1) fun i => cell_comp _ _))
  exact (cell_comp _ _).trans (congrArg (· ++ _) (cell_castEnd _ _))

/-- The isomorphisms of a morphism respect the comparisons of units. -/
theorem monomialIso_unit : Cells.mapFun ((monomialMap (S := S) Ψ.functor).fn 0 0)
      (Cells.cell (twoHom (S := S) (σ := 1) fun i => (Cells.unitIso X.central i).hom)) *
        Cells.cell (monomialIso S Ψ (MonoidalCategoryStruct.tensorUnit E)).hom =
      Cells.cell (twoHom (S := S) (σ := 1) fun i => (Cells.unitIso Y.central i).hom) := by
  rw [cell_monomialIso]
  refine (word_twoHom (σ := 1) fun i => ?_).symm
  have h := congrArg cell (Ψ.compat.isMonoidal i).unit
  rw [Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε, Category.assoc] at h
  exact h.symm.trans ((cell_eqToHom_comp _ _).trans ((cell_comp _ _).trans
    (congrArg (· ++ _) (cell_castEnd _ _))))

/-- The isomorphisms of a morphism respect half-braidings. -/
theorem monomialIso_half (e : E) (a : (monomialMatrices S X.toGrayCat).hom 0 0) :
    Cells.mapFun ((monomialMap (S := S) Ψ.functor).fn 0 0) (Cells.cell (monomialHalf S X e a).hom) *
        Cells.tensorLeft (monomialMatrices S Y.toGrayCat)
          ((monomialMap (S := S) Ψ.functor).obj 0 0 a) (Cells.cell (monomialIso S Ψ e).hom) =
      Cells.tensorRight (monomialMatrices S Y.toGrayCat)
          ((monomialMap (S := S) Ψ.functor).obj 0 0 a) (Cells.cell (monomialIso S Ψ e).hom) *
        Cells.cell (monomialHalf S Y e ((monomialMap (S := S) Ψ.functor).obj 0 0 a)).hom := by
  rw [cell_monomialHalf, cell_monomialHalf, cell_monomialIso]
  refine (word_twoHom (σ := a.1) fun i => ?_).symm.trans ((Cells.cell_of_cell (cell_twoHom
    (σ := a.1) fun i => congrArg cell (Ψ.compat.halfBraiding e (a.2 i)))).trans
      (word_twoHom (σ := a.1) fun i => ?_))
  · exact (cell_comp_eqToHom_comp _ _ _).trans (congrArg (_ ++ ·) (cell_castEnd _ _))
  · exact (cell_eqToHom_comp _ _).trans ((cell_comp _ _).trans
      (congrArg (· ++ _) (cell_castEnd _ _)))

/-- The morphism of monomial matrices given by a morphism. -/
def monomialHom : monomialCat S X ⟶ monomialCat S Y :=
  Cells.centralHom (X := monomialCat S X) (Y := monomialCat S Y) (monomialMap Ψ.functor)
    (fun _ => monomialIso S Ψ) (fun _ => monomialIso_natural S Ψ) (fun _ => monomialIso_unit S Ψ)
    (fun _ => monomialIso_mul S Ψ) (fun e _ _ => monomialIso_half S Ψ e)

/-- The isomorphisms of the morphism of monomial matrices are matrices of isomorphisms. -/
theorem cell_compatIso_monomialHom (e : E) :
    Cells.cell (Cells.compatIso (monomialHom S Ψ) 0 e).hom =
      Cells.cell (twoHom (S := S) (σ := 1) fun i => (Cells.compatIso Ψ i e).hom) :=
  cell_monomialIso S Ψ e

/-- Morphisms preserve the matrix units on the diagonal. -/
theorem map_monomialFrame [DecidableEq ι] (i : ι) :
    Cells.mapFun ((monomialMap (S := S) Ψ.functor).fn 0 0) (Cells.cell (monomialFrame S X i)) =
      Cells.cell (monomialFrame S Y i) := by
  refine Cells.cell_of_cell (cell_twoHom (σ := 1) fun l => ?_)
  change cell (((Ψ.functor.fn l l).map _ _).map (if l = i then 𝟙 (𝟙 (X.toGrayCat.unit l)) else 0)) =
    cell (if l = i then 𝟙 (𝟙 (Y.toGrayCat.unit l)) else 0)
  split_ifs
  · rw [CategoryTheory.Functor.map_id, (Ψ.functor.fn l l).map_id, Ψ.functor.obj_unit]
  · rw [twoFun_map_zero, (Ψ.functor.fn l l).map_id, Ψ.functor.obj_unit]

end

/-- Monomial matrices with the matrix units on the diagonal, as a functor. -/
def monomial [DecidableEq ι] : CentralCat.{w, u} k ι E ⥤ Framed.{w, u} k ι E where
  obj X := ⟨monomialCat S X, monomialFrame S X⟩
  map Ψ := ⟨monomialHom S Ψ, map_monomialFrame S Ψ⟩
  map_id X := by
    refine Subtype.ext (Cells.centralHom_ext (functor_ext fun {_ _ _ _ F G} α => ?_) fun _ e => ?_)
    · cases F <;> cases G <;> rfl
    · exact (cell_compatIso_monomialHom S (𝟙 X) e).trans rfl
  map_comp {X Y Z} Ψ Ψ' := by
    refine Subtype.ext (Cells.centralHom_ext (functor_ext fun {_ _ _ _ F G} α => ?_) fun _ e => ?_)
    · cases F <;> cases G <;> rfl
    · refine (cell_compatIso_monomialHom S (Ψ ≫ Ψ') e).trans (Eq.trans ?_
        (Cells.cell_compatIso_comp (monomialHom S Ψ) (monomialHom S Ψ') 0 e).symm)
      refine (word_twoHom (σ := 1) fun i => ?_).trans (congrArg₂ (· * ·) (congrArg
        (Cells.mapFun ((monomialMap (S := S) Ψ'.functor).fn 0 0))
          (cell_compatIso_monomialHom S Ψ e)).symm (cell_compatIso_monomialHom S Ψ' e).symm)
      refine (congrArg cell (CentralCat.comp_app Ψ Ψ' i e)).trans ((cell_eqToHom_comp _ _).trans
        ((cell_comp _ _).trans (congrArg (· ++ _) (cell_castEnd _ _))))

/-- The strict functor of monomial matrices given by a morphism. -/
theorem monomial_map_functor [DecidableEq ι] {X Y : CentralCat.{w, u} k ι E} (Ψ : X ⟶ Y) :
    ((monomial S).map Ψ).1.functor = monomialMap Ψ.functor := rfl

/-- The isomorphisms of the morphism of monomial matrices given by a morphism. -/
theorem cell_compatIso_monomial [DecidableEq ι] {X Y : CentralCat.{w, u} k ι E} (Ψ : X ⟶ Y)
    (e : E) : Cells.cell (Cells.compatIso ((monomial S).map Ψ).1 0 e).hom =
      Cells.cell (twoHom (S := S) (σ := 1) fun i => (Cells.compatIso Ψ i e).hom) :=
  cell_compatIso_monomialHom S Ψ e

end FurtherProofs.MultifusionClassification
