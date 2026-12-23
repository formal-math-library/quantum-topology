/-
The central functor to monomial matrices.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialCells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.QuotientCentral

/-!
# The central functor to monomial matrices

A central functor to a linear Gray category gives one to the monomial matrices over it: the value of
an object is the diagonal matrix of its values.

## Main definitions

* `monomialFn S X`: the values.
* `monomialHalf S X e a`: the half-braiding of the value at `e` past the matrix `a`.
* `monomialCore S X`: the data of the central functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories Monomial

variable {k : Type w} [Field k] {ι : Type} [Finite ι] (S : Submonoid (Function.End ι))
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (X : CentralCat.{w, u} k ι E)

/-- The value of the central functor, as a matrix of 1-morphisms. -/
def monomialFn : E ⥤ (monomialMatrices S X.toGrayCat).EndUnit 0 where
  obj e := hom (σ := 1) fun i => (X.central.fn i).obj e
  map a := twoHom fun i => (X.central.fn i).map a
  map_id e := congrArg twoHom (funext fun i => (X.central.fn i).map_id e)
  map_comp a b := congrArg twoHom (funext fun i => (X.central.fn i).map_comp a b)

/-- The action of a value on a matrix on its right. -/
theorem actRight_hom (a : (monomialMatrices S X.toGrayCat).hom 0 0)
    (z : ∀ i, X.toGrayCat.EndUnit i) :
    ((monomialMatrices S X.toGrayCat).actRight a).obj (hom (σ := 1) z) =
      hom (σ := a.1) fun i => (X.toGrayCat.actRight (a.2 i)).obj (z i) :=
  castEnd_hom (σ := a.1) (funext fun i => X.toGrayCat.unit_tensor (a.2 i)) _

/-- The action of a value on a matrix on its left. -/
theorem actLeft_hom (a : (monomialMatrices S X.toGrayCat).hom 0 0)
    (z : ∀ i, X.toGrayCat.EndUnit i) :
    ((monomialMatrices S X.toGrayCat).actLeft a).obj (hom (σ := 1) z) =
      hom (σ := a.1) fun i => (X.toGrayCat.actLeft (a.2 i)).obj (z (a.1.1 i)) :=
  castEnd_hom (σ := a.1) (funext fun i => X.toGrayCat.tensor_unit (a.2 i)) _

/-- The half-braidings of values past a matrix. -/
def monomialHalf (e : E) (a : (monomialMatrices S X.toGrayCat).hom 0 0) :
    ((monomialMatrices S X.toGrayCat).actRight a).obj ((monomialFn S X).obj e) ≅
      ((monomialMatrices S X.toGrayCat).actLeft a).obj ((monomialFn S X).obj e) :=
  eqToIso (actRight_hom S X a fun i => (X.central.fn i).obj e) ≪≫
    twoIso (σ := a.1) (fun i => X.central.halfBraiding e (a.2 i)) ≪≫
      eqToIso (actLeft_hom S X a fun i => (X.central.fn i).obj e).symm

/-- The half-braiding past a matrix consists of those past its entries. -/
theorem cell_monomialHalf (e : E) (a : (monomialMatrices S X.toGrayCat).hom 0 0) :
    Cells.cell (monomialHalf S X e a).hom =
      Cells.cell (twoHom (σ := a.1) fun i => (X.central.halfBraiding e (a.2 i)).hom) :=
  Cells.cell_castIso _ (twoIso (σ := a.1) fun i => X.central.halfBraiding e (a.2 i)) _

/-- The half-braidings of values are natural in the matrix. -/
theorem monomialHalf_natural (e : E) {a b : (monomialMatrices S X.toGrayCat).hom 0 0} (f : a ⟶ b) :
    Cells.right f (Cells.cell (monomialHalf S X e a).hom) *
        Cells.crossInv (monomialMatrices S X.toGrayCat) f ((monomialFn S X).obj e) =
      Cells.cross (monomialMatrices S X.toGrayCat) ((monomialFn S X).obj e) f *
        Cells.left f (Cells.cell (monomialHalf S X e b).hom) := by
  cases f with
  | zero =>
    refine (congrArg₂ (· * ·) ((Cells.right_cell (zeroHom a b) (monomialHalf S X e a).hom).trans
      (word_zeroHom _ (comp_zeroHom _) (comp_zeroHom _))) (word_zeroHom _ ?_ ?_)).trans
        (congrArg₂ (· * ·) (word_zeroHom _ ?_ ?_) ((Cells.left_cell (zeroHom a b)
          (monomialHalf S X e b).hom).trans (word_zeroHom _ rfl rfl))).symm
    all_goals rfl
  | @of σ x y f =>
    let J := X.central
    let m := fun s t : FurtherProofs.Cells (matrices S X.toGrayCat) => s * t
    refine (congrArg₂ m ((congrArg (Cells.right (hom f)) (cell_monomialHalf S X e ⟨σ, x⟩)).trans
      (Cells.right_cell (hom f) (twoHom fun i => (J.halfBraiding e (x i)).hom))) rfl).trans ?_
    refine Eq.trans ?_ (congrArg₂ m rfl ((congrArg (Cells.left (hom f))
      (cell_monomialHalf S X e ⟨σ, y⟩)).trans
        (Cells.left_cell (hom f) (twoHom fun i => (J.halfBraiding e (y i)).hom)))).symm
    refine (word_twoHom (σ := σ) fun i => ?_).symm.trans ((congrArg Cells.cell
      (congrArg (twoHom (σ := σ)) (funext fun i => J.natural e (f i)))).trans
        (word_twoHom (σ := σ) fun i => ?_))
    · exact (cell_comp _ _).trans (congrArg (_ ++ ·) (cell_castSquare _ _ _ _))
    · exact (cell_comp _ _).trans (congrArg (· ++ _) (cell_castSquare _ _ _ _))

/-- The half-braidings of values past a product of matrices. -/
theorem monomialHalf_tensor (e : E) (a b : (monomialMatrices S X.toGrayCat).hom 0 0) :
    Cells.cell (monomialHalf S X e ((monomialMatrices S X.toGrayCat).tensor a b)).hom =
      Cells.tensorRight (monomialMatrices S X.toGrayCat) b (Cells.cell (monomialHalf S X e a).hom) *
        Cells.tensorLeft (monomialMatrices S X.toGrayCat) a
          (Cells.cell (monomialHalf S X e b).hom) := by
  rw [cell_monomialHalf, cell_monomialHalf, cell_monomialHalf]
  refine word_twoHom (σ := b.1 * a.1) fun i => ?_
  refine (congrArg cell (X.central.tensor e (a.2 i) (b.2 (a.1.1 i)))).trans ?_
  exact (cell_eqToHom_comp _ _).trans ((cell_comp_eqToHom_comp _ _ _).trans
    (congrArg (_ ++ ·) (cell_comp_eqToHom _ _)))

/-- The half-braidings of values are natural. -/
theorem monomialHalf_hom {e e' : E} (t : e ⟶ e') (a : (monomialMatrices S X.toGrayCat).hom 0 0) :
    Cells.tensorRight (monomialMatrices S X.toGrayCat) a (Cells.cell ((monomialFn S X).map t)) *
        Cells.cell (monomialHalf S X e' a).hom =
      Cells.cell (monomialHalf S X e a).hom *
        Cells.tensorLeft (monomialMatrices S X.toGrayCat) a
          (Cells.cell ((monomialFn S X).map t)) := by
  rw [cell_monomialHalf, cell_monomialHalf]
  refine (word_twoHom (σ := a.1) fun i => ?_).symm.trans ((congrArg Cells.cell
    (congrArg (twoHom (σ := a.1)) (funext fun i => X.central.natural_hom t (a.2 i)))).trans
      (word_twoHom (σ := a.1) fun i => ?_))
  · exact (cell_comp _ _).trans (congrArg (· ++ _) (cell_castEnd _ _))
  · exact (cell_comp _ _).trans (congrArg (_ ++ ·) (cell_castEnd _ _))

/-- The comparison of a composite of values with the value at a tensor product. -/
def monomialMul (e e' : E) : (monomialFn S X).obj e ≫ (monomialFn S X).obj e' ≅
    (monomialFn S X).obj (MonoidalCategory.tensorObj e e') :=
  twoIso (σ := 1) fun i => Cells.mulIso X.central i e e'

/-- The half-braidings of values are monoidal. -/
theorem monomialHalf_mul (e e' : E) (a : (monomialMatrices S X.toGrayCat).hom 0 0) :
    Cells.tensorRight (monomialMatrices S X.toGrayCat) a (Cells.cell (monomialMul S X e e').hom) *
        Cells.cell (monomialHalf S X (MonoidalCategory.tensorObj e e') a).hom =
      Cells.right (((monomialMatrices S X.toGrayCat).actRight a).obj ((monomialFn S X).obj e'))
          (Cells.cell (monomialHalf S X e a).hom) *
        Cells.left (((monomialMatrices S X.toGrayCat).actLeft a).obj ((monomialFn S X).obj e))
          (Cells.cell (monomialHalf S X e' a).hom) *
        Cells.tensorLeft (monomialMatrices S X.toGrayCat) a
          (Cells.cell (monomialMul S X e e').hom) := by
  let J := X.central
  let r (i : ι) := (X.toGrayCat.actRight (a.2 i)).obj ((J.fn i).obj e')
  let l (i : ι) := (X.toGrayCat.actLeft (a.2 i)).obj ((J.fn (a.1.1 i)).obj e)
  have hr : Cells.right
      (((monomialMatrices S X.toGrayCat).actRight a).obj ((monomialFn S X).obj e'))
      (Cells.cell (monomialHalf S X e a).hom) =
        Cells.cell (twoHom (σ := a.1) fun i => (J.halfBraiding e (a.2 i)).hom ▷ r i) :=
    (congrArg₂ (fun f w => Cells.right f w) (actRight_hom S X a fun i => (J.fn i).obj e')
      (cell_monomialHalf S X e a)).trans (Cells.right_cell (hom (σ := a.1) r) (twoHom (σ := a.1) _))
  have hl : Cells.left (((monomialMatrices S X.toGrayCat).actLeft a).obj ((monomialFn S X).obj e))
      (Cells.cell (monomialHalf S X e' a).hom) =
        Cells.cell (twoHom (σ := a.1) fun i => l i ◁ (J.halfBraiding e' (a.2 i)).hom) :=
    (congrArg₂ (fun f w => Cells.left f w) (actLeft_hom S X a fun i => (J.fn i).obj e)
      (cell_monomialHalf S X e' a)).trans (Cells.left_cell (hom (σ := a.1) l) (twoHom (σ := a.1) _))
  rw [cell_monomialHalf, hr, hl]
  refine (word_twoHom (σ := a.1) fun i => ?_).symm.trans ((Cells.cell_of_cell (cell_twoHom
    (σ := a.1) fun i => congrArg cell (J.monoidal e e' (a.2 i)))).trans
      ((word_twoHom (σ := a.1) (θ := fun i => (J.halfBraiding e (a.2 i)).hom ▷ r i ≫
        l i ◁ (J.halfBraiding e' (a.2 i)).hom) fun i => ?_).trans
          (congrArg (· * _) (word_twoHom (σ := a.1) fun i => cell_comp _ _))))
  · exact (cell_comp _ _).trans (congrArg (· ++ _) (cell_castEnd _ _))
  · exact (cell_eqToHom_comp _ _).trans ((congrArg cell (Category.assoc _ _ _).symm).trans
      ((cell_comp_eqToHom_comp _ _ _).trans (congrArg (_ ++ ·) (cell_castEnd _ _))))

/-- The data of the central functor to monomial matrices. -/
def monomialCore : Cells.CentralCore (monomialMatrices S X.toGrayCat) E where
  fn _ := monomialFn S X
  linear _ := by
    have h (i : ι) := (X.central.linear i).1
    have h' (i : ι) := (X.central.linear i).2
    exact ⟨⟨congrArg twoHom (funext fun i => (h i).map_add)⟩,
      ⟨fun a c => congrArg twoHom (funext fun i => (h' i).map_smul a c)⟩⟩
  unit _ := twoIso (σ := 1) fun i => Cells.unitIso X.central i
  mul _ := monomialMul S X
  natural_left _ e₁ e₂ a e := by
    rw [Cells.right_cell, ← Cells.cell_comp, ← Cells.cell_comp]
    exact congrArg Cells.cell (congrArg twoHom (funext fun i =>
      Functor.LaxMonoidal.μ_natural_left (X.central.fn i) a e))
  natural_right _ e e₁ e₂ a := by
    rw [Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp]
    exact congrArg Cells.cell (congrArg twoHom (funext fun i =>
      Functor.LaxMonoidal.μ_natural_right (X.central.fn i) e a))
  associative _ e e' e'' := by
    rw [Cells.right_cell, Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp, ← Cells.cell_comp]
    refine Cells.cell_of_cell (cell_twoHom (σ := 1) fun i => ?_)
    refine (congrArg cell ((Category.assoc _ _ _).trans
      (Functor.LaxMonoidal.associativity (X.central.fn i) e e' e''))).trans ?_
    change cell ((α_ _ _ _).hom ≫ _) = _
    rw [Strict.associator_eqToIso, eqToIso.hom]
    exact cell_eqToHom_comp _ _
  unit_left _ e := by
    rw [Cells.right_cell, ← Cells.cell_comp, ← Cells.cell_comp]
    refine (Cells.cell_of_cell (cell_twoHom (σ := 1) fun i => ?_)).trans
      (Cells.cell_id ((monomialFn S X).obj e))
    refine (congrArg cell ((Category.assoc _ _ _).trans
      (Functor.LaxMonoidal.left_unitality (X.central.fn i) e).symm)).trans ?_
    change cell (λ_ _).hom = _
    rw [Strict.leftUnitor_eqToIso, eqToIso.hom, ← Category.comp_id (eqToHom _)]
    exact cell_eqToHom_comp _ _
  unit_right _ e := by
    rw [Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp]
    refine (Cells.cell_of_cell (cell_twoHom (σ := 1) fun i => ?_)).trans
      (Cells.cell_id ((monomialFn S X).obj e))
    refine (congrArg cell ((Category.assoc _ _ _).trans
      (Functor.LaxMonoidal.right_unitality (X.central.fn i) e).symm)).trans ?_
    change cell (ρ_ _).hom = _
    rw [Strict.rightUnitor_eqToIso, eqToIso.hom, ← Category.comp_id (eqToHom _)]
    exact cell_eqToHom_comp _ _
  braided _ e e' := by
    rw [← Cells.cell_comp]
    refine word_twoHom (σ := 1) fun i => ?_
    refine (congrArg cell (Functor.LaxBraided.braided (F := X.central.fn i) e e')).trans ?_
    exact (cell_comp _ _).trans (congrArg (· ++ _) (cell_braiding _ _))
  half e _ _ a := monomialHalf S X e a
  half_natural e _ _ _ _ f := monomialHalf_natural S X e f
  half_tensor e _ _ _ a b := monomialHalf_tensor S X e a b
  half_hom t _ _ a := monomialHalf_hom S X t a
  half_mul e e' _ _ a := monomialHalf_mul S X e e' a

end FurtherProofs.MultifusionClassification
