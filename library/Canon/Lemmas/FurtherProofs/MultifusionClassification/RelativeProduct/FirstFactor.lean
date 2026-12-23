/-
The strict functor from the first factor to a relative tensor product.
-/
import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Product

/-!
# The first factor of a relative tensor product

A linear Gray category maps to its relative tensor products with linear Gray monoids by
`x ↦ (x, 1)`.

* `unitAt D i j`: the unit of `D` as an object of any 2-category of morphisms, for one object.
* `firstFactor c D`: the strict functor to the product with the restriction of `D` along `c`.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

section

variable {k : Type w} [Field k] {κ : Type} [Subsingleton κ] (D : LinearGrayCat.{w, u} k κ)
  (i j l : κ)

/-- The unit of a linear Gray monoid. -/
def unitAt : D.hom i j := Subsingleton.elim i j ▸ D.unit i

theorem tensor_unitAt : D.tensor (unitAt D i j) (unitAt D j l) = unitAt D i l := by
  obtain rfl := Subsingleton.elim i j
  obtain rfl := Subsingleton.elim i l
  exact D.unit_tensor _

theorem cell_left_unitAt :
    GrayCategories.cell (((D.left (unitAt D i j)).map _ _).map (𝟙 (𝟙 (unitAt D j l)))) =
      GrayCategories.cell (𝟙 (𝟙 (unitAt D i l))) := by
  rw [CategoryTheory.Functor.map_id, LinearTwoFun.map_id, tensor_unitAt]

theorem cell_right_unitAt :
    GrayCategories.cell (((D.right (unitAt D j l)).map _ _).map (𝟙 (𝟙 (unitAt D i j)))) =
      GrayCategories.cell (𝟙 (𝟙 (unitAt D i l))) := by
  rw [CategoryTheory.Functor.map_id, LinearTwoFun.map_id, tensor_unitAt]

end

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]

theorem IsPair.heq {X D : CentralCat.{w, u} k ι E} {i j : ι} {P Q : (homCore X D i j).toTwoCat}
    {p q p' q' : P ⟶ Q} (hp : p = p') (hq : q = q') {u : p ⟶ q} {v : p' ⟶ q'}
    {x x' : Cells (X.toGrayCat.hom i j)} {y y' : Cells (D.toGrayCat.hom i j)} (h : IsPair u x y)
    (h' : IsPair v x' y') (hx : x = x') (hy : y = y') : u ≍ v := by
  subst hp hq hx hy
  exact heq_of_eq (h.eq h')

variable {κ : Type} [Subsingleton κ] (c : ι → κ) (X : CentralCat.{w, u} k ι E)
  (D : CentralCat.{w, u} k κ E) {i j l : ι}

/-- The pair of an object and the unit. -/
def firstObj (i j : ι) (x : X.toGrayCat.hom i j) : (homCore X (D.reindex c) i j).toTwoCat :=
  Pair.mk (X := X) (D := D.reindex c) x (unitAt D.toGrayCat (c i) (c j))

variable {X}

section

variable {x y z : X.toGrayCat.hom i j}

/-- The pair of a 1-morphism and the identity of the unit. -/
def firstHom (f : x ⟶ y) : firstObj c X D i j x ⟶ firstObj c X D i j y :=
  PairHom.mk (P := firstObj c X D i j x) (Q := firstObj c X D i j y) f (𝟙 _)

theorem firstHom_id (x : X.toGrayCat.hom i j) : firstHom c D (𝟙 x) = 𝟙 (firstObj c X D i j x) := rfl

theorem firstHom_comp (f : x ⟶ y) (g : y ⟶ z) :
    firstHom c D (f ≫ g) = firstHom c D f ≫ firstHom c D g :=
  congrArg (PairHom.mk (P := firstObj c X D i j x) (Q := firstObj c X D i j z) (f ≫ g))
    (Bicategory.Strict.id_comp _).symm

/-- The pair of a 2-morphism and an identity. -/
noncomputable def firstMap {f g : x ⟶ y} (η : f ⟶ g) : firstHom c D f ⟶ firstHom c D g :=
  (PureTensor.ofPair (p := firstHom c D f) (q := firstHom c D g) η (𝟙 _)).toHom

theorem isPair_firstMap {f g : x ⟶ y} (η : f ⟶ g) : IsPair (firstMap c D η) (cell η) 1 :=
  ⟨η, 𝟙 _, rfl, rfl, cell_id _⟩

variable (x y) in
/-- The functors of the first factor on the categories of 1-morphisms. -/
noncomputable def firstFunctor : (x ⟶ y) ⥤ (firstObj c X D i j x ⟶ firstObj c X D i j y) where
  obj := firstHom c D
  map := firstMap c D
  map_id _ := rfl
  map_comp η θ := (isPair_firstMap c D _).eq (((isPair_firstMap c D η).comp
    (isPair_firstMap c D θ)).congr (cell_comp η θ).symm (one_mul _))

theorem firstFunctor_linear (x y : X.toGrayCat.hom i j) :
    (firstFunctor c D x y).Additive ∧ (firstFunctor c D x y).Linear k :=
  ⟨⟨fun {_ _ η θ} => (congrArg (· ≫ _) (Preadditive.add_comp _ _ _ η θ _)).trans
    (Preadditive.add_comp _ _ _ _ _ _)⟩, ⟨fun {_ _} η c =>
      (congrArg (· ≫ _) (Linear.smul_comp _ _ _ c η _)).trans (Linear.smul_comp _ _ _ _ _ _)⟩⟩

end

/-- The strict 2-functors of the first factor. -/
noncomputable def firstFun (i j : ι) : LinearTwoFun (X.toGrayCat.hom i j)
    (homCore X (D.reindex c) i j).toTwoCat (firstObj c X D i j) :=
  GrayCategories.mkTwoFun _ (firstFunctor c D) (firstFunctor_linear c D) (firstHom_id c D)
    (firstHom_comp c D)
    (fun p _ _ θ => (isPair_firstMap c D _).heq (firstHom_comp c D _ _) (firstHom_comp c D _ _)
      ((isPair_firstMap c D θ).whiskerLeft (firstHom c D p)) (left_cell p θ).symm (map_one _).symm)
    (fun η q => (isPair_firstMap c D _).heq (firstHom_comp c D _ _) (firstHom_comp c D _ _)
      ((isPair_firstMap c D η).whiskerRight (firstHom c D q)) (right_cell q η).symm
        (map_one _).symm)

theorem firstObj_tensor (x : X.toGrayCat.hom i j) (y : X.toGrayCat.hom j l) :
    firstObj c X D i l (X.toGrayCat.tensor x y) =
      tensor (firstObj c X D i j x) (firstObj c X D j l y) :=
  Pair.ext' rfl (tensor_unitAt D.toGrayCat (c i) (c j) (c l)).symm

theorem cell_firstMap_left (a : X.toGrayCat.hom i j) {x y : X.toGrayCat.hom j l} {f g : x ⟶ y}
    (η : f ⟶ g) :
    GrayCategories.cell (((tensorLeft (firstObj c X D i j a) l).map _ _).map (firstMap c D η)) =
      GrayCategories.cell (firstMap c D (((X.toGrayCat.left a).map x y).map η)) :=
  (congrArg GrayCategories.cell (map_ofPair (p := firstHom c D f) (q := firstHom c D g)
    (EquivariantFun.tensorLeft X a l)
    (EquivariantFun.tensorLeft (D.reindex c) (unitAt D.toGrayCat (c i) (c j)) l) η (𝟙 _))).trans
      (cell_ofPair_congr rfl (cell_left_unitAt D.toGrayCat (c i) (c j) (c l)))

theorem cell_firstMap_right (b : X.toGrayCat.hom j l) {x y : X.toGrayCat.hom i j} {f g : x ⟶ y}
    (η : f ⟶ g) :
    GrayCategories.cell (((tensorRight i (firstObj c X D j l b)).map _ _).map (firstMap c D η)) =
      GrayCategories.cell (firstMap c D (((X.toGrayCat.right b).map x y).map η)) :=
  (congrArg GrayCategories.cell (map_ofPair (p := firstHom c D f) (q := firstHom c D g)
    (EquivariantFun.tensorRight X i b)
    (EquivariantFun.tensorRight (D.reindex c) i (unitAt D.toGrayCat (c j) (c l))) η (𝟙 _))).trans
      (cell_ofPair_congr rfl (cell_right_unitAt D.toGrayCat (c i) (c j) (c l)))

theorem cell_firstMap_interchange {a a' : X.toGrayCat.hom i j} {b b' : X.toGrayCat.hom j l}
    (p : a ⟶ a') (q : b ⟶ b') :
    GrayCategories.cell (interchange (X := X) (D := D.reindex c) (firstHom c D p)
        (firstHom c D q)).hom =
      GrayCategories.cell (firstMap c D (X.toGrayCat.interchange p q).hom) :=
  cell_ofPair_congr rfl ((GrayCategories.cell_interchange_id_left (D.reindex c).toGrayCat _ _).trans
    ((congrArg GrayCategories.cell (CategoryTheory.Functor.map_id _ _).symm).trans
      (cell_left_unitAt D.toGrayCat (c i) (c j) (c l))))

/-- The strict functor from the first factor, `x ↦ (x, 1)`. -/
noncomputable def firstFactor :
    LinearGrayCat.Functor X.toGrayCat (relativeProduct X (D.reindex c)) where
  obj := firstObj c X D
  fn := firstFun c D
  obj_unit _ := rfl
  obj_tensor := firstObj_tensor c D
  fn_left a x y := GrayCategories.heq_functor (firstObj_tensor c D a x) (firstObj_tensor c D a y)
    fun η => (cell_firstMap_left c D a η).symm
  fn_right b x y := GrayCategories.heq_functor (firstObj_tensor c D x b) (firstObj_tensor c D y b)
    fun η => (cell_firstMap_right c D b η).symm
  fn_interchange p q :=
    (GrayCategories.cell_eq_iff.1 (cell_firstMap_interchange c D p q)).2.2.2.2.symm

end FurtherProofs.RelativeProduct
