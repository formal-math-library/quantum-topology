/-
The morphism from the first factor to a relative tensor product.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.FirstFactor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Over
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.WordTensors

/-!
# The morphism from the first factor to a relative tensor product

Let `t : E ⥤ E'` be a braided functor, `X` a linear Gray monoid over `E` and `V` one over `E'`.  The
strict functor `x ↦ (x, 1)` from `X` to the relative tensor product of `X` and `V` over `E` is a
morphism over `t`: the value of an object `e` of `E` in `X` becomes isomorphic to that of `t e` in
`V` by the pure tensor with coefficient `e` and identities.

* `balance X D i e`: this pure tensor.
* `leg X t V`: the morphism.
-/

universe w u v v' u₁ v₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs

open MonoidalCategory (tensorObj tensorUnit)

namespace Cells

variable {k : Type w} [Field k] {ι : Type} {i : ι} {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X Y : CentralCat.{w, u} k ι E} (Φ : X.toGrayCat ⟶ Y.toGrayCat)

/-- Monoidal 2-morphisms between the values of the objects of a rigid category are invertible. -/
theorem isIso_of_mul
    {τ : ∀ e, (Φ.endMap i).obj ((X.central.fn i).obj e) ⟶ (Y.central.fn i).obj e}
    (natural : ∀ {e e' : E} (a : e ⟶ e'),
      mapFun (Φ.fn i i) (cell ((X.central.fn i).map a)) * cell (τ e') =
        cell (τ e) * cell ((Y.central.fn i).map a))
    (unit : mapFun (Φ.fn i i) (cell (unitIso X.central i).hom) * cell (τ (tensorUnit E)) =
      cell (unitIso Y.central i).hom)
    (mul : ∀ e e',
      mapFun (Φ.fn i i) (cell (mulIso X.central i e e').hom) * cell (τ (tensorObj e e')) =
        right ((Φ.endMap i).obj ((X.central.fn i).obj e')) (cell (τ e)) *
          left ((Y.central.fn i).obj e) (cell (τ e')) * cell (mulIso Y.central i e e').hom)
    (e : E) : IsIso (τ e) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
  have := isMonoidal_centralTrans Φ natural unit mul
  exact NatTrans.IsMonoidal.isIso_app_of_rightRigid (centralTrans Φ τ natural) e

end Cells

namespace RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct restricted)

/-! ### The action on units -/

section

variable {k : Type w} [Field k] {ι : Type}

theorem comp_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : b = a) {F : (a ⟶ a) ⥤ (b ⟶ b)}
    (hF : F ≍ 𝟭 (a ⟶ a)) : F ⋙ castEnd h = 𝟭 _ := by
  subst h
  obtain rfl := eq_of_heq hF
  rfl

theorem actRight_unit (D : LinearGrayCat.{w, u} k ι) (i : ι) : D.actRight (D.unit i) = 𝟭 _ :=
  comp_castEnd (D.unit_tensor _) (D.right_unit _ _)

variable {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (X : CentralCat.{w, u} k ι E) (i : ι) {j : ι} {e e' : E}

variable (e) in
theorem act_unit : act X (X.toGrayCat.unit i) e = endo X e i :=
  congrArg (fun F => F.obj (endo X e i)) (actRight_unit X.toGrayCat i)

theorem actMap_unit (s : e ⟶ e') :
    actMap X (X.toGrayCat.unit i) s = cell ((X.central.fn i).map s) := by
  rw [actMap_eq, Cells.tensorRight_unit]

theorem cell_actUnit_unit : cell (actUnit X (X.toGrayCat.unit i)).hom =
    cell (unitIso X.central i).hom :=
  (cell_actUnit X _).trans (Cells.tensorRight_unit _ _)

variable (e e') in
theorem cell_actTensor_unit : cell (actTensor X (X.toGrayCat.unit i) e e').hom =
    cell (mulIso X.central i e e').hom :=
  (cell_actTensor X _ e e').trans (Cells.tensorRight_unit _ _)

variable {i} (e) (x : X.toGrayCat.hom i j)

theorem cell_passLeft_unit : cell (passLeft X e x (X.toGrayCat.unit j)).hom = halfInv X e x :=
  (cell_passLeft X e x _).trans (Cells.tensorRight_unit _ _)

theorem cell_passLeft_unit_inv : cell (passLeft X e x (X.toGrayCat.unit j)).inv = half X e x :=
  left_inv_eq_right_inv (cell_inv_hom _) (by rw [cell_passLeft_unit, halfInv_mul_half])

end

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]

/-! ### The exchange of the values of an object -/

section

variable (X D : CentralCat.{w, u} k ι E) (i : ι) (e : E)

/-- The value of an object of `E` in the first factor. -/
def firstValue : (relativeProduct X D).EndUnit i :=
  PairHom.mk (P := Pair.unit X D i) (Q := Pair.unit X D i) (endo X e i) (𝟙 _)

/-- The value of an object of `E` in the second factor. -/
def secondValue : (relativeProduct X D).EndUnit i := secondHom X (endo D e i)

/-- The exchange of the two values of an object of `E`. -/
noncomputable def balance : firstValue X D i e ⟶ secondValue X D i e :=
  (PureTensor.mk (p := firstValue X D i e) (q := secondValue X D i e) e
    (eqToHom ((act_unit X i e).symm.trans (Bicategory.Strict.id_comp _).symm))
    (eqToHom ((Bicategory.Strict.comp_id _).trans (act_unit D i e)))).toHom

theorem word_balance : IsTensorWord (firstValue X D i e) (secondValue X D i e)
    (cell (balance X D i e)) e 1 1 :=
  ⟨_, rfl, _, _, rfl, cell_eqToHom _, cell_eqToHom _⟩

theorem word_left_balance (e' : E) :
    IsTensorWord (firstValue X D i e ≫ firstValue X D i e')
      (firstValue X D i e ≫ secondValue X D i e')
      (left (firstValue X D i e) (cell (balance X D i e'))) e' 1 1 :=
  ((word_balance X D i e').whiskerLeft (firstValue X D i e)).congr rfl (map_one _)
    ((congrArg₂ (· * ·) ((congrArg _ (pass_id D e' _)).trans (map_one _)) (map_one _)).trans
      (one_mul _))

theorem word_right_balance (e' : E) :
    IsTensorWord (firstValue X D i e ≫ secondValue X D i e')
      (secondValue X D i e ≫ secondValue X D i e')
      (right (secondValue X D i e') (cell (balance X D i e))) e 1 1 :=
  ((word_balance X D i e).whiskerRight (secondValue X D i e')).congr rfl
    ((congrArg₂ (· * ·) (map_one _) ((congrArg _ (pass_id X e _)).trans (map_one _))).trans
      (one_mul _)) (map_one _)

end

/-! ### The morphism -/

variable {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] (X : CentralCat.{w, u} k ι E) (t : E ⥤ E') [t.Braided] [t.Additive]
  [t.Linear k] {i j : ι}

section

variable (V : CentralCat.{w, u} k ι E')

theorem word_unitIso (i : ι) : IsPairWord (𝟙 _)
    (((restricted t (productOver X t V)).central.fn i).obj (tensorUnit E))
    (cell (unitIso (restricted t (productOver X t V)).central i).hom) 1
    (cell (unitIso (restricted t V).central i).hom) :=
  ((word_productUnit X (D := restricted t V) V.central i).comp (word_productMap X
    (D := restricted t V) V.central i (Functor.LaxMonoidal.ε t))).congr (cell_comp _ _).symm
      (one_mul _) (cell_comp _ _).symm

theorem word_mulIso (i : ι) (e e' : E) :
    IsPairWord (((restricted t (productOver X t V)).central.fn i).obj e ≫
        ((restricted t (productOver X t V)).central.fn i).obj e')
      (((restricted t (productOver X t V)).central.fn i).obj (tensorObj e e'))
      (cell (mulIso (restricted t (productOver X t V)).central i e e').hom) 1
      (cell (mulIso (restricted t V).central i e e').hom) :=
  ((word_productMul X (D := restricted t V) V.central i _ _).comp (word_productMap X
    (D := restricted t V) V.central i (Functor.LaxMonoidal.μ t e e'))).congr (cell_comp _ _).symm
      (one_mul _) (cell_comp _ _).symm

end

variable {κ : Type} [Subsingleton κ] (c : ι → κ) (V : CentralCat.{w, u} k κ E')

/-- The strict functor of the morphism. -/
noncomputable def legFunctor :
    X.toGrayCat ⟶ (restricted t (productOver X t (V.reindex c))).toGrayCat :=
  firstFactor c (restricted t V)

theorem isPair_legFunctor {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} (η : f ⟶ g) :
    IsPair (X := X) (D := restricted t (V.reindex c)) (firstMap c (restricted t V) η) (cell η) 1 :=
  isPair_firstMap c (restricted t V) η

/-- The comparison of the values of an object of `E`. -/
noncomputable def legValue (i : ι) (e : E) :
    ((legFunctor X t c V).endMap i).obj ((X.central.fn i).obj e) ⟶
      ((restricted t (productOver X t (V.reindex c))).central.fn i).obj e :=
  balance X (restricted t (V.reindex c)) i e

theorem legValue_natural (i : ι) {e e' : E} (s : e ⟶ e') :
    mapFun ((legFunctor X t c V).fn i i) (cell ((X.central.fn i).map s)) *
        cell (legValue X t c V i e') =
      cell (legValue X t c V i e) *
        cell (((restricted t (productOver X t (V.reindex c))).central.fn i).map s) := by
  refine (((word_balance X (restricted t (V.reindex c)) i e).comp (word_productMap X
    (D := restricted t (V.reindex c)) (V.reindex c).central i (t.map s))).eq_of_moves
      ((isPair_legFunctor X t c V ((X.central.fn i).map s)).word.comp_tensor
        (word_balance X (restricted t (V.reindex c)) i e')) s ?_ ?_).symm
  · rw [map_one, one_mul, one_mul, mul_one]
    exact (left_id_cell _).trans (actMap_unit X i s)
  · rw [map_one, one_mul, one_mul, mul_one]
    exact (right_id_cell _).trans (actMap_unit (restricted t (V.reindex c)) i s)

theorem legValue_unit (i : ι) :
    mapFun ((legFunctor X t c V).fn i i) (cell (unitIso X.central i).hom) *
        cell (legValue X t c V i (tensorUnit E)) =
      cell (unitIso (restricted t (productOver X t (V.reindex c))).central i).hom := by
  refine ((isPair_legFunctor X t c V (unitIso X.central i).hom).word.comp_tensor
    (word_balance X (restricted t (V.reindex c)) i (tensorUnit E))).eq
      (word_unitIso X t (V.reindex c) i).isTensorWord ?_ ?_
  · rw [mul_one, one_mul]
    exact ((left_id_cell _).trans (cell_actUnit_unit X i)).symm
  · rw [map_one, one_mul, ← cell_actUnit_unit]
    exact ((congrArg (· * _) (right_id_cell _)).trans (cell_inv_hom _)).symm

theorem legValue_mul (i : ι) (e e' : E) :
    mapFun ((legFunctor X t c V).fn i i) (cell (mulIso X.central i e e').hom) *
        cell (legValue X t c V i (tensorObj e e')) =
      right (((legFunctor X t c V).endMap i).obj ((X.central.fn i).obj e'))
          (cell (legValue X t c V i e)) *
        left (((restricted t (productOver X t (V.reindex c))).central.fn i).obj e)
          (cell (legValue X t c V i e')) *
        cell (mulIso (restricted t (productOver X t (V.reindex c))).central i e e').hom := by
  rw [← exchange]
  refine (((isPair_legFunctor X t c V (mulIso X.central i e e').hom).word.comp_tensor
    (word_balance X (restricted t (V.reindex c)) i (tensorObj e e'))).cast
      (firstHom_comp c (restricted t V) _ _) rfl).eq
        (((word_left_balance X (restricted t (V.reindex c)) i e e').comp_tensor
          (word_right_balance X (restricted t (V.reindex c)) i e e')).comp
            (word_mulIso X t (V.reindex c) i e e')) ?_ ?_
  · simp only [map_one, one_mul, mul_one]
    refine (cell_actTensor_unit X i e e').symm.trans ((left_id_cell _).symm.trans ?_)
    exact congrArg (fun f => left f _) (Bicategory.Strict.id_comp (𝟙 (X.toGrayCat.unit i))).symm
  · simp only [map_one, mul_one]
    refine (cell_inv_hom (actTensor (restricted t (V.reindex c))
      ((V.reindex c).toGrayCat.unit i) e e')).symm.trans
        (congrArg₂ (· * ·) ((right_id_cell _).symm.trans ?_)
          (cell_actTensor_unit (restricted t (V.reindex c)) i e e'))
    exact congrArg (fun f => right f _)
      (Bicategory.Strict.id_comp (𝟙 ((V.reindex c).toGrayCat.unit i))).symm

theorem word_actRight_balance (e : E) (x : X.toGrayCat.hom i j) :
    IsTensorWord (P := firstObj c X (restricted t V) i j x)
      (Q := firstObj c X (restricted t V) i j x)
      (firstHom c (restricted t V) (act X x e))
      (act (productOver X t (V.reindex c)) (firstObj c X (restricted t V) i j x) (t.obj e))
      (Cells.tensorRight (relativeProduct X (restricted t (V.reindex c)))
        (firstObj c X (restricted t V) i j x) (cell (legValue X t c V i e))) e 1 1 :=
  (((word_balance X (restricted t (V.reindex c)) i e).actRight
    (firstObj c X (restricted t V) i j x)).cast
      (Functor.congr_obj ((firstFactor (X := X) c (restricted t V)).actRight_comp_fn x) _).symm
        rfl).congr rfl (map_one _) (map_one _)

theorem legValue_half (e : E) (x : X.toGrayCat.hom i j) :
    mapFun ((legFunctor X t c V).fn i j) (cell (X.central.halfBraiding e x).hom) *
        Cells.tensorLeft (restricted t (productOver X t (V.reindex c))).toGrayCat
          ((legFunctor X t c V).obj i j x) (cell (legValue X t c V j e)) =
      Cells.tensorRight (restricted t (productOver X t (V.reindex c))).toGrayCat
          ((legFunctor X t c V).obj i j x) (cell (legValue X t c V i e)) *
        cell ((restricted t (productOver X t (V.reindex c))).central.halfBraiding e
          ((legFunctor X t c V).obj i j x)).hom := by
  refine (((isPair_legFunctor X t c V (X.central.halfBraiding e x).hom).word.cast rfl
    (Functor.congr_obj ((firstFactor (X := X) c (restricted t V)).actLeft_comp_fn x) _)).comp_tensor
      (((word_balance X (restricted t (V.reindex c)) j e).tensorLeft
        (firstObj c X (restricted t V) i j x)).castEnd
          ((relativeProduct X (restricted t (V.reindex c))).tensor_unit _))).eq
            ((word_actRight_balance X t c V e x).comp (word_productHalf X
              (D := restricted t (V.reindex c)) (V.reindex c).central (t.obj e)
                (firstObj c X (restricted t V) i j x))) ?_ ?_
  · simp only [map_one, one_mul, mul_one]
    refine Eq.trans (congrArg (_ * ·) (Eq.trans ?_ (cell_passLeft_unit X e x)))
      (half_mul_halfInv X e x)
    exact (congrArg (fun f => left f _) ((X.toGrayCat.left x).map_id _)).trans (left_id_cell _)
  · simp only [map_one, one_mul, mul_one]
    refine Eq.trans ?_ (cell_passLeft_unit_inv (restricted t (V.reindex c)) e
      (unitAt V.toGrayCat (c i) (c j)))
    exact (congrArg (fun f => right f _) ((V.toGrayCat.left _).map_id _)).trans (right_id_cell _)

instance isIso_legValue (i : ι) (e : E) : IsIso (legValue X t c V i e) :=
  isIso_of_mul (k := k) (legFunctor X t c V) (legValue_natural X t c V i) (legValue_unit X t c V i)
    (legValue_mul X t c V i) e

/-- The morphism from the first factor, `x ↦ (x, 1)`. -/
noncomputable def leg : X ⟶ restricted t (productOver X t (V.reindex c)) :=
  centralHom (legFunctor X t c V) (fun i e => asIso (legValue X t c V i e))
    (fun i _ _ => legValue_natural X t c V i) (legValue_unit X t c V) (legValue_mul X t c V)
    fun e _ _ => legValue_half X t c V e

end RelativeProduct

end FurtherProofs
