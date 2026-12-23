/-
Central functors of linear Gray categories from equations between words of 2-morphisms.
-/
import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords

/-!
# Central functors and words of 2-morphisms

The laws of a central functor as equations in the universal monoids of 2-morphisms, and central
functors from such equations.

## Main definitions

* `Cells.CentralCore D E`: the data of a central functor with its laws as equations of words.
* `Cells.CentralCore.toCentralFunctor`: the central functor.
* `Cells.centralCore J`: the data and the equations of a given central functor.
* `Cells.centralTrans`: monoidal transformations of central functors from equations.
* `Cells.centralHom`: morphisms of linear Gray categories with central functors from equations.
* `Cells.compatIso`: the isomorphisms of a given morphism, with their equations.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.Cells

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-! ### Moved 2-morphisms -/

section

variable {B : LinearTwoCat.{w, u} k} {a b : B}

/-- An identification of the endomorphisms of equal objects does not change the element of a
2-morphism. -/
theorem cell_castEnd (h : a = b) {p q : a ⟶ a} (η : p ⟶ q) :
    cell ((castEnd h).map η) = cell η := by
  subst h; rfl

/-- A moved square has the same element. -/
theorem cell_castSquare {a' b' : B} (ha : a = a') (hb : b = b') {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b}
    (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) :
    cell (castSquare ha hb e hf).hom = cell e.hom := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; rfl

end

/-- The action of a 2-morphism of endomorphisms of a unit on the right. -/
theorem cell_actRight (x : D.hom i j) {z z' : D.EndUnit i} (η : z ⟶ z') :
    cell ((D.actRight x).map η) = tensorRight D x (cell η) :=
  cell_castEnd _ _

/-- The action of a 2-morphism of endomorphisms of a unit on the left. -/
theorem cell_actLeft (x : D.hom i j) {z z' : D.EndUnit j} (η : z ⟶ z') :
    cell ((D.actLeft x).map η) = tensorLeft D x (cell η) :=
  cell_castEnd _ _

/-- The exchange of an endomorphism of the unit on the right with a 1-morphism. -/
theorem cell_swapRight {x y : D.hom i j} (z : D.EndUnit i) (f : x ⟶ y) :
    cell (D.swapRight z f).hom = cross D z f :=
  cell_castSquare _ _ _ _

/-- The exchange of an endomorphism of the unit on the left with a 1-morphism. -/
theorem cell_swapLeft {x y : D.hom i j} (z : D.EndUnit j) (f : x ⟶ y) :
    cell (D.swapLeft z f).hom = crossInv D f z :=
  cell_castSquare _ _ _ _

/-- The braiding of two endomorphisms of a unit is an inverse interchange. -/
theorem cell_braiding (z z' : D.EndUnit i) :
    cell (f := z ≫ z') (g := z' ≫ z) (β_ z z').hom = crossInv D z' z := by
  have hR (z : D.EndUnit i) : ((D.right (D.unit i)).map (D.unit i) (D.unit i)).obj z ≍ z :=
    heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) z
  have hL (z : D.EndUnit i) : ((D.left (D.unit i)).map (D.unit i) (D.unit i)).obj z ≍ z :=
    heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) z
  have h := (D.tensor_unit (D.unit i)).symm
  exact cell_heq h h (LinearTwoCat.heq_comp h h h (hL z).symm (hR z').symm)
    (LinearTwoCat.heq_comp h h h (hR z').symm (hL z).symm)
    ((D.grayMonoid i).endUnitBraiding_inv z' z)

open MonoidalCategory

variable (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- The data of a central functor, with all laws as equations between words of 2-morphisms. -/
structure CentralCore where
  /-- The functors to the endomorphisms of the units. -/
  fn (i : ι) : E ⥤ D.EndUnit i
  /-- The functors are linear. -/
  linear (i : ι) : (fn i).Additive ∧ (fn i).Linear k
  /-- The comparison of the identity with the value at the unit. -/
  unit (i : ι) : 𝟙 (D.unit i) ≅ (fn i).obj (𝟙_ E)
  /-- The comparison of a composite of values with the value at a tensor product. -/
  mul (i : ι) (e e' : E) : (fn i).obj e ≫ (fn i).obj e' ≅ (fn i).obj (e ⊗ e')
  /-- The comparison is natural in the first object. -/
  natural_left (i : ι) {e₁ e₂ : E} (a : e₁ ⟶ e₂) (e : E) :
    right ((fn i).obj e) (cell ((fn i).map a)) * cell (mul i e₂ e).hom =
      cell (mul i e₁ e).hom * cell ((fn i).map (a ▷ e))
  /-- The comparison is natural in the second object. -/
  natural_right (i : ι) (e : E) {e₁ e₂ : E} (a : e₁ ⟶ e₂) :
    left ((fn i).obj e) (cell ((fn i).map a)) * cell (mul i e e₂).hom =
      cell (mul i e e₁).hom * cell ((fn i).map (e ◁ a))
  /-- The comparison is associative. -/
  associative (i : ι) (e e' e'' : E) :
    right ((fn i).obj e'') (cell (mul i e e').hom) * cell (mul i (e ⊗ e') e'').hom *
        cell ((fn i).map (α_ e e' e'').hom) =
      left ((fn i).obj e) (cell (mul i e' e'').hom) * cell (mul i e (e' ⊗ e'')).hom
  /-- The value at the unit is a left unit. -/
  unit_left (i : ι) (e : E) : right ((fn i).obj e) (cell (unit i).hom) *
    cell (mul i (𝟙_ E) e).hom * cell ((fn i).map (λ_ e).hom) = 1
  /-- The value at the unit is a right unit. -/
  unit_right (i : ι) (e : E) : left ((fn i).obj e) (cell (unit i).hom) *
    cell (mul i e (𝟙_ E)).hom * cell ((fn i).map (ρ_ e).hom) = 1
  /-- The braiding of `E` is carried to that of the endomorphisms of the unit. -/
  braided (i : ι) (e e' : E) : cell (mul i e e').hom * cell ((fn i).map (β_ e e').hom) =
    crossInv D ((fn i).obj e') ((fn i).obj e) * cell (mul i e' e).hom
  /-- The half-braidings of the values. -/
  half (e : E) {i j : ι} (x : D.hom i j) :
    (D.actRight x).obj ((fn i).obj e) ≅ (D.actLeft x).obj ((fn j).obj e)
  /-- The half-braidings are natural in the object. -/
  half_natural (e : E) {i j : ι} {x y : D.hom i j} (f : x ⟶ y) :
    right f (cell (half e x).hom) * crossInv D f ((fn j).obj e) =
      cross D ((fn i).obj e) f * left f (cell (half e y).hom)
  /-- The half-braiding past a tensor product. -/
  half_tensor (e : E) {i j l : ι} (x : D.hom i j) (y : D.hom j l) :
    cell (half e (D.tensor x y)).hom =
      tensorRight D y (cell (half e x).hom) * tensorLeft D x (cell (half e y).hom)
  /-- The half-braidings are natural in the object of `E`. -/
  half_hom {e e' : E} (a : e ⟶ e') {i j : ι} (x : D.hom i j) :
    tensorRight D x (cell ((fn i).map a)) * cell (half e' x).hom =
      cell (half e x).hom * tensorLeft D x (cell ((fn j).map a))
  /-- The half-braidings are monoidal in the object of `E`. -/
  half_mul (e e' : E) {i j : ι} (x : D.hom i j) :
    tensorRight D x (cell (mul i e e').hom) * cell (half (e ⊗ e') x).hom =
      right ((D.actRight x).obj ((fn i).obj e')) (cell (half e x).hom) *
        left ((D.actLeft x).obj ((fn j).obj e)) (cell (half e' x).hom) *
          tensorLeft D x (cell (mul j e e').hom)

namespace CentralCore

variable {D E} (C : CentralCore D E)

/-- The monoidal structure of the functors. -/
def coreMonoidal (i : ι) : (C.fn i).CoreMonoidal where
  εIso := C.unit i
  μIso := C.mul i
  μIso_hom_natural_left {e₁ e₂} a e := by
    change Bicategory.whiskerRight ((C.fn i).map a) ((C.fn i).obj e) ≫ (C.mul i e₂ e).hom =
      (C.mul i e₁ e).hom ≫ (C.fn i).map (a ▷ e)
    refine cell_injective ?_
    rw [cell_comp, cell_comp, ← right_cell]
    exact C.natural_left i a e
  μIso_hom_natural_right {e₁ e₂} e a := by
    change Bicategory.whiskerLeft ((C.fn i).obj e) ((C.fn i).map a) ≫ (C.mul i e e₂).hom =
      (C.mul i e e₁).hom ≫ (C.fn i).map (e ◁ a)
    refine cell_injective ?_
    rw [cell_comp, cell_comp, ← left_cell]
    exact C.natural_right i e a
  associativity e e' e'' := by
    change Bicategory.whiskerRight (C.mul i e e').hom ((C.fn i).obj e'') ≫
        (C.mul i (e ⊗ e') e'').hom ≫ (C.fn i).map (α_ e e' e'').hom =
      (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft ((C.fn i).obj e) (C.mul i e' e'').hom ≫ (C.mul i e (e' ⊗ e'')).hom
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_comp, cell_comp, cell_associator_hom, one_mul, ← right_cell,
      ← left_cell, ← mul_assoc]
    exact C.associative i e e' e''
  left_unitality e := by
    change (Bicategory.leftUnitor _).hom = Bicategory.whiskerRight (C.unit i).hom ((C.fn i).obj e) ≫
      (C.mul i (𝟙_ E) e).hom ≫ (C.fn i).map (λ_ e).hom
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_leftUnitor_hom, ← right_cell, ← mul_assoc]
    exact (C.unit_left i e).symm
  right_unitality e := by
    change (Bicategory.rightUnitor _).hom = Bicategory.whiskerLeft ((C.fn i).obj e) (C.unit i).hom ≫
      (C.mul i e (𝟙_ E)).hom ≫ (C.fn i).map (ρ_ e).hom
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_rightUnitor_hom, ← left_cell, ← mul_assoc]
    exact (C.unit_right i e).symm

/-- The functors are braided. -/
@[instance_reducible]
def toBraided (i : ι) : (C.fn i).Braided where
  toMonoidal := (C.coreMonoidal i).toMonoidal
  braided e e' := by
    change (C.mul i e e').hom ≫ (C.fn i).map (β_ e e').hom =
      (β_ ((C.fn i).obj e) ((C.fn i).obj e')).hom ≫ (C.mul i e' e).hom
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_braiding]
    exact C.braided i e e'

/-- The central functor. -/
def toCentralFunctor : D.CentralFunctor E where
  fn := C.fn
  braided := C.toBraided
  linear := C.linear
  halfBraiding e _ _ x := C.half e x
  natural e i j x y f := by
    refine cell_injective ?_
    rw [cell_comp, cell_comp, ← right_cell, ← left_cell, cell_swapRight, cell_swapLeft]
    exact C.half_natural e f
  tensor e i j l x y := by
    refine cell_injective ?_
    simp only [cell_comp, cell_eqToHom, one_mul, mul_one]
    exact C.half_tensor e x y
  natural_hom a i j x := by
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_actRight, cell_actLeft]
    exact C.half_hom a x
  monoidal e e' i j x := by
    refine cell_injective ?_
    simp only [cell_comp, cell_eqToHom, one_mul, cell_actRight, cell_actLeft, ← right_cell,
      ← left_cell]
    exact (C.half_mul e e' x).trans (mul_assoc _ _ _)

end CentralCore

/-! ### The words of a central functor -/

section

variable {D E} (J : D.CentralFunctor E)

/-- The comparison of the identity with the value at the unit. -/
def unitIso (i : ι) : 𝟙 (D.unit i) ≅ (J.fn i).obj (𝟙_ E) := Functor.Monoidal.εIso (J.fn i)

/-- The comparison of a composite of values with the value at a tensor product. -/
def mulIso (i : ι) (e e' : E) : (J.fn i).obj e ≫ (J.fn i).obj e' ≅ (J.fn i).obj (e ⊗ e') :=
  Functor.Monoidal.μIso (J.fn i) e e'

/-- The data of a central functor, with the laws as equations between words. -/
def centralCore : CentralCore D E where
  fn := J.fn
  linear := J.linear
  unit := unitIso J
  mul := mulIso J
  natural_left i e₁ e₂ a e := by
    rw [right_cell, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxMonoidal.μ_natural_left (J.fn i) a e)
  natural_right i e e₁ e₂ a := by
    rw [left_cell, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxMonoidal.μ_natural_right (J.fn i) e a)
  associative i e e' e'' := by
    have h := congrArg cell (Functor.LaxMonoidal.associativity (J.fn i) e e' e'')
    rw [right_cell, left_cell, mul_assoc, ← cell_comp, ← cell_comp, ← cell_comp]
    refine h.trans ((cell_comp _ _).trans ?_)
    exact (congrArg (· * _) (cell_associator_hom _ _ _)).trans (one_mul _)
  unit_left i e := by
    have h := congrArg cell (Functor.LaxMonoidal.left_unitality (J.fn i) e)
    rw [right_cell, mul_assoc, ← cell_comp, ← cell_comp]
    exact h.symm.trans (cell_leftUnitor_hom _)
  unit_right i e := by
    have h := congrArg cell (Functor.LaxMonoidal.right_unitality (J.fn i) e)
    rw [left_cell, mul_assoc, ← cell_comp, ← cell_comp]
    exact h.symm.trans (cell_rightUnitor_hom _)
  braided i e e' := by
    rw [← cell_braiding, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxBraided.braided (F := J.fn i) e e')
  half e _ _ x := J.halfBraiding e x
  half_natural e i j x y f := by
    rw [← cell_swapRight, ← cell_swapLeft, right_cell, left_cell, ← cell_comp, ← cell_comp,
      J.natural]
  half_tensor e i j l x y := by
    have h := congrArg cell (J.tensor e x y)
    simp only [cell_comp, cell_eqToHom, one_mul, mul_one] at h
    exact h
  half_hom a i j x := by
    rw [← cell_actRight, ← cell_actLeft, ← cell_comp, ← cell_comp, J.natural_hom]
  half_mul e e' i j x := by
    have h := congrArg cell (J.monoidal e e' x)
    simp only [cell_comp, cell_eqToHom, one_mul, cell_actRight, cell_actLeft, ← right_cell,
      ← left_cell] at h
    exact h.trans (mul_assoc _ _ _).symm

end

/-! ### Morphisms -/

section

variable {D E} {X Y : CentralCat.{w, u} k ι E} (Φ : X.toGrayCat ⟶ Y.toGrayCat)

/-- The functor on endomorphisms of a unit does not change the element of a 2-morphism. -/
theorem cell_endMap {D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D') {z z' : D.EndUnit i}
    (η : z ⟶ z') : cell ((Φ.endMap i).map η) = mapFun (Φ.fn i i) (cell η) :=
  cell_castEnd _ _

/-- The natural transformation of central functors given by 2-morphisms between their values. -/
def centralTrans (τ : ∀ e, (Φ.endMap i).obj ((X.central.fn i).obj e) ⟶ (Y.central.fn i).obj e)
    (natural : ∀ {e e' : E} (a : e ⟶ e'),
      mapFun (Φ.fn i i) (cell ((X.central.fn i).map a)) * cell (τ e') =
        cell (τ e) * cell ((Y.central.fn i).map a)) :
    X.central.fn i ⋙ Φ.endMap i ⟶ Y.central.fn i where
  app := τ
  naturality e e' a := by
    refine cell_injective ?_
    rw [cell_comp, cell_comp]
    exact (congrArg (· * _) (cell_endMap Φ _)).trans (natural a)

/-- It is monoidal if the 2-morphisms respect the unit and tensor products. -/
theorem isMonoidal_centralTrans
    {τ : ∀ e, (Φ.endMap i).obj ((X.central.fn i).obj e) ⟶ (Y.central.fn i).obj e}
    (natural : ∀ {e e' : E} (a : e ⟶ e'),
      mapFun (Φ.fn i i) (cell ((X.central.fn i).map a)) * cell (τ e') =
        cell (τ e) * cell ((Y.central.fn i).map a))
    (unit : mapFun (Φ.fn i i) (cell (unitIso X.central i).hom) * cell (τ (𝟙_ E)) =
      cell (unitIso Y.central i).hom)
    (mul : ∀ e e', mapFun (Φ.fn i i) (cell (mulIso X.central i e e').hom) * cell (τ (e ⊗ e')) =
      right ((Φ.endMap i).obj ((X.central.fn i).obj e')) (cell (τ e)) *
        left ((Y.central.fn i).obj e) (cell (τ e')) * cell (mulIso Y.central i e e').hom) :
    NatTrans.IsMonoidal (centralTrans Φ τ natural) := by
  constructor
  · refine cell_injective ?_
    rw [Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε, Category.assoc]
    refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans
      ((one_mul _).trans ((congrArg (· * _) (cell_endMap Φ _)).trans unit)))
  · intro e e'
    refine cell_injective ?_
    rw [Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ, Category.assoc,
      MonoidalCategory.tensorHom_def]
    refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans
      ((one_mul _).trans ((congrArg (· * _) (cell_endMap Φ _)).trans ((mul e e').trans ?_))))
    rw [right_cell, left_cell, ← cell_comp, ← cell_comp]
    rfl

/-- A morphism of linear Gray categories with central functors from a strict functor and
isomorphisms that satisfy the equations between words. -/
def centralHom (iso : ∀ i e, (Φ.endMap i).obj ((X.central.fn i).obj e) ≅ (Y.central.fn i).obj e)
    (natural : ∀ i {e e' : E} (a : e ⟶ e'),
      mapFun (Φ.fn i i) (cell ((X.central.fn i).map a)) * cell (iso i e').hom =
        cell (iso i e).hom * cell ((Y.central.fn i).map a))
    (unit : ∀ i, mapFun (Φ.fn i i) (cell (unitIso X.central i).hom) * cell (iso i (𝟙_ E)).hom =
      cell (unitIso Y.central i).hom)
    (mul : ∀ i e e', mapFun (Φ.fn i i) (cell (mulIso X.central i e e').hom) *
        cell (iso i (e ⊗ e')).hom =
      right ((Φ.endMap i).obj ((X.central.fn i).obj e')) (cell (iso i e).hom) *
        left ((Y.central.fn i).obj e) (cell (iso i e').hom) * cell (mulIso Y.central i e e').hom)
    (half : ∀ e {i j : ι} (x : X.toGrayCat.hom i j),
      mapFun (Φ.fn i j) (cell (X.central.halfBraiding e x).hom) *
          tensorLeft Y.toGrayCat (Φ.obj i j x) (cell (iso j e).hom) =
        tensorRight Y.toGrayCat (Φ.obj i j x) (cell (iso i e).hom) *
          cell (Y.central.halfBraiding e (Φ.obj i j x)).hom) : X ⟶ Y where
  functor := Φ
  compat :=
    { iso := fun i => NatIso.ofComponents (iso i) fun a =>
        (centralTrans Φ (fun e => (iso i e).hom) (natural i)).naturality a
      isMonoidal := fun i => isMonoidal_centralTrans Φ (natural i) (unit i) (mul i)
      halfBraiding := fun e i j x => by
        refine cell_injective ?_
        simp only [cell_comp, cell_eqToHom, one_mul, cell_actLeft, cell_actRight]
        exact half e x }

variable (Ψ : X ⟶ Y)

/-- The isomorphisms of a morphism. -/
def compatIso (i : ι) (e : E) :
    (Ψ.functor.endMap i).obj ((X.central.fn i).obj e) ≅ (Y.central.fn i).obj e :=
  (Ψ.compat.iso i).app e

/-- The isomorphisms of a morphism are natural. -/
theorem compatIso_natural (i : ι) {e e' : E} (a : e ⟶ e') :
    mapFun (Ψ.functor.fn i i) (cell ((X.central.fn i).map a)) * cell (compatIso Ψ i e').hom =
      cell (compatIso Ψ i e).hom * cell ((Y.central.fn i).map a) := by
  have h := congrArg cell ((Ψ.compat.iso i).hom.naturality a)
  rw [cell_comp, cell_comp] at h
  exact (congrArg (· * _) (cell_endMap Ψ.functor _)).symm.trans h

/-- The isomorphisms of a morphism respect the unit. -/
theorem compatIso_unit (i : ι) : mapFun (Ψ.functor.fn i i) (cell (unitIso X.central i).hom) *
    cell (compatIso Ψ i (𝟙_ E)).hom = cell (unitIso Y.central i).hom := by
  have h := congrArg cell (Ψ.compat.isMonoidal i).unit
  rw [Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε, Category.assoc] at h
  refine Eq.trans ?_ h
  exact ((cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans
    ((one_mul _).trans (congrArg (· * _) (cell_endMap Ψ.functor _))))).symm

/-- The isomorphisms of a morphism respect tensor products. -/
theorem compatIso_mul (i : ι) (e e' : E) :
    mapFun (Ψ.functor.fn i i) (cell (mulIso X.central i e e').hom) *
        cell (compatIso Ψ i (e ⊗ e')).hom =
      right ((Ψ.functor.endMap i).obj ((X.central.fn i).obj e')) (cell (compatIso Ψ i e).hom) *
        left ((Y.central.fn i).obj e) (cell (compatIso Ψ i e').hom) *
          cell (mulIso Y.central i e e').hom := by
  have h := congrArg cell ((Ψ.compat.isMonoidal i).tensor e e')
  rw [Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ, Category.assoc,
    MonoidalCategory.tensorHom_def] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact ((cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans
      ((one_mul _).trans (congrArg (· * _) (cell_endMap Ψ.functor _))))).symm
  · rw [right_cell, left_cell, ← cell_comp, ← cell_comp]
    rfl

/-- The isomorphisms of a morphism respect the half-braidings. -/
theorem compatIso_half (e : E) (x : X.toGrayCat.hom i j) :
    mapFun (Ψ.functor.fn i j) (cell (X.central.halfBraiding e x).hom) *
        tensorLeft Y.toGrayCat (Ψ.functor.obj i j x) (cell (compatIso Ψ j e).hom) =
      tensorRight Y.toGrayCat (Ψ.functor.obj i j x) (cell (compatIso Ψ i e).hom) *
        cell (Y.central.halfBraiding e (Ψ.functor.obj i j x)).hom := by
  have h := congrArg cell (Ψ.compat.halfBraiding e x)
  simp only [cell_comp, cell_eqToHom, one_mul, cell_actLeft, cell_actRight] at h
  exact h

/-- The isomorphisms of an identity are identities. -/
theorem cell_compatIso_id (X : CentralCat.{w, u} k ι E) (i : ι) (e : E) :
    cell (compatIso (𝟙 X) i e).hom = 1 :=
  cell_id _

/-- The isomorphisms of a composite. -/
theorem cell_compatIso_comp {Z : CentralCat.{w, u} k ι E} (Ψ' : Y ⟶ Z) (i : ι) (e : E) :
    cell (compatIso (Ψ ≫ Ψ') i e).hom =
      mapFun (Ψ'.functor.fn i i) (cell (compatIso Ψ i e).hom) * cell (compatIso Ψ' i e).hom := by
  refine (congrArg cell (CentralCat.comp_app Ψ Ψ' i e)).trans ?_
  refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans ?_)
  exact (one_mul _).trans (congrArg (· * _) (cell_endMap Ψ'.functor _))

/-- Morphisms are equal if their functors and the elements of their isomorphisms are. -/
theorem centralHom_ext {Ψ Ψ' : X ⟶ Y} (h : Ψ.functor = Ψ'.functor)
    (h' : ∀ i e, cell (compatIso Ψ i e).hom = cell (compatIso Ψ' i e).hom) : Ψ = Ψ' := by
  obtain ⟨Φ, c⟩ := Ψ
  obtain ⟨Φ', c'⟩ := Ψ'
  obtain rfl : Φ = Φ' := h
  exact CentralCat.Hom.ext' rfl fun i e => heq_of_eq (cell_injective (h' i e))

end

end FurtherProofs.Cells
