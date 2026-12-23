import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells

/-!
# The symmetric monoidal category of central endomorphisms

The central endomorphisms of a linear Gray category form a linear symmetric monoidal category: the
tensor product is composition, and the braiding is that of the endomorphisms of the units.  Taking
the endomorphism of the unit of an object is a linear braided functor.

## Main results

* `CentralEnd.comp`, `CentralEnd.unit`: the tensor product and its unit.
* `CentralEnd.braiding`: the braiding of two central endomorphisms.
* `CentralEnd.braiding_comm`: it commutes with the half-braidings.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m : ι}

namespace CentralEnd

open LinearGrayCat ShortProofs.HigherFusion.WittBimodule

/-- The half-braiding past a tensor product, without its ends. -/
theorem cell_halfBraiding_tensor (z : D.CentralEnd) (x : D.hom i j) (y : D.hom j l) :
    cell (z.halfBraiding (D.tensor x y)).hom =
      vcomp (rightCell D y (cell (z.halfBraiding x).hom))
        (leftCell D x (cell (z.halfBraiding y).hom)) := by
  refine (congrArg cell (z.tensor x y)).trans ?_
  simp

/-- The half-braiding of a composite of two central endomorphisms. -/
def compBraiding (z z' : D.CentralEnd) (x : D.hom i j) :
    (D.actRight x).obj (z.app i ≫ z'.app i) ≅ (D.actLeft x).obj (z.app j ≫ z'.app j) :=
  eqToIso (D.actRight_comp x _ _) ≪≫ whiskerRightIso (z.halfBraiding x) _ ≪≫
    whiskerLeftIso _ (z'.halfBraiding x) ≪≫ eqToIso (D.actLeft_comp x _ _).symm

/-- The half-braiding of a composite, without its ends. -/
theorem cell_compBraiding (z z' : D.CentralEnd) (x : D.hom i j) :
    cell (compBraiding z z' x).hom =
      vcomp (rwhisker (cell (z.halfBraiding x).hom) (rightArr D x (arr (z'.app i))))
        (lwhisker (leftArr D x (arr (z.app j))) (cell (z'.halfBraiding x).hom)) := by
  simp [compBraiding]

/-- The composite of two central endomorphisms. -/
def comp (z z' : D.CentralEnd) : D.CentralEnd where
  app i := z.app i ≫ z'.app i
  halfBraiding x := compBraiding z z' x
  natural {i j x y} f := by
    have h := LegsComm.sqVPaste (σ := D.swapRight (z.app i) f) (σ₂ := D.swapLeft (z.app j) f)
      (τ := D.swapRight (z'.app i) f) (τ₂ := D.swapLeft (z'.app j) f) (z.natural f) (z'.natural f)
    refine legsComm_of_cell (n₁ := D.swapRight (z.app i ≫ z'.app i) f)
      (m₁ := D.swapLeft (z.app j ≫ z'.app j) f) h rfl rfl ?_ ?_ ?_ ?_
    · simp [sqVPaste, cross_comp_left]
    · simp [sqVPaste, crossInv_comp_right]
    · simp [cell_compBraiding]
    · simp [cell_compBraiding]
  tensor x y := by
    apply eq_of_cell
    have h := vcomp_exchange (A := rightCell D y (cell (z.halfBraiding x).hom))
      (A' := leftCell D x (cell (z.halfBraiding y).hom))
      (E := rightCell D y (cell (z'.halfBraiding x).hom))
      (E' := leftCell D x (cell (z'.halfBraiding y).hom))
      (by simp [leftArr_rightArr]) (by simp [leftArr_rightArr]) rfl
    simpa [compBraiding, cell_halfBraiding_tensor, LinearTwoFun.map_whiskerLeft,
      LinearTwoFun.map_whiskerRight, Functor.map_comp, eqToHom_map, leftArr_rightArr] using h

/-- The actions of an identity agree. -/
theorem actRight_id (x : D.hom i j) :
    (D.actRight x).obj (𝟙 (D.unit i)) = (D.actLeft x).obj (𝟙 (D.unit j)) :=
  eq_of_arr (by simp [D.unit_tensor, D.tensor_unit])

variable (D) in
/-- The identity central endomorphism. -/
def unit : D.CentralEnd where
  app i := 𝟙 (D.unit i)
  halfBraiding x := eqToIso (actRight_id x)
  natural f := by
    apply eq_of_cell
    simp
  tensor x y := by
    apply eq_of_cell
    simp [D.unit_tensor]

/-- A 2-morphism of the second factor, as a morphism of composites. -/
def whiskerLeft (z : D.CentralEnd) {z' z'' : D.CentralEnd} (f : z' ⟶ z'') :
    comp z z' ⟶ comp z z'' where
  app i := z.app i ◁ f.app i
  comm {i j} x := by
    simp only [comp, compBraiding, Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, actRight_map_whiskerLeft, actLeft_map_whiskerLeft, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, f.comm, whiskerLeft_comp_assoc]

/-- A 2-morphism of the first factor, as a morphism of composites. -/
def whiskerRight {z z' : D.CentralEnd} (f : z ⟶ z') (z'' : D.CentralEnd) :
    comp z z'' ⟶ comp z' z'' where
  app i := f.app i ▷ z''.app i
  comm {i j} x := by
    simp only [comp, compBraiding, Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, actRight_map_whiskerRight, actLeft_map_whiskerRight, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← comp_whiskerRight_assoc, f.comm, comp_whiskerRight_assoc, whisker_exchange_assoc]

/-- Morphisms of central endomorphisms with the same components are equal. -/
theorem hom_ext {z z' : D.CentralEnd} {f g : z ⟶ z'} (h : ∀ i, f.app i = g.app i) : f = g :=
  LinearGrayCat.CentralEnd.Hom.ext (funext h)

/-- Isomorphisms that commute with the half-braidings. -/
@[simps]
def isoMk {z z' : D.CentralEnd} (e : ∀ i, z.app i ≅ z'.app i)
    (he : ∀ {i j : ι} (x : D.hom i j), (D.actRight x).map (e i).hom ≫ (z'.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map (e j).hom) : z ≅ z' where
  hom := { app := fun i => (e i).hom, comm := he }
  inv :=
    { app := fun i => (e i).inv
      comm := fun {i j} x => by
        have h := ((D.actRight x).mapIso (e i)).inv_comp_eq.2 (he x).symm
        exact (Iso.eq_comp_inv ((D.actLeft x).mapIso (e j))).2 ((Category.assoc _ _ _).trans h) }
  hom_inv_id := hom_ext fun i => (e i).hom_inv_id
  inv_hom_id := hom_ext fun i => (e i).inv_hom_id

/-- The associator. -/
def associator (z z' z'' : D.CentralEnd) : comp (comp z z') z'' ≅ comp z (comp z' z'') :=
  isoMk (fun i => α_ (z.app i) (z'.app i) (z''.app i)) fun {i j} x => by
    apply eq_of_cell
    simp [comp, compBraiding, rightArr_hcomp, leftArr_hcomp, Strict.associator_eqToIso,
      eqToHom_map]
    rw [rwhisker_hcomp (D.unit_tensor x).symm rfl, lwhisker_hcomp rfl (D.tensor_unit x)]

/-- The left unitor. -/
def leftUnitor (z : D.CentralEnd) : comp (unit D) z ≅ z :=
  isoMk (fun i => λ_ (z.app i)) fun {i j} x => by
    apply eq_of_cell
    simp [comp, compBraiding, unit, Strict.leftUnitor_eqToIso, eqToHom_map]

/-- The right unitor. -/
def rightUnitor (z : D.CentralEnd) : comp z (unit D) ≅ z :=
  isoMk (fun i => ρ_ (z.app i)) fun {i j} x => by
    apply eq_of_cell
    simp [comp, compBraiding, unit, Strict.rightUnitor_eqToIso, eqToHom_map]

instance : MonoidalCategory D.CentralEnd where
  tensorObj := comp
  whiskerLeft z _ _ f := whiskerLeft z f
  whiskerRight f z := whiskerRight f z
  tensorUnit := unit D
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  id_tensorHom_id z z' := hom_ext fun i => MonoidalCategory.id_tensorHom_id (z.app i) (z'.app i)
  tensorHom_comp_tensorHom f g f' g' := hom_ext fun i =>
    MonoidalCategory.tensorHom_comp_tensorHom (f.app i) (g.app i) (f'.app i) (g'.app i)
  whiskerLeft_id z z' := hom_ext fun i => MonoidalCategory.whiskerLeft_id (z.app i) (z'.app i)
  id_whiskerRight z z' := hom_ext fun i =>
    MonoidalCategory.id_whiskerRight (z.app i) (z'.app i)
  associator_naturality f g h := hom_ext fun i =>
    MonoidalCategory.associator_naturality (f.app i) (g.app i) (h.app i)
  leftUnitor_naturality f := hom_ext fun i => MonoidalCategory.leftUnitor_naturality (f.app i)
  rightUnitor_naturality f := hom_ext fun i => MonoidalCategory.rightUnitor_naturality (f.app i)
  pentagon _ _ _ _ := hom_ext fun _ => MonoidalCategory.pentagon _ _ _ _
  triangle _ _ := hom_ext fun _ => MonoidalCategory.triangle _ _

/-- The braiding of endomorphisms of a unit, without its ends. -/
theorem cell_braiding_hom {i : ι} (z z' : D.EndUnit i) :
    cell (f := z ≫ z') (g := z' ≫ z) (β_ z z').hom = crossInv D (arr z') (arr z) := by
  refine cell_eq_of_heq ?_ ?_ ((D.grayMonoid i).endUnitBraiding_inv z' z)
  · simp
  · simp

/-- The inverse braiding of endomorphisms of a unit, without its ends. -/
theorem cell_braiding_inv {i : ι} (z z' : D.EndUnit i) :
    cell (f := z' ≫ z) (g := z ≫ z') (β_ z z').inv = cross D (arr z') (arr z) := by
  refine cell_eq_of_heq ?_ ?_ ((D.grayMonoid i).endUnitBraiding_hom z' z)
  · simp
  · simp

/-- The values of a central endomorphism braid by either interchange. -/
theorem crossInv_app (z : D.CentralEnd) {i : ι} (f : D.EndUnit i) :
    crossInv D (arr f) (arr (z.app i)) = cross D (arr (z.app i)) (arr f) := by
  rw [← cell_braiding_hom, ← cell_braiding_inv]
  exact congrArg cell ((Iso.comp_hom_eq_id _).1 (z.mugerCenter_app i f trivial))

/-- The braidings of the values of two central endomorphisms commute with the half-braidings. -/
theorem braiding_comm (z z' : D.CentralEnd) {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (β_ (z.app i) (z'.app i)).hom ≫ (compBraiding z' z x).hom =
      (compBraiding z z' x).hom ≫ (D.actLeft x).map (β_ (z.app j) (z'.app j)).hom := by
  have h₁ := (swapLeft_laws D (z'.app j)).1 (z.halfBraiding x).hom
  have h₂ := z'.natural ((D.actRight x).obj (z.app i))
  have h : (D.swapRight (z'.app i) ((D.actRight x).obj (z.app i))).inv ≫
      (z'.halfBraiding x).hom ▷ _ ≫ _ ◁ (z.halfBraiding x).hom =
        ((z.halfBraiding x).hom ▷ _ ≫ _ ◁ (z'.halfBraiding x).hom) ≫
          (D.swapLeft (z'.app j) ((D.actLeft x).obj (z.app j))).inv := by
    rw [← whisker_exchange (z.halfBraiding x).hom, Category.assoc, Iso.inv_comp_eq,
      ← reassoc_of% h₂]
    rw [← cancel_mono (D.swapLeft (z'.app j) ((D.actLeft x).obj (z.app j))).hom]
    unfold SquareComm at h₁
    simp [h₁]
  apply eq_of_cell
  have h' := congrArg cell h
  simp at h'
  simp [compBraiding, cell_braiding_hom, h', crossInv_app z (z'.app j)]

/-- The braiding of two central endomorphisms. -/
def braiding (z z' : D.CentralEnd) : comp z z' ≅ comp z' z :=
  isoMk (fun i => β_ (z.app i) (z'.app i)) (braiding_comm z z')

instance : BraidedCategory D.CentralEnd where
  braiding := braiding
  braiding_naturality_right z _ _ f := hom_ext fun i =>
    BraidedCategory.braiding_naturality_right (z.app i) (f.app i)
  braiding_naturality_left f z := hom_ext fun i =>
    BraidedCategory.braiding_naturality_left (f.app i) (z.app i)
  hexagon_forward z z' z'' := hom_ext fun i =>
    BraidedCategory.hexagon_forward (z.app i) (z'.app i) (z''.app i)
  hexagon_reverse z z' z'' := hom_ext fun i =>
    BraidedCategory.hexagon_reverse (z.app i) (z'.app i) (z''.app i)

instance : SymmetricCategory D.CentralEnd where
  symmetry z z' := hom_ext fun i => z.mugerCenter_app i (z'.app i) trivial

/-! ### Linear combinations -/

instance (x : D.hom i j) : (D.actRight x).Additive :=
  have := ((D.right x).linear (D.unit i) (D.unit i)).1
  inferInstanceAs (_ ⋙ castEnd _).Additive

instance (x : D.hom i j) : (D.actLeft x).Additive :=
  have := ((D.left x).linear (D.unit j) (D.unit j)).1
  inferInstanceAs (_ ⋙ castEnd _).Additive

instance (x : D.hom i j) : (D.actRight x).Linear k :=
  have := ((D.right x).linear (D.unit i) (D.unit i)).1
  have := ((D.right x).linear (D.unit i) (D.unit i)).2
  inferInstanceAs ((_ ⋙ castEnd _).Linear k)

instance (x : D.hom i j) : (D.actLeft x).Linear k :=
  have := ((D.left x).linear (D.unit j) (D.unit j)).1
  have := ((D.left x).linear (D.unit j) (D.unit j)).2
  inferInstanceAs ((_ ⋙ castEnd _).Linear k)

variable (z z' : D.CentralEnd)

variable (k) in
/-- The families of 2-morphisms that commute with the half-braidings, as a space. -/
def homSubmodule : Submodule k (∀ i, z.app i ⟶ z'.app i) where
  carrier := {f | ∀ (i j : ι) (x : D.hom i j), (D.actRight x).map (f i) ≫ (z'.halfBraiding x).hom =
    (z.halfBraiding x).hom ≫ (D.actLeft x).map (f j)}
  zero_mem' _ _ _ := by simp
  add_mem' hf hg i j x := by simp [Functor.map_add, hf i j x, hg i j x]
  smul_mem' r f hf i j x := by simp [Functor.map_smul, hf i j x]

/-- The 2-morphisms that commute with the half-braidings are the morphisms. -/
def homEquiv : (z ⟶ z') ≃ homSubmodule k z z' where
  toFun f := ⟨f.app, fun _ _ x => f.comm x⟩
  invFun f := { app := f.1, comm := f.2 _ _ }
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (z ⟶ z') := (homEquiv z z').addCommGroup

instance : Module k (z ⟶ z') := (homEquiv z z').module k

instance : Preadditive D.CentralEnd where
  add_comp _ _ _ _ _ _ := hom_ext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ => Preadditive.comp_add _ _ _ _ _ _

instance : Linear k D.CentralEnd where
  smul_comp _ _ _ _ _ _ := hom_ext fun _ => Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := hom_ext fun _ => Linear.comp_smul _ _ _ _ _ _

instance : MonoidalPreadditive D.CentralEnd where
  whiskerLeft_zero {z} _ _ := hom_ext fun i => MonoidalPreadditive.whiskerLeft_zero (X := z.app i)
  zero_whiskerRight {z} _ _ := hom_ext fun i => MonoidalPreadditive.zero_whiskerRight (X := z.app i)
  whiskerLeft_add f g := hom_ext fun i => MonoidalPreadditive.whiskerLeft_add (f.app i) (g.app i)
  add_whiskerRight f g := hom_ext fun i => MonoidalPreadditive.add_whiskerRight (f.app i) (g.app i)

instance : MonoidalLinear k D.CentralEnd where
  whiskerLeft_smul z _ _ r f := hom_ext fun i =>
    MonoidalLinear.whiskerLeft_smul (z.app i) r (f.app i)
  smul_whiskerRight r _ _ f z := hom_ext fun i =>
    MonoidalLinear.smul_whiskerRight r (f.app i) (z.app i)

instance (i : ι) : (LinearGrayCat.CentralEnd.eval (D := D) i).Additive where

instance (i : ι) : (LinearGrayCat.CentralEnd.eval (D := D) i).Linear k where

instance (i : ι) : (LinearGrayCat.CentralEnd.eval (D := D) i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun z z' z'' => by
        change 𝟙 (z.app i ≫ z'.app i) ▷ z''.app i ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
          (α_ _ _ _).hom ≫ z.app i ◁ 𝟙 (z'.app i ≫ z''.app i) ≫ 𝟙 _
        simp
      left_unitality := fun z => by
        change (λ_ (z.app i)).hom = 𝟙 (𝟙 _) ▷ z.app i ≫ 𝟙 _ ≫ (λ_ _).hom
        simp
      right_unitality := fun z => by
        change (ρ_ (z.app i)).hom = z.app i ◁ 𝟙 (𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).hom
        simp }

instance (i : ι) : (LinearGrayCat.CentralEnd.eval (D := D) i).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end CentralEnd

end FurtherProofs.MultifusionClassification
