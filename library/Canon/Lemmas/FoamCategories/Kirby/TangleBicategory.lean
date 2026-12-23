/-
The bicategory of complexes of tangles up to homotopy.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackComplexPentagon
import Canon.Lemmas.FoamCategories.Kirby.WhiskerBijective
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The bicategory of complexes of tangles

Numbers of points, complexes of tangles between them and homotopy classes of chain maps form a
bicategory under stacking.  Given the pentagon, the units are adjusted so that the triangle holds:
each is the one map that, stacked with straight strands, is the associator followed by the unit of
straight strands.

## Main definitions

* `FoamCat.TangleBicat`: the bicategory.
* `FoamCat.stackClass`: two classes of chain maps stacked.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c d : ℕ}

/-- Homotopy classes of chain maps as the morphisms of complexes of tangles. -/
@[instance_reducible]
def tangleKomCategory (n : ℕ) : Category.{0} (TangleKom k n) where
  Hom X Y := toHtpy.obj X.1 ⟶ toHtpy.obj Y.1
  id X := 𝟙 (toHtpy.obj X.1)
  comp f g := f ≫ g

/-- The identity class is the class of the identity. -/
theorem classId_eq {n : ℕ} (X : TangleKom k n) : 𝟙 (toHtpy.obj X.1) = toHtpy.map (𝟙 X.1) :=
  (toHtpy.map_id X.1).symm

/-- Two classes of chain maps stacked. -/
def stackClass {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : toHtpy.obj X.1 ⟶ toHtpy.obj X'.1) (g : toHtpy.obj Y.1 ⟶ toHtpy.obj Y'.1) :
    toHtpy.obj (X.stack Y).1 ⟶ toHtpy.obj (X'.stack Y').1 :=
  toHtpy.map (stackHom (toHtpy.preimage f) (toHtpy.preimage g))

/-- The stack of the classes of two chain maps is the class of their stack. -/
@[simp]
theorem stackClass_map {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) :
    stackClass (toHtpy.map f) (toHtpy.map g) = toHtpy.map (stackHom f g) :=
  map_stackHom_congr (toHtpy.map_preimage _) (toHtpy.map_preimage _)

/-- Identities stack to the identity. -/
@[simp]
theorem stackClass_id (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    stackClass (𝟙 (toHtpy.obj X.1)) (𝟙 (toHtpy.obj Y.1)) = 𝟙 (toHtpy.obj (X.stack Y).1) := by
  rw [classId_eq, classId_eq, stackClass_map, stackHom_id, ← classId_eq]

/-- Stacks of classes compose factor by factor. -/
@[reassoc]
theorem stackClass_comp {X X' X'' : TangleKom k (b + c)} {Y Y' Y'' : TangleKom k (a + b)}
    (f : toHtpy.obj X.1 ⟶ toHtpy.obj X'.1) (f' : toHtpy.obj X'.1 ⟶ toHtpy.obj X''.1)
    (g : toHtpy.obj Y.1 ⟶ toHtpy.obj Y'.1) (g' : toHtpy.obj Y'.1 ⟶ toHtpy.obj Y''.1) :
    stackClass f g ≫ stackClass f' g' = stackClass (f ≫ f') (g ≫ g') := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  obtain ⟨f', rfl⟩ := toHtpy.map_surjective f'
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  obtain ⟨g', rfl⟩ := toHtpy.map_surjective g'
  simp only [stackClass_map, ← Functor.map_comp, stackHom_comp]

/-- Isomorphic factors give isomorphic stacks. -/
def stackClassIso {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (e : toHtpy.obj X.1 ≅ toHtpy.obj X'.1) (e' : toHtpy.obj Y.1 ≅ toHtpy.obj Y'.1) :
    toHtpy.obj (X.stack Y).1 ≅ toHtpy.obj (X'.stack Y').1 where
  hom := stackClass e.hom e'.hom
  inv := stackClass e.inv e'.inv
  hom_inv_id := by rw [stackClass_comp, e.hom_inv_id, e'.hom_inv_id, stackClass_id]
  inv_hom_id := by rw [stackClass_comp, e.inv_hom_id, e'.inv_hom_id, stackClass_id]

/-- The associativity of stacking, up to homotopy. -/
def stackClassAssoc (X : TangleKom k (c + d)) (Y : TangleKom k (b + c)) (Z : TangleKom k (a + b)) :
    toHtpy.obj (X.stack (Y.stack Z)).1 ≅ toHtpy.obj ((X.stack Y).stack Z).1 :=
  toHtpy.mapIso (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2)

/-- The associativity is natural. -/
@[reassoc]
theorem stackClassAssoc_naturality {X X' : TangleKom k (c + d)} {Y Y' : TangleKom k (b + c)}
    {Z Z' : TangleKom k (a + b)} (f : toHtpy.obj X.1 ⟶ toHtpy.obj X'.1)
    (g : toHtpy.obj Y.1 ⟶ toHtpy.obj Y'.1) (h : toHtpy.obj Z.1 ⟶ toHtpy.obj Z'.1) :
    (stackClassAssoc X Y Z).hom ≫ stackClass (X := X.stack Y) (stackClass f g) h =
      stackClass (Y := Y.stack Z) f (stackClass g h) ≫ (stackClassAssoc X' Y' Z').hom := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  obtain ⟨h, rfl⟩ := toHtpy.map_surjective h
  simp only [stackClass_map, stackClassAssoc]
  exact congrArg _ (stackComplexAssocIso_naturality f g h)

/-- The pentagon, up to homotopy. -/
theorem stackClassAssoc_pentagon {e : ℕ} (X : TangleKom k (d + e)) (Y : TangleKom k (c + d))
    (Z : TangleKom k (b + c)) (W : TangleKom k (a + b)) :
    (stackClassAssoc X Y (Z.stack W)).hom ≫ (stackClassAssoc (X.stack Y) Z W).hom =
      stackClass (Y := Y.stack (Z.stack W)) (𝟙 (toHtpy.obj X.1)) (stackClassAssoc Y Z W).hom ≫
        (stackClassAssoc X (Y.stack Z) W).hom ≫
        stackClass (X := X.stack (Y.stack Z)) (stackClassAssoc X Y Z).hom (𝟙 (toHtpy.obj W.1)) := by
  have h := congrArg toHtpy.map (stackComplexAssocIso_pentagon X Y Z W)
  rw [classId_eq, classId_eq]
  exact (toHtpy.map_comp _ _).symm.trans (h.trans ((toHtpy.map_comp _ _).trans
    (congrArg₂ (· ≫ ·) (stackClass_map _ _).symm ((toHtpy.map_comp _ _).trans
      (congrArg (_ ≫ ·) (stackClass_map _ _).symm)))))

/-! ### Units -/

/-- Straight strands above change nothing, up to homotopy. -/
def straightAboveIso (Y : TangleKom k (a + b)) :
    toHtpy.obj ((straightKom k b).stack Y).1 ≅ toHtpy.obj Y.1 :=
  toHtpy.mapIso (stackUnitAboveIso Y)

/-- Straight strands above change nothing, naturally. -/
theorem straightAboveIso_naturality {Y Y' : TangleKom k (a + b)}
    (g : toHtpy.obj Y.1 ⟶ toHtpy.obj Y'.1) :
    (straightAboveIso Y).hom ≫ g =
      stackClass (𝟙 (toHtpy.obj (straightKom k b).1)) g ≫ (straightAboveIso Y').hom := by
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  simp only [straightAboveIso, Functor.mapIso_hom, classId_eq, stackClass_map,
    ← Functor.map_comp, stackUnitAboveIso_naturality]

/-- Straight strands below change nothing, up to homotopy. -/
def straightBelowIso (X : TangleKom k (b + c)) :
    toHtpy.obj (X.stack (straightKom k b)).1 ≅ toHtpy.obj X.1 :=
  toHtpy.mapIso (stackUnitBelowIso X)

/-- Straight strands below change nothing, naturally. -/
theorem straightBelowIso_naturality {X X' : TangleKom k (b + c)}
    (f : toHtpy.obj X.1 ⟶ toHtpy.obj X'.1) :
    (straightBelowIso X).hom ≫ f =
      stackClass f (𝟙 (toHtpy.obj (straightKom k b).1)) ≫ (straightBelowIso X').hom := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  simp only [straightBelowIso, Functor.mapIso_hom, classId_eq, stackClass_map,
    ← Functor.map_comp, stackUnitBelowIso_naturality]

/-- The unit above that fits the associator. -/
def unitAbove (Y : TangleKom k (a + b)) :
    toHtpy.obj ((straightKom k b).stack Y).1 ≅ toHtpy.obj Y.1 :=
  (straightAboveIso ((straightKom k b).stack Y)).symm ≪≫
    stackClassAssoc (straightKom k b) (straightKom k b) Y ≪≫
    stackClassIso (X := (straightKom k b).stack (straightKom k b))
      (straightAboveIso (straightKom k b)) (Iso.refl _) ≪≫
    straightAboveIso Y

/-- The unit below that fits the associator. -/
def unitBelow (X : TangleKom k (b + c)) :
    toHtpy.obj (X.stack (straightKom k b)).1 ≅ toHtpy.obj X.1 :=
  (straightBelowIso (X.stack (straightKom k b))).symm ≪≫
    (stackClassAssoc X (straightKom k b) (straightKom k b)).symm ≪≫
    stackClassIso (Y := (straightKom k b).stack (straightKom k b)) (Iso.refl _)
      (straightAboveIso (straightKom k b)) ≪≫
    straightBelowIso X

/-- Stacked below straight strands, the unit above is the associator and the unit of straight
strands. -/
theorem stackClass_unitAbove (Y : TangleKom k (a + b)) :
    stackClass (Y := (straightKom k b).stack Y) (𝟙 (toHtpy.obj (straightKom k b).1))
        (unitAbove Y).hom =
      (stackClassAssoc (straightKom k b) (straightKom k b) Y).hom ≫
        stackClass (X := (straightKom k b).stack (straightKom k b))
          (straightAboveIso (straightKom k b)).hom (𝟙 (toHtpy.obj Y.1)) := by
  rw [← cancel_mono (straightAboveIso Y).hom, ← straightAboveIso_naturality]
  simp [unitAbove, stackClassIso]

/-- Stacked above straight strands, the unit below is the associator and the unit of straight
strands. -/
theorem stackClass_unitBelow (X : TangleKom k (b + c)) :
    stackClass (X := X.stack (straightKom k b)) (unitBelow X).hom
        (𝟙 (toHtpy.obj (straightKom k b).1)) =
      (stackClassAssoc X (straightKom k b) (straightKom k b)).inv ≫
        stackClass (Y := (straightKom k b).stack (straightKom k b)) (𝟙 (toHtpy.obj X.1))
          (straightAboveIso (straightKom k b)).hom := by
  rw [← cancel_mono (straightBelowIso X).hom, ← straightBelowIso_naturality]
  simp [unitBelow, stackClassIso]

/-- The unit above is natural. -/
theorem unitAbove_naturality {Y Y' : TangleKom k (a + b)}
    (g : toHtpy.obj Y.1 ⟶ toHtpy.obj Y'.1) :
    stackClass (𝟙 (toHtpy.obj (straightKom k b).1)) g ≫ (unitAbove Y').hom =
      (unitAbove Y).hom ≫ g := by
  simp only [unitAbove, Iso.trans_hom, Iso.symm_hom, stackClassIso, Iso.refl_hom, Category.assoc,
    straightAboveIso_naturality g]
  rw [← cancel_epi (straightAboveIso ((straightKom k b).stack Y)).hom]
  simp only [← Category.assoc]
  rw [straightAboveIso_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← stackClassAssoc_naturality_assoc, stackClass_id, stackClass_comp_assoc,
    stackClass_comp_assoc, Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

/-- The unit below is natural. -/
theorem unitBelow_naturality {X X' : TangleKom k (b + c)}
    (f : toHtpy.obj X.1 ⟶ toHtpy.obj X'.1) :
    stackClass f (𝟙 (toHtpy.obj (straightKom k b).1)) ≫ (unitBelow X').hom =
      (unitBelow X).hom ≫ f := by
  simp only [unitBelow, Iso.trans_hom, Iso.symm_hom, stackClassIso, Iso.refl_hom, Category.assoc,
    straightBelowIso_naturality f]
  rw [← cancel_epi (straightBelowIso (X.stack (straightKom k b))).hom]
  simp only [← Category.assoc]
  rw [straightBelowIso_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_epi (stackClassAssoc X (straightKom k b) (straightKom k b)).hom,
    stackClassAssoc_naturality_assoc, stackClass_id, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    stackClass_comp_assoc, stackClass_comp_assoc, Category.comp_id, Category.id_comp,
    Category.comp_id, Category.id_comp]

/-- The triangle at a stack of straight strands on a complex, from the pentagon. -/
theorem stackClassAssoc_triangle_straight (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    (stackClassAssoc X (straightKom k b) ((straightKom k b).stack Y)).hom ≫
        stackClass (X := X.stack (straightKom k b)) (unitBelow X).hom
          (𝟙 (toHtpy.obj ((straightKom k b).stack Y).1)) =
      stackClass (Y := (straightKom k b).stack ((straightKom k b).stack Y)) (𝟙 (toHtpy.obj X.1))
        (unitAbove ((straightKom k b).stack Y)).hom := by
  let I := straightKom k b
  have hI : (unitAbove (I.stack Y)).hom =
      stackClass (Y := I.stack Y) (𝟙 (toHtpy.obj I.1)) (unitAbove Y).hom := by
    rw [← cancel_mono (unitAbove Y).hom, unitAbove_naturality]
  have h₁ : stackClass (X := X.stack (I.stack I)) (stackClassAssoc X I I).hom
        (𝟙 (toHtpy.obj Y.1)) ≫
      stackClass (X := (X.stack I).stack I) (stackClass (X := X.stack I) (unitBelow X).hom
        (𝟙 (toHtpy.obj I.1))) (𝟙 (toHtpy.obj Y.1)) =
      stackClass (X := X.stack (I.stack I))
        (stackClass (Y := I.stack I) (𝟙 (toHtpy.obj X.1)) (straightAboveIso I).hom)
        (𝟙 (toHtpy.obj Y.1)) := by
    rw [stackClass_comp, Category.comp_id, stackClass_unitBelow, Iso.hom_inv_id_assoc]
  have h₂ := congrArg (· ≫ stackClass (X := (X.stack I).stack I)
    (stackClass (X := X.stack I) (unitBelow X).hom (𝟙 (toHtpy.obj I.1))) (𝟙 (toHtpy.obj Y.1)))
    (stackClassAssoc_pentagon X I I Y)
  simp only [Category.assoc] at h₂
  rw [h₁, stackClassAssoc_naturality, stackClassAssoc_naturality, stackClass_id,
    stackClass_comp_assoc, Category.id_comp, ← stackClass_unitAbove, ← hI] at h₂
  rw [← cancel_mono (stackClassAssoc X I Y).hom, Category.assoc]
  exact h₂

/-- **The triangle of stacking.** -/
theorem stackClassAssoc_triangle (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    (stackClassAssoc X (straightKom k b) Y).hom ≫
        stackClass (X := X.stack (straightKom k b)) (unitBelow X).hom (𝟙 (toHtpy.obj Y.1)) =
      stackClass (Y := (straightKom k b).stack Y) (𝟙 (toHtpy.obj X.1)) (unitAbove Y).hom := by
  let I := straightKom k b
  rw [← cancel_epi (stackClassIso (X := X) (Y := I.stack (I.stack Y)) (Y' := I.stack Y)
    (Iso.refl _) (stackClassIso (Y := I.stack Y) (Iso.refl _) (unitAbove Y))).hom]
  simp only [stackClassIso, Iso.refl_hom]
  rw [← stackClassAssoc_naturality_assoc, stackClass_id, stackClass_comp, Category.id_comp,
    Category.comp_id, ← Category.comp_id (unitBelow X).hom,
    ← Category.id_comp (unitAbove Y).hom, ← stackClass_comp, ← Category.assoc,
    stackClassAssoc_triangle_straight, stackClass_comp, stackClass_comp]
  simp only [Category.id_comp]
  rw [unitAbove_naturality]

/-! ### The bicategory -/

/-- An isomorphism of classes as one in the category of complexes of tangles. -/
def tangleKomIso {n : ℕ} {X Y : TangleKom k n} (e : toHtpy.obj X.1 ≅ toHtpy.obj Y.1) :
    @Iso (TangleKom k n) (tangleKomCategory n) X Y :=
  @Iso.mk (TangleKom k n) (tangleKomCategory n) X Y e.hom e.inv e.hom_inv_id e.inv_hom_id

/-- Numbers of points, the objects of the bicategory of complexes of tangles. -/
@[ext]
structure TangleBicat (k : Type) where
  /-- The number of points. -/
  points : ℕ

/-- **The bicategory of complexes of tangles up to homotopy**: a composite stacks the second
complex on the first. -/
instance TangleBicat.bicategory : Bicategory.{0, 1} (TangleBicat k) where
  Hom a b := TangleKom k (a.points + b.points)
  id a := straightKom k a.points
  comp f g := g.stack f
  homCategory a b := tangleKomCategory (a.points + b.points)
  whiskerLeft {_ _ _} f {_ _} η := stackClass η (𝟙 (toHtpy.obj f.1))
  whiskerRight {_ _ _} {_ _} η h := stackClass (𝟙 (toHtpy.obj h.1)) η
  associator f g h := tangleKomIso (stackClassAssoc h g f)
  leftUnitor f := tangleKomIso (unitBelow f)
  rightUnitor f := tangleKomIso (unitAbove f)
  whiskerLeft_id _ _ := stackClass_id _ _
  whiskerLeft_comp {_ _ _} f {_ _ _} η θ :=
    ((congrArg (stackClass (η ≫ θ)) (Category.comp_id _).symm)).trans (stackClass_comp _ _ _ _).symm
  id_whiskerLeft η :=
    ((Iso.eq_comp_inv _).2 (unitBelow_naturality η)).trans (Category.assoc _ _ _)
  comp_whiskerLeft {_ _ _ _} f g {_ _} η := by
    change stackClass η (𝟙 _) =
      (stackClassAssoc _ g f).hom ≫ _ ≫ (stackClassAssoc _ g f).inv
    rw [← stackClass_id, ← Category.assoc, Iso.eq_comp_inv]
    exact (stackClassAssoc_naturality _ _ _).symm
  id_whiskerRight _ _ := stackClass_id _ _
  comp_whiskerRight η θ i :=
    ((congrArg (fun u => stackClass u (η ≫ θ)) (Category.comp_id _).symm)).trans
      (stackClass_comp _ _ _ _).symm
  whiskerRight_id η :=
    ((Iso.eq_comp_inv _).2 (unitAbove_naturality η)).trans (Category.assoc _ _ _)
  whiskerRight_comp η g h := by
    change stackClass (𝟙 _) η =
      (stackClassAssoc h g _).inv ≫ _ ≫ (stackClassAssoc h g _).hom
    rw [← stackClass_id, Iso.eq_inv_comp]
    exact stackClassAssoc_naturality _ _ _
  whisker_assoc {_ _ _ _} f {_ _} η h := by
    change stackClass _ _ = (stackClassAssoc h _ f).hom ≫ _ ≫ (stackClassAssoc h _ f).inv
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (stackClassAssoc_naturality _ _ _).symm
  whisker_exchange η θ :=
    (stackClass_comp _ _ _ _).trans (((congrArg₂ stackClass
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
        (stackClass_comp _ _ _ _).symm)
  pentagon f g h i := (stackClassAssoc_pentagon i h g f).symm
  triangle f g := stackClassAssoc_triangle g f

end FoamCat

end
