import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Push

/-!
# Linear Gray categories with labelled objects

When the objects of a linear Gray category carry labels that can be tensored, the labelled objects
form another one with the same 1-morphisms and 2-morphisms.  Forgetting the labels is a strict
functor.  It is an equivalence when every object has a label, with a section on the endomorphisms
of a unit.

## Main definitions

* `FurtherNotions.PathGray.Labels C`: labels of the objects of `C` that can be tensored.
* `FurtherNotions.PathGray.labelled C L`: the linear Gray category of labelled objects.
* `FurtherNotions.PathGray.forget C L`: forgetting the labels.
* `FurtherNotions.PathGray.endSection C L i`: the section on the endomorphisms of a unit.

## Main results

* `FurtherNotions.PathGray.isEquivalence_forget`: forgetting labels is an equivalence when every object
  has a label.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

variable {k : Type w} [Field k] {ι : Type}

/-- Labels of the objects of a linear Gray category that can be tensored. -/
structure Labels (C : LinearGrayCat.{w, u} k ι) where
  /-- The labels of an object. -/
  label {i j : ι} : C.hom i j → Type u
  /-- The label of a unit. -/
  unit (i : ι) : label (C.unit i)
  /-- The tensor product of labels. -/
  tensor {i j l : ι} {x : C.hom i j} {y : C.hom j l} : label x → label y → label (C.tensor x y)
  /-- It is associative. -/
  tensor_assoc {i j l m : ι} {x : C.hom i j} {y : C.hom j l} {z : C.hom l m} (a : label x)
    (b : label y) (c : label z) : HEq (tensor (tensor a b) c) (tensor a (tensor b c))
  /-- The label of the unit is a left unit. -/
  unit_tensor {i j : ι} {x : C.hom i j} (a : label x) : HEq (tensor (unit i) a) a
  /-- The label of the unit is a right unit. -/
  tensor_unit {i j : ι} {x : C.hom i j} (a : label x) : HEq (tensor a (unit j)) a

section TwoCat

variable (B : LinearTwoCat.{w, u} k) (L : B → Type u)

instance labelledBicategory : Bicategory.{u, u} (Σ x : B, L x) where
  Hom x y := x.1 ⟶ y.1
  id x := 𝟙 x.1
  comp f g := f ≫ g
  homCategory x y := inferInstanceAs (Category (x.1 ⟶ y.1))
  whiskerLeft f _ _ η := f ◁ η
  whiskerRight η h := η ▷ h
  associator f g h := α_ f g h
  leftUnitor f := λ_ f
  rightUnitor f := ρ_ f
  whiskerLeft_id f g := whiskerLeft_id f g
  whiskerLeft_comp f _ _ _ η θ := whiskerLeft_comp f η θ
  id_whiskerLeft η := id_whiskerLeft η
  comp_whiskerLeft f g _ _ η := comp_whiskerLeft f g η
  id_whiskerRight f g := id_whiskerRight f g
  comp_whiskerRight η θ i := comp_whiskerRight η θ i
  whiskerRight_id η := whiskerRight_id η
  whiskerRight_comp η g h := whiskerRight_comp η g h
  whisker_assoc f _ _ η h := whisker_assoc f η h
  whisker_exchange η θ := whisker_exchange η θ
  pentagon f g h i := pentagon f g h i
  triangle f g := triangle f g

instance : Bicategory.Strict (Σ x : B, L x) where
  id_comp f := Strict.id_comp (B := B) f
  comp_id f := Strict.comp_id (B := B) f
  assoc f g h := Strict.assoc (B := B) f g h
  leftUnitor_eqToIso f := Strict.leftUnitor_eqToIso (B := B) f
  rightUnitor_eqToIso f := Strict.rightUnitor_eqToIso (B := B) f
  associator_eqToIso f g h := Strict.associator_eqToIso (B := B) f g h

instance labelledPreadditive (x y : Σ x : B, L x) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (x.1 ⟶ y.1))

instance labelledLinear (x y : Σ x : B, L x) : Linear k (x ⟶ y) :=
  inferInstanceAs (Linear k (x.1 ⟶ y.1))

/-- The linear 2-category `B` with labelled objects. -/
abbrev labelledTwoCat : LinearTwoCat.{w, u} k where
  Obj := Σ x : B, L x
  locallyLinear :=
    { homFinite := fun x y => LocallyLinear.homFinite (k := k) x.1 y.1
      whiskerLeft_add := fun {a b c} f _ _ η θ =>
        LocallyLinear.whiskerLeft_add (k := k) (x := a.1) (y := b.1) (z := c.1) f η θ
      whiskerLeft_smul := fun {a b c} f _ _ r η =>
        LocallyLinear.whiskerLeft_smul (k := k) (x := a.1) (y := b.1) (z := c.1) f r η
      add_whiskerRight := fun {a b c _ _} η θ h =>
        LocallyLinear.add_whiskerRight (k := k) (x := a.1) (y := b.1) (z := c.1) η θ h
      smul_whiskerRight := fun {a b c _ _} r η h =>
        LocallyLinear.smul_whiskerRight (k := k) (x := a.1) (y := b.1) (z := c.1) r η h }

end TwoCat

variable (C : LinearGrayCat.{w, u} k ι) (L : Labels C)

/-- The linear Gray category `C` with labelled objects. -/
def labelled : LinearGrayCat.{w, u} k ι where
  hom i j := labelledTwoCat (C.hom i j) L.label
  unit i := ⟨C.unit i, L.unit i⟩
  tensor x y := ⟨C.tensor x.1 y.1, L.tensor x.2 y.2⟩
  tensor_assoc _ _ _ := Sigma.ext (C.tensor_assoc _ _ _) (L.tensor_assoc _ _ _)
  unit_tensor _ := Sigma.ext (C.unit_tensor _) (L.unit_tensor _)
  tensor_unit _ := Sigma.ext (C.tensor_unit _) (L.tensor_unit _)
  left a :=
    { map := fun x y => (C.left a.1).map x.1 y.1
      linear := fun x y => (C.left a.1).linear x.1 y.1
      map_id := fun x => (C.left a.1).map_id x.1
      map_comp := fun p q => (C.left a.1).map_comp p q
      map_whiskerLeft := fun p _ _ θ => (C.left a.1).map_whiskerLeft p θ
      map_whiskerRight := fun η q => (C.left a.1).map_whiskerRight η q }
  right b :=
    { map := fun x y => (C.right b.1).map x.1 y.1
      linear := fun x y => (C.right b.1).linear x.1 y.1
      map_id := fun x => (C.right b.1).map_id x.1
      map_comp := fun p q => (C.right b.1).map_comp p q
      map_whiskerLeft := fun p _ _ θ => (C.right b.1).map_whiskerLeft p θ
      map_whiskerRight := fun η q => (C.right b.1).map_whiskerRight η q }
  left_unit x y := C.left_unit x.1 y.1
  right_unit x y := C.right_unit x.1 y.1
  left_tensor a b x y := C.left_tensor a.1 b.1 x.1 y.1
  right_tensor a b x y := C.right_tensor a.1 b.1 x.1 y.1
  left_right a b x y := C.left_right a.1 b.1 x.1 y.1
  interchange f g := C.interchange f g
  interchange_natural_left η g := C.interchange_natural_left η g
  interchange_natural_right f _ _ θ := C.interchange_natural_right f θ
  interchange_comp_left f f' g := C.interchange_comp_left f f' g
  interchange_comp_right f g g' := C.interchange_comp_right f g g'
  left_interchange c _ _ _ _ f g := C.left_interchange c.1 f g
  right_interchange c _ _ _ _ f g := C.right_interchange c.1 f g
  middle_interchange c _ _ _ _ f g := C.middle_interchange c.1 f g

/-- Forgetting labels. -/
def forget : LinearGrayCat.Functor (labelled C L) C where
  obj _ _ := Sigma.fst
  fn _ _ :=
    { map := fun x y => 𝟭 (x.1 ⟶ y.1)
      linear := fun _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_whiskerLeft := fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map_whiskerRight := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm }
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

variable {L} in
/-- Forgetting labels is an equivalence when every object has a label. -/
theorem isEquivalence_forget {i j : ι} (h : ∀ x : C.hom i j, Nonempty (L.label x)) :
    ((forget C L).fn i j).IsEquivalence :=
  ⟨fun x y => inferInstanceAs (𝟭 (x.1 ⟶ y.1)).IsEquivalence,
    fun x => ⟨⟨x, (h x).some⟩, ⟨Bicategory.Equivalence.id x⟩⟩⟩

/-- The endomorphisms of a unit do not see the labels. -/
def endSection (i : ι) : C.EndUnit i ⥤ (labelled C L).EndUnit i where
  obj z := z
  map f := f

theorem endSection_forget (i : ι) : endSection C L i ⋙ (forget C L).endMap i = 𝟭 _ := rfl

instance (i : ι) : (endSection C L i).Monoidal :=
  inferInstanceAs (𝟭 (C.EndUnit i)).Monoidal

/-- The section is monoidal. -/
theorem isMonoidal_endSection (i : ι) :
    NatTrans.IsMonoidal (eqToHom (endSection_forget C L i)) where
  unit := by
    simp only [eqToHom_app, Functor.LaxMonoidal.comp_ε]
    exact ((Category.comp_id _).trans (Category.id_comp _))
  tensor X Y := by
    simp only [eqToHom_app, Functor.LaxMonoidal.comp_μ]
    refine ((Category.comp_id _).trans (Category.id_comp _)).trans ?_
    exact ((congrArg (· ≫ 𝟙 (X ≫ Y)) (MonoidalCategory.id_tensorHom_id X Y)).trans
      (Category.id_comp _)).symm

instance (i : ι) : (endSection C L i).Braided where
  braided X Y := by
    have : ((forget C L).endMap i).Faithful := inferInstanceAs (𝟭 (C.EndUnit i)).Faithful
    refine ((forget C L).endMap i).map_injective ((congrArg _ (Category.id_comp _)).trans
      (Eq.trans ?_ (congrArg _ (Category.comp_id _)).symm))
    refine Eq.trans ?_ (Functor.map_braiding ((forget C L).endMap i) ((endSection C L i).obj X)
      ((endSection C L i).obj Y)).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end FurtherNotions.PathGray
