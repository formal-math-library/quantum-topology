/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Prod

/-!
# Dicategory data with arbitrary labels

For an additive semigroup `G`, take the elements of `G` as 1-cells and, between any two of them, one
2-cell for each integer. Horizontal composition is addition in `G`, vertical composition addition of
integers. An element `0` is the identity 1-cell; as its identity laws are 2-cells, it need not be
neutral. All isomorphisms are automorphisms: one for each integer at a 1-cell, and at a 2-cell one
for each integer and each pair of automorphisms of its ends. Then the structure isomorphisms of
dicategory data are arbitrary integer functions of their cells, all of them natural, and a coherence
axiom is an equation between the values of these functions.
-/

noncomputable section

namespace FurtherNotions.CochainDicategory

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open FieldTheoryResults.BraidedDicategory (point toPoint toPoint_ext category isEqToHom_point
  isTwoIso_of_natural)

/-! ### Labelled automorphisms -/

/-- The elements of a type, with the elements of a group as the automorphisms of each. -/
@[ext]
structure Labelled (X A : Type) where
  /-- The underlying element. -/
  val : X

namespace Labelled

variable {X A : Type}

/-- A morphism: its ends are equal and it has a label. -/
structure Arrow (a b : Labelled X A) where
  /-- The ends are equal. -/
  eq : a = b
  /-- The label. -/
  lab : A

instance [AddGroup A] : Category.{0} (Labelled X A) where
  Hom := Arrow
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.eq.trans g.eq, f.lab + g.lab⟩
  id_comp f := congrArg (Arrow.mk f.eq) (zero_add f.lab)
  comp_id f := congrArg (Arrow.mk f.eq) (add_zero f.lab)
  assoc f g h := congrArg (Arrow.mk _) (add_assoc f.lab g.lab h.lab)

end Labelled

section Label

variable {X A : Type} [AddGroup A] {a b c d : Labelled X A}

/-- The label of a morphism. -/
def lab (f : a ⟶ b) : A := Labelled.Arrow.lab f

/-- Isomorphic elements are equal. -/
theorem eq_of_hom (f : a ⟶ b) : a = b := Labelled.Arrow.eq f

/-- The morphism with a given label between equal elements. -/
def arrow (k : A) (h : a = b) : a ⟶ b := Labelled.Arrow.mk h k

@[simp] theorem lab_arrow (k : A) (h : a = b) : lab (arrow k h) = k := rfl

@[simp] theorem lab_comp (f : a ⟶ b) (g : b ⟶ c) : lab (f ≫ g) = lab f + lab g := rfl

@[simp] theorem lab_id (a : Labelled X A) : lab (𝟙 a) = 0 := rfl

@[simp] theorem lab_eqToHom (h : a = b) : lab (eqToHom h) = 0 := by subst h; rfl

/-- Morphisms with equal labels are equal. -/
theorem hom_ext {f g : a ⟶ b} (h : lab f = lab g) : f = g := congrArg (Labelled.Arrow.mk _) h

@[simp] theorem hom_ext_iff {f g : a ⟶ b} : f = g ↔ lab f = lab g := ⟨congrArg lab, hom_ext⟩

/-- The isomorphism with a given label between equal elements. -/
abbrev label (k : A) (h : a = b) : a ≅ b where
  hom := arrow k h
  inv := arrow (-k) h.symm
  hom_inv_id := hom_ext (add_neg_cancel k)
  inv_hom_id := hom_ext (neg_add_cancel k)

/-- Morphisms are equal up to equalities of their ends when their labels are equal. -/
theorem eqToHom_square_iff (f : a ⟶ b) (g : c ⟶ d) (e : a = c) (e' : b = d) :
    f ≫ eqToHom e' = eqToHom e ≫ g ↔ lab f = lab g := by
  subst e e'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ⟨congrArg lab, hom_ext⟩

/-- A morphism with the label `0` is an equality. -/
theorem isEqToHom {f : a ⟶ b} (h : lab f = 0) : IsEqToHom f :=
  ⟨eq_of_hom f, hom_ext (h.trans (lab_eqToHom _).symm)⟩

/-- Morphisms with equal labels and equal sources are equal up to equalities. -/
theorem isEqUpTo {f : a ⟶ b} {g : c ⟶ d} (e : a = c) (h : lab f = lab g) : IsEqUpTo f g :=
  ⟨e, (eq_of_hom g).symm.trans (e.symm.trans (eq_of_hom f)), hom_ext (by simp [h])⟩

end Label

/-! ### The cells -/

/-- A 2-cell has a source, a target and a value. -/
@[ext]
structure Cell (G : Type) where
  /-- The source. -/
  source : G
  /-- The target. -/
  target : G
  /-- The value. -/
  value : ℤ

variable {G : Type}

namespace Cell

/-- The identity 2-cell of a 1-cell. -/
abbrev id (D : G) : Cell G := ⟨D, D, 0⟩

/-- The vertical composite of two 2-cells. -/
abbrev comp (h k : Cell G) : Cell G := ⟨h.source, k.target, h.value + k.value⟩

variable [AddSemigroup G] [Zero G]

/-- A 2-cell with a 1-cell on its right. -/
abbrev whR (h : Cell G) (E : G) : Cell G := ⟨h.source + E, h.target + E, h.value⟩

/-- A 2-cell with a 1-cell on its left. -/
abbrev whL (D : G) (k : Cell G) : Cell G := ⟨D + k.source, D + k.target, k.value⟩

/-- The upper left identity of a 1-cell. -/
abbrev leftId (D : G) : Cell G := ⟨0 + D, D, 1⟩

/-- The upper right identity of a 1-cell. -/
abbrev rightId (D : G) : Cell G := ⟨D + 0, D, 1⟩

end Cell

/-- The label of an automorphism of a 2-cell consists of those of its source and its target and one
of its own. -/
abbrev TwoCell (G : Type) : Type := Labelled (Cell G) (ℤ × ℤ × ℤ)

/-- The source of a 2-cell and of an automorphism. -/
abbrev source : TwoCell G ⥤ Labelled G ℤ where
  obj h := ⟨h.val.source⟩
  map f := arrow (lab f).1 (by rw [eq_of_hom f])

/-- The target of a 2-cell and of an automorphism. -/
abbrev target : TwoCell G ⥤ Labelled G ℤ where
  obj h := ⟨h.val.target⟩
  map f := arrow (lab f).2.1 (by rw [eq_of_hom f])

variable (G) [AddSemigroup G] [Zero G]

/-- One 0-cell, the 1-cells and the 2-cells with their labelled automorphisms. -/
abbrev cells : Cells ConcreteTwoCategory.cat.{0, 0} where
  C₀ := point
  C₁ := category (Labelled G ℤ)
  C₂ := category (TwoCell G)
  s₀ := toPoint _
  t₀ := toPoint _
  s₁ := ⟨source, ⟨⟩⟩
  t₁ := ⟨target, ⟨⟩⟩
  target_source := toPoint_ext _ _
  target_target := toPoint_ext _ _
  isIso₀ _ := ⟨⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  isIso₁ f := (label (lab f) (eq_of_hom f)).isIso_hom
  fibration₁ D _ _ _ _ := ⟨D, Iso.refl D, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h D E φ ψ _ _ := ⟨h, label (lab φ.hom, lab ψ.hom, 0) rfl, eq_of_hom φ.hom,
    eq_of_hom ψ.hom, hom_ext (by simp; rfl), hom_ext (by simp; rfl)⟩

/-- The sum of two 1-cells. -/
abbrev sums : (cells G).H.carrier ⥤ Labelled G ℤ where
  obj x := ⟨x.fst.val + x.snd.val⟩
  map f := arrow (lab f.fst + lab f.snd) (by rw [eq_of_hom f.fst, eq_of_hom f.snd])
  map_comp _ _ := hom_ext (add_add_add_comm _ _ _ _)

/-- The vertical composite of two 2-cells. -/
abbrev composites : (cells G).V.carrier ⥤ TwoCell G where
  obj x := ⟨x.fst.val.comp x.snd.val⟩
  map f := arrow ((lab f.fst).1, (lab f.snd).2.1, (lab f.fst).2.2 + (lab f.snd).2.2)
    (by rw [eq_of_hom f.fst, eq_of_hom f.snd])
  map_comp _ _ := hom_ext (Prod.ext rfl (Prod.ext rfl (add_add_add_comm _ _ _ _)))

/-- A 2-cell with a 1-cell on its right. -/
abbrev rightWhiskers : (cells G).R.carrier ⥤ TwoCell G where
  obj x := ⟨x.fst.val.whR x.snd.val⟩
  map f := arrow ((lab f.fst).1 + lab f.snd, (lab f.fst).2.1 + lab f.snd, (lab f.fst).2.2)
    (by rw [eq_of_hom f.fst, eq_of_hom f.snd])
  map_comp _ _ := hom_ext
    (Prod.ext (add_add_add_comm _ _ _ _) (Prod.ext (add_add_add_comm _ _ _ _) rfl))

/-- A 2-cell with a 1-cell on its left. -/
abbrev leftWhiskers : (cells G).L.carrier ⥤ TwoCell G where
  obj x := ⟨x.snd.val.whL x.fst.val⟩
  map f := arrow (lab f.fst + (lab f.snd).1, lab f.fst + (lab f.snd).2.1, (lab f.snd).2.2)
    (by rw [eq_of_hom f.fst, eq_of_hom f.snd])
  map_comp _ _ := hom_ext
    (Prod.ext (add_add_add_comm _ _ _ _) (Prod.ext (add_add_add_comm _ _ _ _) rfl))

/-- The operations add cells and labels. -/
abbrev operations : Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := cells G
  id₁ := ⟨(Functor.const _).obj ⟨0⟩, ⟨⟩⟩
  id₁_source := toPoint_ext _ _
  id₁_target := toPoint_ext _ _
  hcomp := ⟨sums G, ⟨⟩⟩
  hcomp_source := toPoint_ext _ _
  hcomp_target := toPoint_ext _ _
  id₂ := ⟨{ obj := fun D => ⟨.id D.val⟩
            map := fun f => arrow (lab f, lab f, 0) (by rw [eq_of_hom f]) }, ⟨⟩⟩
  id₂_source := rfl
  id₂_target := rfl
  vcomp := ⟨composites G, ⟨⟩⟩
  vcomp_source := rfl
  vcomp_target := rfl
  whiskerR := ⟨rightWhiskers G, ⟨⟩⟩
  whiskerR_source := rfl
  whiskerR_target := rfl
  whiskerL := ⟨leftWhiskers G, ⟨⟩⟩
  whiskerL_source := rfl
  whiskerL_target := rfl
  leftId := ⟨{ obj := fun D => ⟨.leftId D.val⟩
               map := fun f => arrow (0 + lab f, lab f, 0) (by rw [eq_of_hom f])
               map_comp := fun f g => hom_ext (by simp) }, ⟨⟩⟩
  leftId_source := rfl
  leftId_target := rfl
  rightId := ⟨{ obj := fun D => ⟨.rightId D.val⟩
                map := fun f => arrow (lab f + 0, lab f, 0) (by rw [eq_of_hom f])
                map_comp := fun f g => hom_ext (by simp) }, ⟨⟩⟩
  rightId_source := rfl
  rightId_target := rfl

/-! ### Naturality -/

/-- Isomorphic pairs are equal when their components are. -/
theorem eq_of_pair {A B C : Type*} [Category A] [Category B] [Category C] {F : A ⥤ B} {F' : C ⥤ B}
    (hA : ∀ {x y : A}, (x ⟶ y) → x = y) (hC : ∀ {x y : C}, (x ⟶ y) → x = y)
    {x y : StrictPullback F F'} (m : x ⟶ y) : x = y :=
  StrictPullback.ext (hA m.fst) (hC m.snd)

/-- Isomorphisms with any labels form an invertible 2-morphism between two morphisms that give
automorphisms equal labels. -/
theorem isTwoIso {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {Y A : Type} [AddCommGroup A]
    {f g : X ⟶ category (Labelled Y A)} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (hX : ∀ {x y : X.carrier}, (x ⟶ y) → x = y)
    (h : ∀ {x y : X.carrier} (m : x ⟶ y), lab (Hom.map f m) = lab (Hom.map g m)) :
    IsTwoIso f g φ :=
  isTwoIso_of_natural fun {x y} m => by
    obtain rfl := hX m
    exact hom_ext ((add_comm _ _).trans (congrArg (_ + ·) (h m)))

/-! ### The data -/

/-- Integers for the structure isomorphisms, as functions of their cells. -/
structure Labels where
  (topId bottomId : Cell G → ℤ := 0)
  (vassoc : Cell G → Cell G → Cell G → ℤ := 0)
  (expandR expandL : G → G → ℤ := 0)
  (dewhiskerR : Cell G → Cell G → G → ℤ := 0)
  (dewhiskerL : G → Cell G → Cell G → ℤ := 0)
  (switch : Cell G → Cell G → ℤ := 0)
  (whiskerAssocR : Cell G → G → G → ℤ := 0)
  (whiskerAssocL : G → G → Cell G → ℤ := 0)
  (whiskerAssocM : G → Cell G → G → ℤ := 0)
  (hassoc : G → G → G → ℤ := 0)
  (passL passR : Cell G → ℤ := 0)
  (swap : ℤ := 0)
  (idExpandL idExpandR flip : G → G → ℤ := 0)

variable {G}

/-- The dicategory data with the given labels. The structure isomorphisms are natural for all
labels. -/
abbrev data (s : Labels G) : Transformations ConcreteTwoCategory.cat.{0, 0} where
  toOperations := operations G
  topId h := label (0, 0, s.topId h.val) (Labelled.ext (Cell.ext rfl rfl (zero_add h.val.value)))
  bottomId h :=
    label (0, 0, s.bottomId h.val) (Labelled.ext (Cell.ext rfl rfl (add_zero h.val.value)))
  vassoc h k l _ _ := label (0, 0, s.vassoc h.val k.val l.val)
    (Labelled.ext (Cell.ext rfl rfl (add_assoc h.val.value k.val.value l.val.value)))
  expandR D E _ := label (0, 0, s.expandR D.val E.val) rfl
  expandL D E _ := label (0, 0, s.expandL D.val E.val) rfl
  dewhiskerR h k E _ _ := label (0, 0, s.dewhiskerR h.val k.val E.val) rfl
  dewhiskerL D h k _ _ := label (0, 0, s.dewhiskerL D.val h.val k.val) rfl
  switch h k _ := label (0, 0, s.switch h.val k.val)
    (Labelled.ext (Cell.ext rfl rfl (add_comm h.val.value k.val.value)))
  whiskerAssocR h E F _ _ := label (s.hassoc h.val.source E.val F.val,
    s.hassoc h.val.target E.val F.val, s.whiskerAssocR h.val E.val F.val)
    (Labelled.ext (Cell.ext (add_assoc _ _ _) (add_assoc _ _ _) rfl))
  whiskerAssocL D E k _ _ := label (s.hassoc D.val E.val k.val.source,
    s.hassoc D.val E.val k.val.target, s.whiskerAssocL D.val E.val k.val)
    (Labelled.ext (Cell.ext (add_assoc _ _ _) (add_assoc _ _ _) rfl))
  whiskerAssocM D h F _ _ := label (s.hassoc D.val h.val.source F.val,
    s.hassoc D.val h.val.target F.val, s.whiskerAssocM D.val h.val F.val)
    (Labelled.ext (Cell.ext (add_assoc _ _ _) (add_assoc _ _ _) rfl))
  hassoc D E F _ _ := label (s.hassoc D.val E.val F.val) (Labelled.ext (add_assoc _ _ _))
  passL h := label (0, 0, s.passL h.val) (Labelled.ext (Cell.ext rfl rfl (add_comm h.val.value 1)))
  passR h := label (0, 0, s.passR h.val) (Labelled.ext (Cell.ext rfl rfl (add_comm h.val.value 1)))
  swap _ := label (0, 0, s.swap) rfl
  idExpandL D E _ := label (s.hassoc 0 D.val E.val, 0, s.idExpandL D.val E.val)
    (Labelled.ext (Cell.ext (add_assoc _ _ _) rfl rfl))
  idExpandR D E _ := label (-s.hassoc D.val E.val 0, 0, s.idExpandR D.val E.val)
    (Labelled.ext (Cell.ext (add_assoc _ _ _).symm rfl rfl))
  flip D E _ := label (s.hassoc D.val 0 E.val, 0, s.flip D.val E.val)
    (Labelled.ext (Cell.ext (add_assoc _ _ _) rfl rfl))
  topId_source _ := isEqToHom rfl
  topId_target _ := isEqToHom rfl
  bottomId_source _ := isEqToHom rfl
  bottomId_target _ := isEqToHom rfl
  vassoc_source _ _ _ _ _ := isEqToHom rfl
  vassoc_target _ _ _ _ _ := isEqToHom rfl
  expandR_source _ _ _ := isEqToHom rfl
  expandR_target _ _ _ := isEqToHom rfl
  expandL_source _ _ _ := isEqToHom rfl
  expandL_target _ _ _ := isEqToHom rfl
  dewhiskerR_source _ _ _ _ _ := isEqToHom rfl
  dewhiskerR_target _ _ _ _ _ := isEqToHom rfl
  dewhiskerL_source _ _ _ _ _ := isEqToHom rfl
  dewhiskerL_target _ _ _ _ _ := isEqToHom rfl
  switch_source _ _ _ := isEqToHom rfl
  switch_target _ _ _ := isEqToHom rfl
  passL_source _ := isEqToHom rfl
  passL_target _ := isEqToHom rfl
  passR_source _ := isEqToHom rfl
  passR_target _ := isEqToHom rfl
  swap_source _ := isEqToHom rfl
  swap_target _ := isEqToHom rfl
  hassoc_source _ _ _ _ _ := isEqToHom_point _
  hassoc_target _ _ _ _ _ := isEqToHom_point _
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo rfl rfl
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo rfl rfl
  idExpandL_source _ _ _ := isEqUpTo rfl rfl
  idExpandL_target _ _ _ := isEqToHom rfl
  idExpandR_source _ _ _ := isEqUpTo rfl rfl
  idExpandR_target _ _ _ := isEqToHom rfl
  flip_source _ _ _ := isEqUpTo rfl rfl
  flip_target _ _ _ := isEqToHom rfl
  topId_isTwoIso := isTwoIso eq_of_hom fun _ => Prod.ext rfl (Prod.ext rfl (zero_add _))
  bottomId_isTwoIso := isTwoIso eq_of_hom fun _ => Prod.ext rfl (Prod.ext rfl (add_zero _))
  vassoc_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => Prod.ext rfl (Prod.ext rfl (add_assoc _ _ _))
  expandR_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => rfl
  expandL_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom) fun _ => rfl
  dewhiskerR_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => rfl
  dewhiskerL_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => rfl
  switch_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom)
    fun _ => Prod.ext rfl (Prod.ext rfl (add_comm _ _))
  whiskerAssocR_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) rfl)
  whiskerAssocL_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) rfl)
  whiskerAssocM_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) rfl)
  hassoc_isTwoIso := isTwoIso (eq_of_pair (eq_of_pair eq_of_hom eq_of_hom) eq_of_hom)
    fun _ => add_assoc _ _ _
  passL_isTwoIso := isTwoIso eq_of_hom fun _ => Prod.ext rfl (Prod.ext rfl (add_comm _ _))
  passR_isTwoIso := isTwoIso eq_of_hom fun _ => Prod.ext rfl (Prod.ext rfl (add_comm _ _))
  swap_isTwoIso := isTwoIso (X := point) (fun _ => Subsingleton.elim _ _) fun _ => rfl
  idExpandL_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom)
    fun _ => Prod.ext (add_assoc _ _ _) rfl
  idExpandR_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom)
    fun _ => Prod.ext (add_assoc _ _ _).symm rfl
  flip_isTwoIso := isTwoIso (eq_of_pair eq_of_hom eq_of_hom)
    fun _ => Prod.ext (add_assoc _ _ _) rfl

/-- The identity 1-cell. -/
@[simp] theorem idCell₁_val (a : point.carrier) : ((operations G).idCell₁ a).val = 0 := rfl

/-- Two 2-cells compose when the target of the first is the source of the second. -/
@[simp] theorem composable_iff (h k : Cell G) :
    @Eq (Labelled G ℤ) ((operations G).tgt₁ ⟨h⟩) ((operations G).src₁ ⟨k⟩) ↔
      h.target = k.source :=
  ⟨congrArg Labelled.val, congrArg Labelled.mk⟩

/-- There is one 0-cell. -/
@[simp] theorem zeroCell_iff (a b : Discrete PUnit) : a = b ↔ True :=
  eq_iff_true_of_subsingleton a b

/-- A property of all cells. -/
@[simp] theorem forall_labelled {X A : Type} {p : Labelled X A → Prop} : (∀ x, p x) ↔ ∀ x, p ⟨x⟩ :=
  ⟨fun h x => h ⟨x⟩, fun h x => h x.val⟩

end FurtherNotions.CochainDicategory

end
