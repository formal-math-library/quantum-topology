/-
Numbers with marks as the 2-cells of dicategory data in symmetric monoidal categories.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Graded
import Mathlib.Algebra.Group.PUnit

/-!
# Numbers with marks

The data of a dicategory object in symmetric monoidal categories with one 0-cell and one 1-cell. A
2-cell is a natural number with a mark, and there is a 3-cell from one to another when the number
does not go down. Composition and tensor products add the numbers. A composite has the mark of its
upper cell, a tensor product one given by a rule, so rules that differ give different tensor
products on the same category.

## Main definitions

* `FurtherNotions.MarkedNumber`: the category of 2-cells.
* `FurtherNotions.MarkedNumber.transformations t`: the dicategory data with the rule `t` for marks.
-/

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace FurtherNotions

/-- A natural number with a mark. -/
@[ext]
structure MarkedNumber where
  /-- The number. -/
  value : ℕ
  /-- The mark. -/
  mark : Bool

namespace MarkedNumber

/-- There is one morphism when the number does not go down. -/
instance : Category MarkedNumber where
  Hom x y := PLift (x.value ≤ y.value)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance : Quiver.IsThin MarkedNumber := fun x y =>
  inferInstanceAs (Subsingleton (PLift (x.value ≤ y.value)))

/-- Marked numbers with one number are isomorphic. -/
abbrev iso {x y : MarkedNumber} (h : x.value = y.value) : x ≅ y := ⟨⟨h.le⟩, ⟨h.ge⟩, rfl, rfl⟩

/-- Isomorphic marked numbers have one number. -/
theorem value_eq {x y : MarkedNumber} (e : x ≅ y) : x.value = y.value :=
  le_antisymm e.hom.down e.inv.down

variable (t : Bool → Bool → Bool)

/-- Numbers are added, marks are combined by the rule. -/
@[instance_reducible]
def monoidal : MonoidalCategory MarkedNumber where
  tensorObj x y := ⟨x.value + y.value, t x.mark y.mark⟩
  tensorHom f g := ⟨Nat.add_le_add f.down g.down⟩
  whiskerLeft _ _ _ g := ⟨Nat.add_le_add le_rfl g.down⟩
  whiskerRight f _ := ⟨Nat.add_le_add f.down le_rfl⟩
  tensorUnit := ⟨0, false⟩
  associator _ _ _ := iso (Nat.add_assoc _ _ _)
  leftUnitor _ := iso (Nat.zero_add _)
  rightUnitor _ := iso (Nat.add_zero _)

/-- Sums do not depend on the order. -/
@[instance_reducible]
def symmetric : @SymmetricCategory MarkedNumber _ (monoidal t) :=
  letI := monoidal t
  { braiding := fun _ _ => iso (Nat.add_comm _ _) }

/-- The marked numbers as an object of symmetric monoidal categories. -/
abbrev obj : smc.{0, 0}.Obj :=
  { carrier := MarkedNumber, str := ⟨monoidal t, symmetric t⟩ }

attribute [local instance] StatementNotions.Smc.monoidal StatementNotions.Smc.symmetric
  StatementNotions.Smc.braided

variable {X : smc.{0, 0}.Obj}

/-- A map to marked numbers that respects order, unit and products of the numbers, as a symmetric
monoidal functor. -/
abbrev homMk (f : X.carrier → MarkedNumber)
    (h : ∀ {x y : X.carrier}, (x ⟶ y) → (f x).value ≤ (f y).value)
    (h₁ : (f (𝟙_ X.carrier)).value = 0)
    (h₂ : ∀ x y : X.carrier, (f (x ⊗ y)).value = (f x).value + (f y).value) : X ⟶ obj t where
  toFunctor := { obj := f, map := fun m => ⟨h m⟩ }
  str :=
    letI := monoidal t
    letI := symmetric t
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := iso h₁.symm
          μIso := fun x y => iso (h₂ x y).symm
          μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
          μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
          associativity := fun _ _ _ => Subsingleton.elim _ _
          left_unitality := fun _ => Subsingleton.elim _ _
          right_unitality := fun _ => Subsingleton.elim _ _ }
      braided := fun _ _ => Subsingleton.elim _ _ }

/-- The constant functor at zero. -/
abbrev zero (X : smc.{0, 0}.Obj) : X ⟶ obj t :=
  homMk t (fun _ => ⟨0, false⟩) (fun _ => le_rfl) rfl fun _ _ => rfl

/-- The sum of two functors, with the marks of the first. -/
abbrev sum (p q : X ⟶ obj t) : X ⟶ obj t :=
  homMk t (fun x => ⟨(Hom.obj p x).value + (Hom.obj q x).value, (Hom.obj p x).mark⟩)
    (fun m => Nat.add_le_add (Hom.map p m).down (Hom.map q m).down)
    (congrArg₂ (· + ·) (value_eq (StatementNotions.Smc.unitComparison p)).symm
      (value_eq (StatementNotions.Smc.unitComparison q)).symm)
    fun x y => (congrArg₂ (· + ·) (value_eq (StatementNotions.Smc.tensorator p x y)).symm
      (value_eq (StatementNotions.Smc.tensorator q x y)).symm).trans
        (Nat.add_add_add_comm _ _ _ _)

/-- Isomorphisms of values form a 2-isomorphism. -/
theorem isTwoIso {f g : X ⟶ obj t} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} : IsTwoIso f g φ :=
  ⟨NatIso.ofComponents φ fun _ => Subsingleton.elim _ _,
    letI := monoidal t
    letI := f.str.toLaxMonoidal
    letI := g.str.toLaxMonoidal
    NatTrans.IsMonoidal.mk (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _, fun _ => rfl⟩

/-! ### The dicategory data -/

/-- The symmetric monoidal category with one morphism. -/
abbrev point : smc.{0, 0}.Obj := StatementNotions.DegreeCategory.obj (MonoidHom.id PUnit)

/-- The functor to the point. -/
abbrev toPoint (X : smc.{0, 0}.Obj) : X ⟶ point :=
  StatementNotions.DegreeCategory.homMk (fun _ => ⟨⟩) (fun _ => rfl) rfl fun _ _ => rfl

/-- One 0-cell, one 1-cell and the marked numbers. -/
abbrev cells : Cells smc.{0, 0} where
  C₀ := point
  C₁ := point
  C₂ := obj t
  s₀ := toPoint _
  t₀ := toPoint _
  s₁ := toPoint _
  t₁ := toPoint _
  target_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  target_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  isIso₀ f := (StatementNotions.DegreeCategory.iso f.down).isIso_hom
  isIso₁ f := (StatementNotions.DegreeCategory.iso f.down).isIso_hom
  fibration₁ D _ _ _ _ := ⟨D, Iso.refl D, rfl, rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ _ _ _ _ := ⟨h, Iso.refl h, rfl, rfl, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- Composites add the numbers and have the upper mark; whiskers do nothing. -/
abbrev operations : Operations smc.{0, 0} where
  toCells := cells t
  id₁ := toPoint _
  id₁_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  id₁_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  hcomp := toPoint _
  hcomp_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  hcomp_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  id₂ := zero t _
  id₂_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  id₂_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  vcomp := sum t (cells t).vUpper (cells t).vLower
  vcomp_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  vcomp_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  whiskerR := StatementNotions.Graded.rCell (cells t)
  whiskerR_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  whiskerR_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  whiskerL := StatementNotions.Graded.lCell (cells t)
  whiskerL_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  whiskerL_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  leftId := zero t _
  leftId_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  leftId_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  rightId := zero t _
  rightId_source := StatementNotions.DegreeCategory.hom_ext fun _ => rfl
  rightId_target := StatementNotions.DegreeCategory.hom_ext fun _ => rfl

/-- A morphism of the point is an equality. -/
theorem isEqToHom_point {a b : point.carrier} (f : a ⟶ b) : IsEqToHom f :=
  ⟨StatementNotions.DegreeCategory.ext rfl, Subsingleton.elim _ _⟩

/-- The structure isomorphisms come from equal numbers. -/
abbrev transformations : Transformations smc.{0, 0} where
  toOperations := operations t
  topId _ := iso (Nat.zero_add _)
  bottomId _ := iso (Nat.add_zero _)
  vassoc _ _ _ _ _ := iso (Nat.add_assoc _ _ _)
  expandR _ _ _ := iso rfl
  expandL _ _ _ := iso rfl
  topId_source _ := isEqToHom_point _
  topId_target _ := isEqToHom_point _
  bottomId_source _ := isEqToHom_point _
  bottomId_target _ := isEqToHom_point _
  vassoc_source _ _ _ _ _ := isEqToHom_point _
  vassoc_target _ _ _ _ _ := isEqToHom_point _
  expandR_source _ _ _ := isEqToHom_point _
  expandR_target _ _ _ := isEqToHom_point _
  expandL_source _ _ _ := isEqToHom_point _
  expandL_target _ _ _ := isEqToHom_point _
  topId_isTwoIso := isTwoIso t
  bottomId_isTwoIso := isTwoIso t
  vassoc_isTwoIso := isTwoIso t
  expandR_isTwoIso := isTwoIso t
  expandL_isTwoIso := isTwoIso t
  dewhiskerR _ _ _ _ _ := iso rfl
  dewhiskerL _ _ _ _ _ := iso rfl
  switch _ _ _ := iso (Nat.add_comm _ _)
  dewhiskerR_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_point _
  switch_source _ _ _ := isEqToHom_point _
  switch_target _ _ _ := isEqToHom_point _
  dewhiskerR_isTwoIso := isTwoIso t
  dewhiskerL_isTwoIso := isTwoIso t
  switch_isTwoIso := isTwoIso t
  whiskerAssocR _ _ _ _ _ := iso rfl
  whiskerAssocL _ _ _ _ _ := iso rfl
  whiskerAssocM _ _ _ _ _ := iso rfl
  hassoc _ _ _ _ _ := Iso.refl _
  hassoc_source _ _ _ _ _ := isEqToHom_point _
  hassoc_target _ _ _ _ _ := isEqToHom_point _
  whiskerAssocR_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_isTwoIso := isTwoIso t
  whiskerAssocL_isTwoIso := isTwoIso t
  whiskerAssocM_isTwoIso := isTwoIso t
  hassoc_isTwoIso := StatementNotions.DegreeCategory.isTwoIso
  passL _ := iso (Nat.add_comm _ _)
  passR _ := iso (Nat.add_comm _ _)
  swap _ := iso rfl
  idExpandL _ _ _ := iso rfl
  idExpandR _ _ _ := iso rfl
  flip _ _ _ := iso rfl
  passL_source _ := isEqToHom_point _
  passL_target _ := isEqToHom_point _
  passR_source _ := isEqToHom_point _
  passR_target _ := isEqToHom_point _
  swap_source _ := isEqToHom_point _
  swap_target _ := isEqToHom_point _
  idExpandL_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandL_target _ _ _ := isEqToHom_point _
  idExpandR_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandR_target _ _ _ := isEqToHom_point _
  flip_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  flip_target _ _ _ := isEqToHom_point _
  passL_isTwoIso := isTwoIso t
  passR_isTwoIso := isTwoIso t
  swap_isTwoIso := isTwoIso t
  idExpandL_isTwoIso := isTwoIso t
  idExpandR_isTwoIso := isTwoIso t
  flip_isTwoIso := isTwoIso t

end MarkedNumber

end FurtherNotions
