/-
Ordered commutative monoids as dicategory data in symmetric monoidal categories.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Graded
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Ordered commutative monoids as dicategory data

An ordered commutative monoid gives the data of a dicategory object in symmetric monoidal
categories. Its 0-cells are the elements, there is one 1-cell from an element to each larger one,
and the 2-cells are identities. Tensor products are products in the monoid.

## Main definitions

* `FurtherNotions.OrderedPairs.transformations N`: the dicategory data of the ordered monoid `N`.
-/

noncomputable section

namespace FurtherNotions.OrderedPairs

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory StatementNotions
  StatementNotions.DegreeCategory

variable (N : Type) [CommMonoid N] [PartialOrder N] [IsOrderedMonoid N]

/-- The pairs of an element and a larger one. -/
def pairs : Submonoid (N × N) where
  carrier := { p | p.1 ≤ p.2 }
  one_mem' := le_rfl
  mul_mem' := mul_le_mul'

/-- Elements as 0-cells, ordered pairs as 1- and 2-cells. -/
abbrev cells : Cells smc.{0, 0} where
  C₀ := obj (MonoidHom.id N)
  C₁ := obj (pairs N).subtype
  C₂ := obj (pairs N).subtype
  s₀ := ofFun (fun p => p.1.1) (MonoidHom.fst N N) fun _ => rfl
  t₀ := ofFun (fun p => p.1.2) (MonoidHom.snd N N) fun _ => rfl
  s₁ := 𝟙 _
  t₁ := 𝟙 _
  target_source := rfl
  target_target := rfl
  isIso₀ f := (iso f.down).isIso_hom
  isIso₁ f := (iso f.down).isIso_hom
  fibration₁ D _ _ φ ψ := ⟨D, Iso.refl D, DegreeCategory.ext φ.hom.down,
    DegreeCategory.ext ψ.hom.down, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, DegreeCategory.ext (Subtype.ext φ.hom.down),
    DegreeCategory.ext (Subtype.ext ψ.hom.down), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Two ordered pairs, the second starting where the first ends, as one from end to end. -/
abbrev compose {X : smc.{0, 0}.Obj} (p q : X ⟶ obj (pairs N).subtype)
    (h : ∀ x, (Hom.obj p x).val.1.2 = (Hom.obj q x).val.1.1) : X ⟶ obj (pairs N).subtype :=
  ofPair p q ((MonoidHom.fst N N).prod 1) ((1 : N × N →* N).prod (MonoidHom.snd N N))
    (fun x => ⟨((Hom.obj p x).val.1.1, (Hom.obj q x).val.1.2),
      (Hom.obj p x).val.2.trans ((h x).trans_le (Hom.obj q x).val.2)⟩)
    fun _ => Prod.ext (mul_one _).symm (one_mul _).symm

/-- Cells are composed from end to end; all identities are strict. -/
abbrev operations : Operations smc.{0, 0} where
  toCells := cells N
  id₁ := ofFun (fun a => ⟨(a, a), le_rfl⟩) ((MonoidHom.id N).prod (MonoidHom.id N)) fun _ => rfl
  id₁_source := hom_ext fun _ => rfl
  id₁_target := hom_ext fun _ => rfl
  hcomp := compose N (cells N).hLeft (cells N).hRight fun x => congrArg DegreeCategory.val x.eq
  hcomp_source := hom_ext fun _ => rfl
  hcomp_target := hom_ext fun _ => rfl
  id₂ := 𝟙 _
  id₂_source := rfl
  id₂_target := rfl
  vcomp := (cells N).vUpper
  vcomp_source := rfl
  vcomp_target := hom_ext fun x => congrArg DegreeCategory.val x.eq
  whiskerR := compose N (Graded.rCell (cells N)) (Graded.rArrow (cells N)) fun x =>
    congrArg DegreeCategory.val x.eq
  whiskerR_source := hom_ext fun _ => rfl
  whiskerR_target := hom_ext fun _ => rfl
  whiskerL := compose N (Graded.lArrow (cells N)) (Graded.lCell (cells N)) fun x =>
    congrArg DegreeCategory.val x.eq
  whiskerL_source := hom_ext fun _ => rfl
  whiskerL_target := hom_ext fun _ => rfl
  leftId := 𝟙 _
  leftId_source := hom_ext fun _ => rfl
  leftId_target := rfl
  rightId := 𝟙 _
  rightId_source := hom_ext fun _ => rfl
  rightId_target := rfl

/-- An isomorphism of elements is an equality. -/
theorem isEqToHom_element {a b : (cells N).C₀.carrier} (f : a ⟶ b) : IsEqToHom f :=
  ⟨DegreeCategory.ext f.down, Subsingleton.elim _ _⟩

/-- An isomorphism of ordered pairs is an equality. -/
theorem isEqToHom_pair {a b : (cells N).C₁.carrier} (f : a ⟶ b) : IsEqToHom f :=
  ⟨DegreeCategory.ext (Subtype.ext f.down), Subsingleton.elim _ _⟩

/-- The structure isomorphisms are equalities. -/
abbrev transformations : Transformations smc.{0, 0} where
  toOperations := operations N
  topId _ := iso rfl
  bottomId _ := iso rfl
  vassoc _ _ _ _ _ := iso rfl
  expandR _ _ _ := iso rfl
  expandL _ _ _ := iso rfl
  topId_source _ := isEqToHom_pair N _
  topId_target _ := isEqToHom_pair N _
  bottomId_source _ := isEqToHom_pair N _
  bottomId_target _ := isEqToHom_pair N _
  vassoc_source _ _ _ _ _ := isEqToHom_pair N _
  vassoc_target _ _ _ _ _ := isEqToHom_pair N _
  expandR_source _ _ _ := isEqToHom_pair N _
  expandR_target _ _ _ := isEqToHom_pair N _
  expandL_source _ _ _ := isEqToHom_pair N _
  expandL_target _ _ _ := isEqToHom_pair N _
  topId_isTwoIso := isTwoIso
  bottomId_isTwoIso := isTwoIso
  vassoc_isTwoIso := isTwoIso
  expandR_isTwoIso := isTwoIso
  expandL_isTwoIso := isTwoIso
  dewhiskerR _ _ _ _ _ := iso rfl
  dewhiskerL _ _ _ _ _ := iso rfl
  switch _ _ _ := iso rfl
  dewhiskerR_source _ _ _ _ _ := isEqToHom_pair N _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_pair N _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_pair N _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_pair N _
  switch_source _ _ _ := isEqToHom_pair N _
  switch_target _ _ _ := isEqToHom_pair N _
  dewhiskerR_isTwoIso := isTwoIso
  dewhiskerL_isTwoIso := isTwoIso
  switch_isTwoIso := isTwoIso
  whiskerAssocR _ _ _ _ _ := iso rfl
  whiskerAssocL _ _ _ _ _ := iso rfl
  whiskerAssocM _ _ _ _ _ := iso rfl
  hassoc _ _ _ _ _ := iso rfl
  hassoc_source _ _ _ _ _ := isEqToHom_element N _
  hassoc_target _ _ _ _ _ := isEqToHom_element N _
  whiskerAssocR_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_isTwoIso := isTwoIso
  whiskerAssocL_isTwoIso := isTwoIso
  whiskerAssocM_isTwoIso := isTwoIso
  hassoc_isTwoIso := isTwoIso
  passL _ := iso rfl
  passR _ := iso rfl
  swap _ := iso rfl
  idExpandL _ _ _ := iso rfl
  idExpandR _ _ _ := iso rfl
  flip _ _ _ := iso rfl
  passL_source _ := isEqToHom_pair N _
  passL_target _ := isEqToHom_pair N _
  passR_source _ := isEqToHom_pair N _
  passR_target _ := isEqToHom_pair N _
  swap_source _ := isEqToHom_pair N _
  swap_target _ := isEqToHom_pair N _
  idExpandL_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandL_target _ _ _ := isEqToHom_pair N _
  idExpandR_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandR_target _ _ _ := isEqToHom_pair N _
  flip_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  flip_target _ _ _ := isEqToHom_pair N _
  passL_isTwoIso := isTwoIso
  passR_isTwoIso := isTwoIso
  swap_isTwoIso := isTwoIso
  idExpandL_isTwoIso := isTwoIso
  idExpandR_isTwoIso := isTwoIso
  flip_isTwoIso := isTwoIso

end FurtherNotions.OrderedPairs
