/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.FieldTheoryResults.Dicategory
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The arrows of a monoidal category as a dicategory object

A monoidal category gives a dicategory object with one 0-cell: the 1-cells are its objects, with
isomorphisms between them, and the 2-cells are its arrows, with the commutative squares whose two
sides are invertible. The horizontal composition is the tensor product, the horizontal associator
is that of the monoidal category and the upper identities are its unitors.
-/

noncomputable section

namespace FurtherNotions.ArrowDicategory

open CategoryTheory MonoidalCategory
open FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory FieldTheoryResults.BraidedDicategory

section Cells

variable (M : Type) [Category.{0} M]

/-- The arrows of a category, with the commutative squares whose two sides are invertible. -/
abbrev Cell : Type := Comma (Core.inclusion M) (Core.inclusion M)

/-- One 0-cell, the objects as 1-cells and the arrows as 2-cells. -/
abbrev cells : Cells ConcreteTwoCategory.cat.{0, 0} where
  C₀ := point
  C₁ := category (Core M)
  C₂ := category (Cell M)
  s₀ := toPoint _
  t₀ := toPoint _
  s₁ := ⟨Comma.fst _ _, ⟨⟩⟩
  t₁ := ⟨Comma.snd _ _, ⟨⟩⟩
  target_source := toPoint_ext _ _
  target_target := toPoint_ext _ _
  isIso₀ _ := ⟨⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  isIso₁ _ := inferInstance
  fibration₁ D _ _ _ _ := ⟨D, Iso.refl D, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h D E φ ψ _ _ :=
    ⟨⟨D, E, (Core.inclusion M).map φ.inv ≫ h.hom ≫ (Core.inclusion M).map ψ.hom⟩,
      Comma.isoMk φ ψ (((Core.inclusion M).mapIso φ).hom_inv_id_assoc _), rfl, rfl,
      Category.comp_id _, Category.comp_id _⟩

end Cells

variable (M : Type) [Category.{0} M] [MonoidalCategory M]

variable {M} in
/-- A commutative square tensored with an arrow on its right. -/
theorem whiskerRight_square {a b c d e e' : M} {f : a ⟶ b} {k : b ⟶ d} {h : a ⟶ c} {g : c ⟶ d}
    (w : f ≫ k = h ≫ g) (m : e ⟶ e') : (f ⊗ₘ m) ≫ k ▷ e' = h ▷ e ≫ (g ⊗ₘ m) := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w,
    Category.comp_id, Category.id_comp]

variable {M} in
/-- A commutative square tensored with an arrow on its left. -/
theorem whiskerLeft_square {a b c d e e' : M} {f : a ⟶ b} {k : b ⟶ d} {h : a ⟶ c} {g : c ⟶ d}
    (w : f ≫ k = h ≫ g) (m : e ⟶ e') : (m ⊗ₘ f) ≫ e' ◁ k = e ◁ h ≫ (m ⊗ₘ g) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w,
    Category.comp_id, Category.id_comp]

/-- The tensor product of a pair of objects. -/
abbrev tensorPairs : (cells M).H.carrier ⥤ Core M where
  obj x := ⟨x.fst.of ⊗ x.snd.of⟩
  map f := ⟨f.fst.iso ⊗ᵢ f.snd.iso⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- The composite of two arrows. -/
abbrev compPairs : (cells M).V.carrier ⥤ Cell M where
  obj x := ⟨x.fst.left, x.snd.right,
    x.fst.hom ≫ (Core.inclusion M).map (eqToHom x.eq) ≫ x.snd.hom⟩
  map {x y} f := ⟨f.fst.left, f.snd.right, by
    have h : f.fst.right ≫ eqToHom y.eq = eqToHom x.eq ≫ f.snd.left := f.w
    rw [f.fst.w_assoc, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, f.snd.w]
    simp only [Category.assoc]⟩

/-- An arrow tensored with an object on its right. -/
abbrev rightWhiskers : (cells M).R.carrier ⥤ Cell M where
  obj x := ⟨⟨x.fst.left.of ⊗ x.snd.of⟩, ⟨x.fst.right.of ⊗ x.snd.of⟩, x.fst.hom ▷ x.snd.of⟩
  map f := ⟨⟨f.fst.left.iso ⊗ᵢ f.snd.iso⟩, ⟨f.fst.right.iso ⊗ᵢ f.snd.iso⟩,
    whiskerRight_square f.fst.w _⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- An arrow tensored with an object on its left. -/
abbrev leftWhiskers : (cells M).L.carrier ⥤ Cell M where
  obj x := ⟨⟨x.fst.of ⊗ x.snd.left.of⟩, ⟨x.fst.of ⊗ x.snd.right.of⟩, x.fst.of ◁ x.snd.hom⟩
  map f := ⟨⟨f.fst.iso ⊗ᵢ f.snd.left.iso⟩, ⟨f.fst.iso ⊗ᵢ f.snd.right.iso⟩,
    whiskerLeft_square f.snd.w _⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- The left unitor. -/
abbrev leftUnit : Core M ⥤ Cell M where
  obj D := ⟨⟨𝟙_ M ⊗ D.of⟩, D, (λ_ D.of).hom⟩
  map f := ⟨⟨Iso.refl _ ⊗ᵢ f.iso⟩, f,
    (congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _)⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- The right unitor. -/
abbrev rightUnit : Core M ⥤ Cell M where
  obj D := ⟨⟨D.of ⊗ 𝟙_ M⟩, D, (ρ_ D.of).hom⟩
  map f := ⟨⟨f.iso ⊗ᵢ Iso.refl _⟩, f,
    (congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _)⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- The identities. -/
abbrev identities : Core M ⥤ Cell M where
  obj D := ⟨D, D, 𝟙 D.of⟩
  map f := ⟨f, f, (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- The operations: tensor products, composites, whiskers and unitors. -/
abbrev operations : Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := cells M
  id₁ := ⟨(Functor.const _).obj ⟨𝟙_ M⟩, ⟨⟩⟩
  id₁_source := toPoint_ext _ _
  id₁_target := toPoint_ext _ _
  hcomp := ⟨tensorPairs M, ⟨⟩⟩
  hcomp_source := toPoint_ext _ _
  hcomp_target := toPoint_ext _ _
  id₂ := ⟨identities M, ⟨⟩⟩
  id₂_source := rfl
  id₂_target := rfl
  vcomp := ⟨compPairs M, ⟨⟩⟩
  vcomp_source := rfl
  vcomp_target := rfl
  whiskerR := ⟨rightWhiskers M, ⟨⟩⟩
  whiskerR_source := rfl
  whiskerR_target := rfl
  whiskerL := ⟨leftWhiskers M, ⟨⟩⟩
  whiskerL_source := rfl
  whiskerL_target := rfl
  leftId := ⟨leftUnit M, ⟨⟩⟩
  leftId_source := rfl
  leftId_target := rfl
  rightId := ⟨rightUnit M, ⟨⟩⟩
  rightId_source := rfl
  rightId_target := rfl

section Squares

variable {M}

omit [MonoidalCategory M] in
/-- A square with identities as its sides. -/
theorem refl_square {a b : M} {f g : a ⟶ b} (h : g = f) : 𝟙 a ≫ g = f ≫ 𝟙 b := by
  rw [h, Category.id_comp, Category.comp_id]

omit [MonoidalCategory M] in
/-- An arrow with identities on top. -/
theorem eq_id_id_comp {a b : M} (f : a ⟶ b) : f = 𝟙 a ≫ 𝟙 a ≫ f := by simp

omit [MonoidalCategory M] in
/-- An arrow with identities below. -/
theorem eq_comp_id_id {a b : M} (f : a ⟶ b) : f = f ≫ 𝟙 b ≫ 𝟙 b := by simp

omit [MonoidalCategory M] in
/-- Composites over identities are equal when the composites without them are. -/
theorem comp_id_comp {a b b' c : M} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c}
    (h : f ≫ g = f' ≫ g') : f ≫ 𝟙 b ≫ g = f' ≫ 𝟙 b' ≫ g' := by
  rw [Category.id_comp, Category.id_comp, h]

/-- A composite over equal objects tensored with an object on its right. -/
theorem comp_whiskerRight_eqToHom {a b b' c : Core M} (f : a.of ⟶ b.of) (e : b = b')
    (g : b'.of ⟶ c.of) (E : M) (e' : (⟨b.of ⊗ E⟩ : Core M) = ⟨b'.of ⊗ E⟩) :
    f ▷ E ≫ (Core.inclusion M).map (eqToHom e') ≫ g ▷ E =
      (f ≫ (Core.inclusion M).map (eqToHom e) ≫ g) ▷ E := by
  subst e
  exact (congrArg (f ▷ E ≫ ·) (Category.id_comp _)).trans ((comp_whiskerRight _ _ _).symm.trans
    (congrArg (fun k => (f ≫ k) ▷ E) (Category.id_comp _).symm))

/-- A composite over equal objects tensored with an object on its left. -/
theorem comp_whiskerLeft_eqToHom {a b b' c : Core M} (f : a.of ⟶ b.of) (e : b = b')
    (g : b'.of ⟶ c.of) (D : M) (e' : (⟨D ⊗ b.of⟩ : Core M) = ⟨D ⊗ b'.of⟩) :
    D ◁ f ≫ (Core.inclusion M).map (eqToHom e') ≫ D ◁ g =
      D ◁ (f ≫ (Core.inclusion M).map (eqToHom e) ≫ g) := by
  subst e
  exact (congrArg (D ◁ f ≫ ·) (Category.id_comp _)).trans ((whiskerLeft_comp _ _ _).symm.trans
    (congrArg (fun k => D ◁ (f ≫ k)) (Category.id_comp _).symm))

/-- The left unitor of a product. -/
theorem leftUnit_square (D E : M) :
    (α_ (𝟙_ M) D E).hom ≫ (λ_ (D ⊗ E)).hom = (λ_ D).hom ▷ E ≫ 𝟙 (D ⊗ E) := by simp

/-- The right unitor of a product. -/
theorem rightUnit_square (D E : M) :
    (α_ D E (𝟙_ M)).inv ≫ (ρ_ (D ⊗ E)).hom = D ◁ (ρ_ E).hom ≫ 𝟙 (D ⊗ E) := by simp

/-- The triangle of a monoidal category. -/
theorem triangle_square (D E : M) :
    (α_ D (𝟙_ M) E).hom ≫ D ◁ (λ_ E).hom = (ρ_ D).hom ▷ E ≫ 𝟙 (D ⊗ E) := by simp

end Squares

/-- A morphism is equal to itself up to identities. -/
theorem isEqUpTo_refl {C : Type*} [Category C] {a b : C} (f : a ⟶ b) : IsEqUpTo f f :=
  ⟨rfl, rfl, by simp⟩

variable {M} in
/-- The isomorphism of two arrows given by a commutative square of isomorphisms. -/
abbrev squareIso {h k : Cell M} (l : h.left ≅ k.left) (r : h.right ≅ k.right)
    (w : (Core.inclusion M).map l.hom ≫ k.hom = h.hom ≫ (Core.inclusion M).map r.hom) : h ≅ k where
  hom := ⟨l.hom, r.hom, w⟩
  inv := ⟨l.inv, r.inv, (Comma.isoMk l r w).inv.w⟩

/-- A morphism commutes with identities. -/
theorem comm_id {C : Type*} [Category C] {a b : C} (f : a ⟶ b) : f ≫ 𝟙 b = 𝟙 a ≫ f := by simp

/-- The structure isomorphisms. -/
abbrev transformations : Transformations ConcreteTwoCategory.cat.{0, 0} where
  toOperations := operations M
  topId h := squareIso (Iso.refl _) (Iso.refl _) (refl_square (eq_id_id_comp h.hom))
  bottomId h := squareIso (Iso.refl _) (Iso.refl _) (refl_square (eq_comp_id_id h.hom))
  vassoc h k l e e' := squareIso (Iso.refl _) (Iso.refl _)
    (refl_square (by simp only [Category.assoc]))
  expandR D E e := squareIso (Iso.refl _) (Iso.refl _) (refl_square (id_whiskerRight _ _).symm)
  expandL D E e := squareIso (Iso.refl _) (Iso.refl _) (refl_square (whiskerLeft_id _ _).symm)
  topId_source _ := ⟨rfl, rfl⟩
  topId_target _ := ⟨rfl, rfl⟩
  bottomId_source _ := ⟨rfl, rfl⟩
  bottomId_target _ := ⟨rfl, rfl⟩
  vassoc_source _ _ _ _ _ := ⟨rfl, rfl⟩
  vassoc_target _ _ _ _ _ := ⟨rfl, rfl⟩
  expandR_source _ _ _ := ⟨rfl, rfl⟩
  expandR_target _ _ _ := ⟨rfl, rfl⟩
  expandL_source _ _ _ := ⟨rfl, rfl⟩
  expandL_target _ _ _ := ⟨rfl, rfl⟩
  topId_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  bottomId_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  vassoc_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  expandR_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  expandL_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  dewhiskerR h k E e _ := squareIso (Iso.refl _) (Iso.refl _)
    (refl_square (comp_whiskerRight_eqToHom h.hom e k.hom E.of _))
  dewhiskerL D h k e _ := squareIso (Iso.refl _) (Iso.refl _)
    (refl_square (comp_whiskerLeft_eqToHom h.hom e k.hom D.of _))
  switch h k _ := squareIso (Iso.refl _) (Iso.refl _)
    (refl_square (comp_id_comp (whisker_exchange h.hom k.hom)))
  dewhiskerR_source _ _ _ _ _ := ⟨rfl, rfl⟩
  dewhiskerR_target _ _ _ _ _ := ⟨rfl, rfl⟩
  dewhiskerL_source _ _ _ _ _ := ⟨rfl, rfl⟩
  dewhiskerL_target _ _ _ _ _ := ⟨rfl, rfl⟩
  switch_source _ _ _ := ⟨rfl, rfl⟩
  switch_target _ _ _ := ⟨rfl, rfl⟩
  dewhiskerR_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  dewhiskerL_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  switch_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  whiskerAssocR h E F e e' := squareIso (Core.isoMk (α_ h.left.of E.of F.of))
    (Core.isoMk (α_ h.right.of E.of F.of)) (associator_naturality_left h.hom E.of F.of).symm
  whiskerAssocL D E k e e' := squareIso (Core.isoMk (α_ D.of E.of k.left.of))
    (Core.isoMk (α_ D.of E.of k.right.of)) (associator_naturality_right D.of E.of k.hom).symm
  whiskerAssocM D h F e e' := squareIso (Core.isoMk (α_ D.of h.left.of F.of))
    (Core.isoMk (α_ D.of h.right.of F.of)) (associator_naturality_middle D.of h.hom F.of).symm
  hassoc D E F _ _ := Core.isoMk (α_ D.of E.of F.of)
  hassoc_source _ _ _ _ _ := isEqToHom_point _
  hassoc_target _ _ _ _ _ := isEqToHom_point _
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo_refl _
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo_refl _
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo_refl _
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo_refl _
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo_refl _
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo_refl _
  whiskerAssocR_isTwoIso := isTwoIso_of_natural fun m => Comma.hom_ext _ _
    (Core.hom_ext (associator_naturality m.fst.fst.left.iso.hom m.fst.snd.iso.hom m.snd.iso.hom))
    (Core.hom_ext (associator_naturality m.fst.fst.right.iso.hom m.fst.snd.iso.hom m.snd.iso.hom))
  whiskerAssocL_isTwoIso := isTwoIso_of_natural fun m => Comma.hom_ext _ _
    (Core.hom_ext (associator_naturality m.fst.fst.iso.hom m.fst.snd.iso.hom m.snd.left.iso.hom))
    (Core.hom_ext (associator_naturality m.fst.fst.iso.hom m.fst.snd.iso.hom m.snd.right.iso.hom))
  whiskerAssocM_isTwoIso := isTwoIso_of_natural fun m => Comma.hom_ext _ _
    (Core.hom_ext (associator_naturality m.fst.fst.iso.hom m.fst.snd.left.iso.hom m.snd.iso.hom))
    (Core.hom_ext (associator_naturality m.fst.fst.iso.hom m.fst.snd.right.iso.hom m.snd.iso.hom))
  hassoc_isTwoIso := isTwoIso_of_natural fun m =>
    Core.hom_ext (associator_naturality m.fst.fst.iso.hom m.fst.snd.iso.hom m.snd.iso.hom)
  passL h := squareIso (Iso.refl _) (Iso.refl _)
    (refl_square (comp_id_comp (leftUnitor_naturality h.hom).symm))
  passR h := squareIso (Iso.refl _) (Iso.refl _)
    (refl_square (comp_id_comp (rightUnitor_naturality h.hom).symm))
  swap _ := squareIso (Iso.refl _) (Iso.refl _) (refl_square unitors_equal.symm)
  idExpandL D E _ := squareIso (Core.isoMk (α_ (𝟙_ M) D.of E.of)) (Iso.refl _)
    (leftUnit_square D.of E.of)
  idExpandR D E _ := squareIso (Core.isoMk (α_ D.of E.of (𝟙_ M)).symm) (Iso.refl _)
    (rightUnit_square D.of E.of)
  flip D E _ := squareIso (Core.isoMk (α_ D.of (𝟙_ M) E.of)) (Iso.refl _)
    (triangle_square D.of E.of)
  passL_source _ := ⟨rfl, rfl⟩
  passL_target _ := ⟨rfl, rfl⟩
  passR_source _ := ⟨rfl, rfl⟩
  passR_target _ := ⟨rfl, rfl⟩
  swap_source _ := ⟨rfl, rfl⟩
  swap_target _ := ⟨rfl, rfl⟩
  idExpandL_source _ _ _ := isEqUpTo_refl _
  idExpandL_target _ _ _ := ⟨rfl, rfl⟩
  idExpandR_source _ _ _ := isEqUpTo_refl _
  idExpandR_target _ _ _ := ⟨rfl, rfl⟩
  flip_source _ _ _ := isEqUpTo_refl _
  flip_target _ _ _ := ⟨rfl, rfl⟩
  passL_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  passR_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  swap_isTwoIso := isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _)
  idExpandL_isTwoIso := isTwoIso_of_natural fun m => Comma.hom_ext _ _
    (Core.hom_ext (associator_naturality (𝟙 (𝟙_ M)) m.fst.iso.hom m.snd.iso.hom)) (comm_id _)
  idExpandR_isTwoIso := isTwoIso_of_natural fun m => Comma.hom_ext _ _
    (Core.hom_ext (associator_inv_naturality m.fst.iso.hom m.snd.iso.hom (𝟙 (𝟙_ M)))) (comm_id _)
  flip_isTwoIso := isTwoIso_of_natural fun m => Comma.hom_ext _ _
    (Core.hom_ext (associator_naturality m.fst.iso.hom (𝟙 (𝟙_ M)) m.snd.iso.hom)) (comm_id _)

section Coherence

variable {M}

/-- An associator composed with its inverse around an identity. -/
theorem associator_id_inv (a b c : M) :
    (α_ a b c).hom ≫ a ◁ 𝟙 (b ⊗ c) ≫ (α_ a b c).inv = 𝟙 ((a ⊗ b) ⊗ c) := by simp

/-- The inverse of an associator composed with it around an identity. -/
theorem associator_inv_id (a b c : M) :
    (α_ a b c).inv ≫ 𝟙 (a ⊗ b) ▷ c ≫ (α_ a b c).hom = 𝟙 (a ⊗ b ⊗ c) := by simp

/-- The pentagon of three objects and the unit. -/
theorem pentagon_unit (a b c : M) :
    (α_ (𝟙_ M) a b).hom ▷ c ≫ (α_ (𝟙_ M) (a ⊗ b) c).hom ≫ (λ_ ((a ⊗ b) ⊗ c)).hom ≫
      (α_ a b c).hom ≫ (λ_ (a ⊗ b ⊗ c)).inv =
        (α_ (𝟙_ M ⊗ a) b c).hom ≫ (α_ (𝟙_ M) a (b ⊗ c)).hom := by monoidal

/-- Composites of identities are equal. -/
theorem comp_ids {C : Type*} [Category C] (a : C) : (𝟙 a ≫ 𝟙 a ≫ 𝟙 a ≫ 𝟙 a ≫ 𝟙 a) ≫ 𝟙 a =
    𝟙 a ≫ 𝟙 a ≫ 𝟙 a ≫ 𝟙 a := by simp

end Coherence

set_option maxHeartbeats 4000000 in
/-- **All the coherence axioms hold**: the two sides of each diagram are commutative squares with
the same sides, by the coherence of the monoidal category. -/
theorem coherence :
    VerticalCoherence (transformations M) ∧ CompositionCoherence (transformations M) ∧
      AssociatorCoherence (transformations M) ∧ PentagonCoherence (transformations M) ∧
      PassCoherence (transformations M) ∧ SwitchIdentityCoherence (transformations M) ∧
      IdentityExpansionCoherence (transformations M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    constructor
    all_goals
      repeat intro
      first
        | refine Comma.hom_ext _ _ (Core.hom_ext ?_) (Core.hom_ext ?_)
        | refine Core.hom_ext ?_
      all_goals
        dsimp only [Agree, glue, Operations.mapRLeft, Operations.mapLRight, Operations.mapVLeft,
          Operations.mapVRight, Operations.mapRRight, Operations.mapLLeft, Operations.mapHLeft,
          Operations.mapHRight, Operations.mapV, Operations.mapR, Operations.mapL, Operations.src₁,
          Operations.tgt₁, transformations, operations, cells, Comma.comp_left, Comma.comp_right,
          Iso.trans_hom, eqToIso.hom, coreCategory_comp_iso, Functor.mapIso_hom,
          StrictPullback.isoMk_hom_fst, StrictPullback.isoMk_hom_snd, squareIso, Iso.refl_hom,
          Core.isoMk_hom_iso]
        simp
        try first
          | rfl
          | exact Iso.inv_hom_id _
          | exact Iso.hom_inv_id _
          | exact whiskerLeft_id _ _
          | exact associator_id_inv _ _ _
          | exact associator_inv_id _ _ _
          | exact pentagon_unit _ _ _

variable {M} in
/-- The inverses of a family of invertible arrows. -/
abbrev inverses (u : Core M ⥤ Cell M) (h : ∀ D, IsIso (u.obj D).hom) : Core M ⥤ Cell M where
  obj D := ⟨(u.obj D).right, (u.obj D).left, inv (u.obj D).hom⟩
  map f := ⟨(u.map f).right, (u.map f).left, by
    rw [IsIso.eq_inv_comp, ← (u.map f).w_assoc, IsIso.hom_inv_id, Category.comp_id]⟩

variable {M} in
/-- A family of invertible arrows is invertible. -/
theorem isInvertibleFamily (u : Core M ⥤ Cell M) (h : ∀ D, IsIso (u.obj D).hom) :
    IsInvertibleFamily (transformations M) ⟨u, ⟨⟩⟩ := by
  refine ⟨⟨inverses u h, ⟨⟩⟩, rfl, rfl,
    fun D => squareIso (Iso.refl _) (Iso.refl _) (refl_square ?_),
    fun D => squareIso (Iso.refl _) (Iso.refl _) (refl_square ?_),
    isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _),
    isTwoIso_of_natural fun _ => Comma.hom_ext _ _ (comm_id _) (comm_id _),
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun D => ⟨Comma.hom_ext _ _ ?_ ?_, Comma.hom_ext _ _ ?_ ?_⟩⟩
  · exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (@IsIso.hom_inv_id _ _ _ _ _ (h D))).symm
  · exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (@IsIso.inv_hom_id _ _ _ _ _ (h D))).symm
  all_goals exact comp_ids _

/-- **The arrows of a monoidal category as a dicategory object** of categories. -/
def dicategory : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := transformations M
  leftId_invertible := isInvertibleFamily (leftUnit M) fun D => (λ_ D.of).isIso_hom
  rightId_invertible := isInvertibleFamily (rightUnit M) fun D => (ρ_ D.of).isIso_hom
  vertical := (coherence M).1
  composition := (coherence M).2.1
  associator := (coherence M).2.2.1
  pentagon := (coherence M).2.2.2.1
  pass := (coherence M).2.2.2.2.1
  switchIdentity := (coherence M).2.2.2.2.2.1
  identityExpansion := (coherence M).2.2.2.2.2.2

variable {M} (a b c : M)

/-- The horizontal associator is the associator of the monoidal category. -/
theorem dicategory_hassoc :
    ((dicategory M).hassoc ⟨a⟩ ⟨b⟩ ⟨c⟩ rfl rfl).hom.iso = α_ a b c := rfl

/-- The upper left identity is the left unitor. -/
theorem dicategory_leftIdCell :
    (dicategory M).leftIdCell ⟨a⟩ = ⟨⟨𝟙_ M ⊗ a⟩, ⟨a⟩, (λ_ a).hom⟩ := rfl

/-- The upper right identity is the right unitor. -/
theorem dicategory_rightIdCell :
    (dicategory M).rightIdCell ⟨a⟩ = ⟨⟨a ⊗ 𝟙_ M⟩, ⟨a⟩, (ρ_ a).hom⟩ := rfl

/-- The upper side of the flip is the associator with the unit in the middle. -/
theorem dicategory_flip_left :
    ((dicategory M).flip ⟨a⟩ ⟨b⟩ rfl).hom.left.iso = α_ a (𝟙_ M) b := rfl

end FurtherNotions.ArrowDicategory
