/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Products of stacks and line bundles on them

Two maps of stacks over a base make their source the product of the targets if any two objects of
the targets have a pair, over the product of their bases. Sections of line bundles have inverse
images along maps of stacks.

## Main definitions

* `AlgebraicGeometry.StackModule.alongSection`: inverse images of sections along a map of stacks.
* `AlgebraicGeometry.IsProductStack h₁ h₂`: a stack is the product of two stacks.
* `AlgebraicGeometry.IsSmoothCover p x`: smooth charts of a stack over a field.
* `AlgebraicGeometry.IsCoveredByAffineSpaces p o`: the charts map to affine spaces through `o`.
* `AlgebraicGeometry.StackModule.IsTrivialOver M F o`: a line bundle that is trivial on a fibre.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry

section Along

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {Z : Type w'}
  [Category.{v'} Z] {q : Z ⥤ Over B} {F : Z ⥤ Y} (h : F ⋙ p = q)

/-- The map of bases of a map `f : F z ⟶ a`, for a map `F` of stacks over `B`. -/
def baseAlong {z : Z} {a : Y} (f : F.obj z ⟶ a) : q.obj z ⟶ p.obj a :=
  eqToHom (Functor.congr_obj h z).symm ≫ p.map f

/-- The map of bases of a composite with a map on the left. -/
theorem baseAlong_map_comp {z' z : Z} {a : Y} (m : z' ⟶ z) (f : F.obj z ⟶ a) :
    baseAlong h (F.map m ≫ f) = q.map m ≫ baseAlong h f := by
  subst h
  simp [baseAlong]

/-- The map of bases of a composite with a map on the right. -/
theorem baseAlong_comp {z : Z} {a b : Y} (f : F.obj z ⟶ a) (g : a ⟶ b) :
    baseAlong h (f ≫ g) = baseAlong h f ≫ p.map g := by
  simp [baseAlong]

namespace StackModule

variable (L : StackModule p)

/-- The inverse image of a section along a map `f : F z ⟶ a`, for a map `F` of stacks over `B`. -/
def alongSection {z : Z} {a : Y} (f : F.obj z ⟶ a) (s : Γ(L.obj a, ⊤)) :
    Γ((L.pullbackAlong F h).obj z, ⊤) := by
  subst h
  exact restrictSection L f s

variable {L} (hL : L.IsLineBundle) {z' z : Z} {a b : Y}

include hL

/-- The inverse image of an inverse image in the source. -/
theorem restrictSection_alongSection (m : z' ⟶ z) (f : F.obj z ⟶ a) (s : Γ(L.obj a, ⊤)) :
    restrictSection (L.pullbackAlong F h) m (L.alongSection h f s) =
      L.alongSection h (F.map m ≫ f) s := by
  subst h
  exact (restrictSection_comp (F.map m) hL f s).symm

/-- The inverse image of an inverse image in the target. -/
theorem alongSection_comp (f : F.obj z ⟶ a) (g : a ⟶ b) (s : Γ(L.obj b, ⊤)) :
    L.alongSection h (f ≫ g) s = L.alongSection h f (restrictSection L g s) := by
  subst h
  exact restrictSection_comp f hL g s

/-- Inverse images of generators are generators. -/
theorem isGenerator_alongSection (f : F.obj z ⟶ a) {s : Γ(L.obj a, ⊤)}
    (hs : IsGenerator (L.obj a) s) :
    IsGenerator ((L.pullbackAlong F h).obj z) (L.alongSection h f s) := by
  subst h
  exact isGenerator_restrictSection hL f hs

end StackModule

end Along

section Charts

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  (p : Y ⥤ Over (Spec (CommRingCat.of k)))

/-- Smooth charts that cover a stack over a field, with smooth sources. -/
structure IsSmoothCover {I : Type u} (x : I → Y) : Prop where
  isSchematicAt (i : I) : p.IsSchematicAt @Smooth (x i)
  smooth (i : I) : Smooth (p.obj (x i)).hom
  exists_hom (t : Y) (s : (p.obj t).left) :
    ∃ (i : I) (c : Y) (_ : c ⟶ x i) (g : c ⟶ t), s ∈ Set.range (p.map g).left

/-- A stack is **covered by affine spaces** through a point `o` if it has smooth charts, each of
which maps to an object over an affine space that contains `o`. -/
def IsCoveredByAffineSpaces (o : Y) : Prop :=
  IsIso (p.obj o).hom ∧ ∃ (I : Type u) (x : I → Y), IsSmoothCover p x ∧ ∀ i, ∃ (n : ℕ) (z : Y)
    (_ : p.obj z ≅ (Spec (.of (MvPolynomial (Fin n) k))).asOver (Spec (.of k))) (_ : x i ⟶ z),
      Nonempty (o ⟶ z)

end Charts

section Pair

variable {B : Scheme.{u}} {Y Y₁ Y₂ : Type w} [Category.{v} Y] [Category.{v} Y₁] [Category.{v} Y₂]
  {p : Y ⥤ Over B} {p₁ : Y₁ ⥤ Over B} {p₂ : Y₂ ⥤ Over B} {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂}
  (h₁ : F₁ ⋙ p₁ = p) (h₂ : F₂ ⋙ p₂ = p)

/-- The object `x` with the maps `q₁`, `q₂` is the **pair** of `a₁` and `a₂`, over the product of
their bases. -/
structure IsPair {a₁ : Y₁} {a₂ : Y₂} {x : Y} (q₁ : F₁.obj x ⟶ a₁) (q₂ : F₂.obj x ⟶ a₂) : Prop where
  nonempty_isLimit : Nonempty (IsLimit (BinaryFan.mk (baseAlong h₁ q₁) (baseAlong h₂ q₂)))
  existsUnique_hom {b : Y} (m₁ : F₁.obj b ⟶ a₁) (m₂ : F₂.obj b ⟶ a₂) :
    ∃! m : b ⟶ x, F₁.map m ≫ q₁ = m₁ ∧ F₂.map m ≫ q₂ = m₂

/-- The maps `F₁` and `F₂` make a stack the **product** of two stacks: any two objects have a
pair. -/
def IsProductStack : Prop :=
  ∀ (a₁ : Y₁) (a₂ : Y₂), ∃ (x : Y) (q₁ : F₁.obj x ⟶ a₁) (q₂ : F₂.obj x ⟶ a₂), IsPair h₁ h₂ q₁ q₂

/-- The line bundle `M` is **trivial over** the object `o` along the map `F` of stacks: it has
generators at the objects `y` with a map `F y ⟶ o`, compatible with the maps. -/
def StackModule.IsTrivialOver (M : StackModule p) (F : Y ⥤ Y₁) (o : Y₁) : Prop :=
  ∃ e : ∀ y, (F.obj y ⟶ o) → Γ(M.obj y, ⊤), (∀ y f, IsGenerator (M.obj y) (e y f)) ∧
    ∀ {y' y : Y} (m : y' ⟶ y) (f : F.obj y ⟶ o), restrictSection M m (e y f) = e y' (F.map m ≫ f)

end Pair

end AlgebraicGeometry

end
