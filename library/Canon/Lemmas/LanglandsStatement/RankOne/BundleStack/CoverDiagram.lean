import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints

/-!
# The points of a curve at its two charts

Two charts of a curve and their overlap form a diagram of points of the curve over their algebras
of functions.

## Main definitions

* `LanglandsStatement.CoverVertex`: the index category, with `CoverVertex.diagram`.
* `LanglandsStatement.coverPoints C`: the diagram of points of a curve.
* `LanglandsStatement.diagramPointsMap D`: the map over animated algebras of a diagram of points.
-/

universe u v w

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)

noncomputable section

namespace LanglandsStatement

/-- The vertices of the diagram of two charts and their overlap. -/
inductive CoverVertex : Type (u + 1)
  | first | second | overlap

/-- Its arrows: identities and the restrictions to the overlap. -/
inductive CoverArrow : CoverVertex.{u} → CoverVertex.{u} → Type u
  | idFirst : CoverArrow .first .first
  | idSecond : CoverArrow .second .second
  | idOverlap : CoverArrow .overlap .overlap
  | first : CoverArrow .first .overlap
  | second : CoverArrow .second .overlap

namespace CoverArrow

instance {v w : CoverVertex.{u}} : Subsingleton (CoverArrow v w) :=
  ⟨fun f g => by cases f <;> cases g <;> rfl⟩

/-- The identities. -/
def id : ∀ v : CoverVertex.{u}, CoverArrow v v
  | .first => .idFirst
  | .second => .idSecond
  | .overlap => .idOverlap

/-- Composition. -/
def comp {a b c : CoverVertex.{u}} (f : CoverArrow a b) (g : CoverArrow b c) : CoverArrow a c := by
  cases f <;> cases g <;> constructor

instance : Category.{u} CoverVertex.{u} where
  Hom := CoverArrow
  id := CoverArrow.id
  comp := CoverArrow.comp
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

end CoverArrow

namespace CoverVertex

instance : Quiver.IsThin CoverVertex.{u} :=
  fun v w => inferInstanceAs (Subsingleton (CoverArrow v w))

/-- The restriction of the first chart to the overlap. -/
def fromFirst : CoverVertex.first.{u} ⟶ .overlap :=
  CoverArrow.first

/-- The restriction of the second chart to the overlap. -/
def fromSecond : CoverVertex.second.{u} ⟶ .overlap :=
  CoverArrow.second

section Diagram

variable {D : Type w} [Category.{v} D] {a b m : D} (f : a ⟶ m) (g : b ⟶ m)

/-- The values at the vertices. -/
abbrev value (a b m : D) : CoverVertex.{u} → D
  | .first => a
  | .second => b
  | .overlap => m

/-- The maps of values. -/
def valueMap : ∀ {v w : CoverVertex.{u}}, (v ⟶ w) → (value a b m v ⟶ value a b m w)
  | _, _, .idFirst => 𝟙 _
  | _, _, .idSecond => 𝟙 _
  | _, _, .idOverlap => 𝟙 _
  | _, _, .first => f
  | _, _, .second => g

/-- A diagram of values on two charts and on their overlap. -/
def diagram : CoverVertex.{u} ⥤ D where
  obj := value a b m
  map := valueMap f g
  map_id v := by cases v <;> rfl
  map_comp x y := by
    change CoverArrow _ _ at x y
    cases x <;> cases y <;> first
      | exact (Category.id_comp _).symm
      | exact (Category.comp_id _).symm

end Diagram

/-- All vertices come from the charts. -/
theorem nonempty_hom_or (v : CoverVertex.{u}) :
    Nonempty (first.{u} ⟶ v) ∨ Nonempty (second.{u} ⟶ v) := by
  cases v
  exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩, Or.inl ⟨fromFirst⟩]

/-- The common vertices of the charts come from the overlap. -/
theorem nonempty_hom_overlap (v : CoverVertex.{u}) (h : Nonempty (first.{u} ⟶ v))
    (h' : Nonempty (second.{u} ⟶ v)) : Nonempty (overlap.{u} ⟶ v) := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := h'
  change CoverArrow _ _ at f g
  cases f <;> cases g
  exact ⟨𝟙 _⟩

end CoverVertex

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {J : Type (u + 1)}
  [Category.{u} J] (D : J ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)

/-- The map over animated algebras of a diagram of points of a scheme. -/
def diagramPointsMap : Over.mk (nerveMap (D ⋙ CategoryOfElements.π _) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ (schemeOrdinaryPoints k).obj X :=
  Over.homMk (nerveMap D)

end Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- **The points of a curve at its two charts and their overlap.** -/
def coverPoints : CoverVertex.{u} ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  CoverVertex.diagram
    (a := Functor.elementsMk _ (CommAlgCat.of k C.toTwoChartCurve.A₀) C.ι₀)
    (b := Functor.elementsMk _ (CommAlgCat.of k C.toTwoChartCurve.A₁) C.ι₁)
    (m := Functor.elementsMk _ (CommAlgCat.of k C.toTwoChartCurve.A)
      (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀))
    (CategoryOfElements.homMk _ _ (CommAlgCat.ofHom C.toTwoChartCurve.i₀) rfl)
    (CategoryOfElements.homMk _ _ (CommAlgCat.ofHom C.toTwoChartCurve.i₁) C.isPullback_ι.w.symm)

end LanglandsStatement

end
