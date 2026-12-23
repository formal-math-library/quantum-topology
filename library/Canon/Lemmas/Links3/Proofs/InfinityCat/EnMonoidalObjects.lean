import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Lemmas.Links3.Proofs.InfinityCat.EnAlgebraMap
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Published2.OperadicNerve.Inert
import Canon.Published3.InfinityCat.EnMonoidalDiagram
import Canon.Published3.InfinityCat.UnderlyingObject

/-!
# `E_n`-monoidal infinity-categories and the objects under their algebras

The proofs take an `E_n`-monoidal infinity-category to be a diagram of quasicategories whose Segal
maps are categorical equivalences.  The official condition on a diagram says the same.  The object
under an `E_n`-algebra is the value of its section at `([1], …, [1])` in both, and the two sources
have the same inert maps of finite pointed sets.

## Main results

* `Published3.Links.EnMonoidalObjects.isEnMonoidalDiagram_iff`: the monoidal diagrams agree.
* `Published3.Links.EnMonoidalObjects.underlyingObject_sectionMap`: the underlying objects agree.
* `Published3.Links.EnMonoidalObjects.isInert_iff`: the inert pointed maps agree.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open Canon (EnAlgebra EnMonoidalQuasicategory MultiSimplex SegalGamma)

namespace Published3.Links.EnMonoidalObjects

/-- A map of finite pointed sets is inert in the proofs exactly when it is officially inert. -/
theorem isInert_iff {X Y : SegalGamma} (f : X ⟶ Y) :
    SegalGamma.IsInert f ↔ Published2.OperadicNerve.IsInert (FinPtd.ofSegal.{u}.map f) :=
  Iff.rfl

variable {n : ℕ}

/-- A diagram on `(Δᵒᵖ)ⁿ` satisfies the official condition exactly when it is the diagram of an
`E_n`-monoidal quasicategory. -/
theorem isEnMonoidalDiagram_iff (X : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) :
    IsEnMonoidalDiagram X ↔ ∃ C : EnMonoidalQuasicategory.{u} n, C.diagram = X := by
  constructor
  · intro h
    have hq := fun k => (h.segal k).1
    refine ⟨⟨X, fun k => hq k.unop, fun k => ?_⟩, rfl⟩
    have := (h.segal k).1
    have := (h.segal k).2.1
    exact (isEquivalence_iff_isCategoricalEquivalence _).1 (h.segal k)
  · rintro ⟨C, rfl⟩
    have := C.isQuasicategory
    exact ⟨fun k => (isEquivalence_iff_isCategoricalEquivalence _).2 (C.segal k)⟩

/-- The simplex of the relative nerve that a section gives at a vertex is the value there. -/
theorem ofSectionApp_vertex {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}} {X : SSet.{0}}
    {p : X ⟶ nerve I} (s : Canon.NerveSection p F) (x : X _⦋0⦌) :
    (Canon.RelativeNerve.ofSectionApp s x : (Canon.relativeNerve F) _⦋0⦌) =
      (Canon.RelativeNerve.fibreIncl F _).app (op ⦋0⦌) (s.app x) := by
  refine Canon.RelativeNerve.ext_toFibre (ComposableArrows.ext₀ rfl) rfl ?_
  refine (Canon.RelativeNerve.map_eqToHom_map_eqToHom _ _ _).trans
    ((Canon.RelativeNerve.transport_app s (X.map_id_apply _ x) _ rfl).trans ?_)
  exact congrArg ((F.map (𝟙 _)).app _) ((F.obj _).map_id_apply _ (s.app x)).symm

/-- The official underlying object of the map of an `E_n`-algebra is its underlying object, in the
fibre over `([1], …, [1])`. -/
theorem underlyingObject_sectionMap {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (A : EnAlgebra F) :
    Published3.underlyingObject (EnAlgebras.sectionMap A.1) =
      (Canon.RelativeNerve.fibreIncl F (op (MultiSimplex.one n))).app (op ⦋0⦌)
        A.underlyingObject :=
  ofSectionApp_vertex A.1 _

end Published3.Links.EnMonoidalObjects
