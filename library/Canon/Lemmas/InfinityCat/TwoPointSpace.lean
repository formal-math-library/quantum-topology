import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.Basepoint
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.CodiscreteMaps

/-!
# A contractible space with two points

The codiscrete simplicial set on two labels is a contractible Kan complex with two
vertices.  As an object of the `∞`-category of spaces it is terminal and differs from the point,
so it tells apart functors to spaces that agree only up to equivalence.

## Main results

* `TwoPointSpace.isHomTerminal_space`: it is terminal.
* `TwoPointSpace.space_ne_pt`: it is not the point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace TwoPointSpace

/-- The Kan complex with two vertices and one simplex on each list of vertices. -/
def kan : Kan.{u} :=
  ⟨codisc (ULift.{u} Bool), codisc.kanComplex _⟩

/-- The inclusion of a vertex is a homotopy equivalence. -/
def inclusion : ptK.{u} ⟶ kan.{u} :=
  ObjectProperty.homMk (codisc.ofVertices _ fun _ ↦ ⟨true⟩)

/-- The inclusion is a homotopy equivalence. -/
theorem isHomotopyEquivalence_inclusion :
    InfinityCat.IsHomotopyEquivalence inclusion.{u}.hom := by
  refine ⟨(toPtK kan.{u}).hom, ⟨?_⟩, ⟨codisc.homotopy _ _⟩⟩
  have e : inclusion.{u}.hom ≫ (toPtK kan.{u}).hom = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  exact SSet.RelativeMorphism.Homotopy.refl _

/-- The two point space, as an object of the `∞`-category of spaces. -/
def space : infinityCategoryOfSpaces.{u} _⦋0⦌ :=
  (infinityCategoryOfSpaces.{u}).δ 0
    ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ inclusion.{u}))

/-- The Kan complex of `space`. -/
theorem space_obj : space.{u}.obj ⟨⟨0⟩⟩ = kan.{u} := rfl

/-- The space with two points is terminal. -/
theorem isHomTerminal_space : IsHomTerminal infinityCategoryOfSpaces.{u} space.{u} := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have hpt : InfinityCat.IsStronglyFinal (X := infinityCategoryOfSpaces.{u})
      ((infinityCategoryOfSpaces.{u}).δ 1
        ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ inclusion.{u}))) := by
    refine (InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 ?_
    exact (congrArg (IsHomTerminal infinityCategoryOfSpaces.{u}) (vertex_ext _ pt.{u} rfl)).mpr
      isHomTerminal_pt
  obtain ⟨I⟩ := InfinityCat.isInvertibleEdge_ofNerve inclusion.{u} isHomotopyEquivalence_inclusion
  exact (InfinityCat.isStronglyFinal_iff_isHomTerminal _).1
    (InfinityCat.isStronglyFinal_of_isInvertibleEdge hpt
      (⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ :
        InfinityCat.IsInvertibleEdge (Edge.mk _ rfl rfl)))

/-- The space with two points is not the point. -/
theorem space_ne_pt : space.{u} ≠ pt.{u} := fun h ↦ by
  have e : kan.{u}.obj = ptK.{u}.obj :=
    congrArg (fun v : infinityCategoryOfSpaces.{u} _⦋0⦌ ↦ (v.obj ⟨⟨0⟩⟩).obj) h
  have hs : ∀ {A : SSet.{u}}, A = ptK.{u}.obj → Subsingleton (A _⦋0⦌) := by
    rintro A rfl
    exact ⟨fun (a b : (Δ[0] : SSet.{u}) _⦋0⦌) ↦
      SSet.stdSimplex.ext a b fun i ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  have := hs e
  exact Bool.noConfusion (congrArg (fun v ↦ (v 0).down)
    (Subsingleton.elim (α := kan.{u}.obj _⦋0⦌) (fun _ ↦ ⟨true⟩) (fun _ ↦ ⟨false⟩)))

/-- No object of the `∞`-category of spaces is a zero object. -/
theorem not_isZeroVertex (z : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    ¬ IsZeroVertex infinityCategoryOfSpaces.{u} z := fun h ↦ by
  obtain ⟨e₁⟩ := h.1.nonempty_edge (SSet.emptyV.{u})
  have := quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨e₂⟩ := ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 h.2).nonempty_edge pt.{u}
  let f := kanComplexNerve.edgeMapOfEdge e₂ ≫ kanComplexNerve.edgeMapOfEdge e₁
  exact (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).elim

end TwoPointSpace

end
