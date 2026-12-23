/-
The Euler characteristics of instanton knot homology from operators on the chains.
-/
import Canon.InstantonFloer.Admissible.KnotData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GradedTriangle

/-!
# Graded operators from the chains

Let the chains be the direct sum of two subspaces which the differential exchanges, and let three
endomorphisms that preserve the two subspaces commute with the differential, and with each other up
to homotopy.  Then the homology is graded modulo two and has three commuting operators.  Chain maps
which intertwine the endomorphisms up to homotopy give homomorphisms.

## Main definitions

* `FurtherProofs.InstantonKnot.ChainOperators`: the operators on the chains.
* `FurtherProofs.InstantonKnot.ChainOperators.homology`: those on the homology.

## Main results

* `FurtherProofs.InstantonKnot.ChainOperators.isHom_homologyMap`: chain maps give homomorphisms.
-/

noncomputable section

open scoped LaurentPolynomial
open InstantonFloer.Admissible Module
open FurtherProofs.AdmissibleFloer

namespace FurtherProofs.InstantonKnot

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- The chains with the parts of even and of odd degree, which the differential `D` exchanges, and
with the operators of a surface, of the point and of a second surface. -/
structure ChainOperators (D : V →ₗ[ℂ] V) where
  /-- The parts of even and of odd degree. -/
  part : ZMod 2 → Submodule ℂ V
  /-- They are complementary. -/
  isCompl : IsCompl (part 0) (part 1)
  differential_mem (p : ZMod 2) : ∀ x ∈ part p, D x ∈ part (p + 1)
  /-- The operator of the surface. -/
  surface : V →ₗ[ℂ] V
  /-- The operator of the point. -/
  point : V →ₗ[ℂ] V
  /-- The operator of the second surface. -/
  grading : V →ₗ[ℂ] V
  comp_surface : D ∘ₗ surface = surface ∘ₗ D
  comp_point : D ∘ₗ point = point ∘ₗ D
  comp_grading : D ∘ₗ grading = grading ∘ₗ D
  surface_mem (p : ZMod 2) : ∀ x ∈ part p, surface x ∈ part p
  point_mem (p : ZMod 2) : ∀ x ∈ part p, point x ∈ part p
  grading_mem (p : ZMod 2) : ∀ x ∈ part p, grading x ∈ part p
  homotopic_surface_point : Homotopic D D (surface ∘ₗ point) (point ∘ₗ surface)
  homotopic_surface_grading : Homotopic D D (surface ∘ₗ grading) (grading ∘ₗ surface)
  homotopic_point_grading : Homotopic D D (point ∘ₗ grading) (grading ∘ₗ point)

namespace ChainOperators

variable {D : V →ₗ[ℂ] V} {D' : V' →ₗ[ℂ] V'} (G : ChainOperators D) (G' : ChainOperators D')

/-- The operators on the homology. -/
def homology : GradedOperators (CyclesModBoundaries D) where
  part p := classesIn D (G.part p)
  isCompl := isCompl_classesIn G.isCompl (G.differential_mem 0) (G.differential_mem 1)
  surface := inducedEndomorphism D G.surface
  point := inducedEndomorphism D G.point
  grading := inducedEndomorphism D G.grading
  commute_surface_point :=
    commute_inducedEndomorphism G.comp_surface G.comp_point G.homotopic_surface_point
  commute_surface_grading :=
    commute_inducedEndomorphism G.comp_surface G.comp_grading G.homotopic_surface_grading
  commute_point_grading :=
    commute_inducedEndomorphism G.comp_point G.comp_grading G.homotopic_point_grading
  surface_mem p _ := inducedEndomorphism_mem_classesIn G.comp_surface (G.surface_mem p)
  point_mem p _ := inducedEndomorphism_mem_classesIn G.comp_point (G.point_mem p)
  grading_mem p _ := inducedEndomorphism_mem_classesIn G.comp_grading (G.grading_mem p)

variable {G G'}

/-- **A chain map gives a homomorphism** if it changes the degree by `α` and intertwines the
operators up to homotopy. -/
theorem isHom_homologyMap {f : V →ₗ[ℂ] V'} {α : ZMod 2} (hf : D' ∘ₗ f = f ∘ₗ D)
    (h : ∀ p, ∀ x ∈ G.part p, f x ∈ G'.part (p + α))
    (hs : Homotopic D D' (f ∘ₗ G.surface) (G'.surface ∘ₗ f))
    (hp : Homotopic D D' (f ∘ₗ G.point) (G'.point ∘ₗ f))
    (hg : Homotopic D D' (f ∘ₗ G.grading) (G'.grading ∘ₗ f)) :
    GradedOperators.IsHom G.homology G'.homology (homologyMap f hf) α where
  mem p := by
    rintro _ ⟨⟨x, hx⟩, hxp, rfl⟩
    exact ⟨⟨f x, mem_ker_of_comp_eq hf x hx⟩, h p x hxp, rfl⟩
  surface := LinearMap.congr_fun
    (homologyMap_comp_inducedEndomorphism hf G.comp_surface G'.comp_surface hs)
  point := LinearMap.congr_fun
    (homologyMap_comp_inducedEndomorphism hf G.comp_point G'.comp_point hp)
  grading := LinearMap.congr_fun
    (homologyMap_comp_inducedEndomorphism hf G.comp_grading G'.comp_grading hg)

end ChainOperators

end FurtherProofs.InstantonKnot
