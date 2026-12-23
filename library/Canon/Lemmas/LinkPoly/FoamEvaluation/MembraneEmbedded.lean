/-
Membrane foams lie in the slab.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEmbedded

/-!
# Membrane foams in space

A square step is a polygon step of thickness one, so its membrane foam is embedded in the slab.

* `GlFoam.IsSquareStep.membrane_affineIndependent`, `GlFoam.IsSquareStep.membrane_inter`: the
  triangulation is embedded.
* `GlFoam.membrane_mem_slab`, `GlFoam.membrane_lower_collar`, `GlFoam.membrane_upper_collar`: it
  is a product near the two planes of the slab, and lies between them.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- The triangles of a membrane foam are not degenerate. -/
theorem IsSquareStep.membrane_affineIndependent (h : IsSquareStep Γ Γ' P)
    (t : Fin (membraneSize Γ Γ')) : AffineIndependent ℝ (id ∘ membraneVertex Γ Γ' P t) :=
  h.isPolygonStep.affineIndependent t

/-- Two triangles of a membrane foam meet only in what their common vertices span. -/
theorem IsSquareStep.membrane_inter (h : IsSquareStep Γ Γ' P) (t t' : Fin (membraneSize Γ Γ')) :
    convexHull ℝ (Set.range (id ∘ membraneVertex Γ Γ' P t)) ∩
        convexHull ℝ (Set.range (id ∘ membraneVertex Γ Γ' P t')) ⊆
      convexHull ℝ
        (id '' (Set.range (membraneVertex Γ Γ' P t) ∩ Set.range (membraneVertex Γ Γ' P t'))) :=
  h.isPolygonStep.inter t t'

/-- The vertices are at their own places. -/
theorem membrane_injOn :
    Set.InjOn id (points (membraneVertex Γ Γ' P) : Set ((ℝ × ℝ) × ℝ)) :=
  polygon_injOn (C := quadCentre P)

/-- A membrane foam lies in the slab. -/
theorem membrane_mem_slab : ∀ v ∈ points (membraneVertex Γ Γ' P), v.2 ∈ Set.Icc (0 : ℝ) 1 :=
  polygon_mem_slab (C := quadCentre P)

/-- Near the lower plane a membrane foam is the product of the lower web with an interval. -/
theorem membrane_lower_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ.numEdges × Fin 4 → Fin (membraneSize Γ Γ'),
      (∀ e j, membraneLabel Γ Γ' (fan (e, j)) = Γ.thickness e ∧
        ∃ r, ∀ k, membraneVertex Γ Γ' P (fan (e, j)) (k + r) =
          collarFan (Γ.head e) (Γ.tail e) 0 ε j k) ∧
      ∀ t k, (membraneVertex Γ Γ' P t k).2 = 0 → t ∈ Set.range fan :=
  polygon_lower_collar (m := 1) (C := quadCentre P)

/-- Near the upper plane a membrane foam is the product of the upper web with an interval. -/
theorem membrane_upper_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ'.numEdges × Fin 4 → Fin (membraneSize Γ Γ'),
      (∀ e j, membraneLabel Γ Γ' (fan (e, j)) = Γ'.thickness e ∧
        ∃ r, ∀ k, membraneVertex Γ Γ' P (fan (e, j)) (k + r) =
          collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε) j k) ∧
      ∀ t k, (membraneVertex Γ Γ' P t k).2 = 1 → t ∈ Set.range fan :=
  polygon_upper_collar (m := 1) (C := quadCentre P)

end GlFoam
