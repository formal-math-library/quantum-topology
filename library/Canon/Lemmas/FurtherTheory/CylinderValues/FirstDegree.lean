/-
Series without diagrams with exactly one trivalent vertex.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.CircleFreeValue
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.InternalDegree
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutPart
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutReduction

/-!
# Series without diagrams with exactly one vertex

A series without part of internal degree one is its struts and diagrams with at least two vertices.
Products and changes of colours of such series are such series.

## Main results

* `FurtherTheory.CylinderValues.iDegreePart_one_eq_zero_iff`.
* `FurtherTheory.CylinderValues.iDegreePart_one_mul`.
* `FurtherTheory.CylinderValues.iDegreePart_one_prod`.
* `FurtherTheory.CylinderValues.iDegreePart_recolour`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations Jacobi
open JacobiSeries (iDegreePart iFilter sPart recolour)

variable {C C' : Type}

/-- Diagrams with at least two vertices have no part with one. -/
theorem iDegreePart_one_of_mem_iFilter {x : JacobiSeries ℚ C} (h : x ∈ iFilter ℚ C 2) :
    iDegreePart ℚ C 1 x = 0 := by
  simp only [iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at h
  exact h 1 (by norm_num)

/-- Struts have no part of internal degree one. -/
theorem iDegreePart_one_sPart (x : JacobiSeries ℚ C) :
    iDegreePart ℚ C 1 (sPart ℚ C x) = 0 := by
  rw [← iDegreePart_zero_eq_sPart]
  refine GradedCompletion.ext fun d => ?_
  rw [iDegreePart, iDegreePart, GradedCompletion.component_mapL, GradedCompletion.component_mapL,
    map_zero]
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 1)).comp
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 0)))
    (g := 0) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
  classical
  rw [LinearMap.comp_apply, DiagramSpace.keep_of, LinearMap.zero_apply]
  split_ifs with h
  · rw [DiagramSpace.keep_of, if_neg (by omega)]
  · exact map_zero _

/-- Struts are their own struts. -/
theorem sPart_sPart (x : JacobiSeries ℚ C) : sPart ℚ C (sPart ℚ C x) = sPart ℚ C x := by
  refine GradedCompletion.ext fun d => ?_
  rw [sPart, GradedCompletion.component_mapL, GradedCompletion.component_mapL]
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable).comp
      (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
  classical
  rw [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs with h
  · rw [DiagramSpace.keep_of, if_pos h]
  · exact map_zero _

/-- **Without part of internal degree one** a series is its struts and diagrams with at least two
vertices. -/
theorem iDegreePart_one_eq_zero_iff {x : JacobiSeries ℚ C} :
    iDegreePart ℚ C 1 x = 0 ↔ x - sPart ℚ C x ∈ iFilter ℚ C 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
    intro m hm
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · rw [iDegreePart_zero_eq_sPart, map_sub, sPart_sPart, sub_self]
    · rw [map_sub, h, iDegreePart_one_sPart, sub_self]
  · have := iDegreePart_one_of_mem_iFilter h
    rwa [map_sub, iDegreePart_one_sPart, sub_zero] at this

/-- **Products** of series without part of internal degree one have none. -/
theorem iDegreePart_one_mul {x y : JacobiSeries ℚ C} (hx : iDegreePart ℚ C 1 x = 0)
    (hy : iDegreePart ℚ C 1 y = 0) : iDegreePart ℚ C 1 (x * y) = 0 := by
  rw [iDegreePart_one_eq_zero_iff] at hx hy ⊢
  have h0 : ∀ z : JacobiSeries ℚ C, z ∈ iFilter ℚ C 0 := fun z => by simp [iFilter]
  rw [LMOExamples.sPart_mul, show x * y - sPart ℚ C x * sPart ℚ C y =
    (x - sPart ℚ C x) * y + sPart ℚ C x * (y - sPart ℚ C y) by ring]
  exact add_mem (JacobiSeries.iFilter_mul (b := 0) hx (h0 y))
    (by simpa using JacobiSeries.iFilter_mul (a := 0) (h0 (sPart ℚ C x)) hy)

/-- Finite products of series without part of internal degree one have none. -/
theorem iDegreePart_one_prod {ι : Type*} (s : Finset ι) (x : ι → JacobiSeries ℚ C)
    (hx : ∀ i ∈ s, iDegreePart ℚ C 1 (x i) = 0) : iDegreePart ℚ C 1 (∏ i ∈ s, x i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← sPart_eq_one_of_substantial (JacobiSeries.one_mem_substantial _)
      GradedCompletion.component_zero_one]
    exact iDegreePart_one_sPart 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact iDegreePart_one_mul (hx a (Finset.mem_insert_self a s))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

/-- A change of colours keeps the internal degree. -/
theorem iDegreePart_recolour (m : ℕ) (u : C → C') (x : JacobiSeries ℚ C) :
    iDegreePart ℚ C' m (recolour ℚ u x) = recolour ℚ u (iDegreePart ℚ C m x) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [iDegreePart, recolour, GradedCompletion.component_mapL, GradedCompletion.component_map,
    keep_vertexCount_recolour]

end FurtherTheory.CylinderValues

end
