/-
The Euler structures of spiders in the line over the circle.
-/
import Canon.Lemmas.EulerStructure.CircleArc
import Canon.Lemmas.EulerStructure.Prod
import Canon.Published2.EulerStructure.Spider

/-!
# Spiders in the line over the circle

The line is a covering of the circle with one vertex and one edge.  A spider in the line with one
foot at an integer `m` and one in the interval `(0, 1)` represents the Euler structure of the
segment from a point of this interval to `m`.

## Main results

* `Published2.EulerStructure.Spider.isQuotient_circle`: the Euler chain of such a spider.
-/

open Set Topology Topology.CWComplex AlgebraicTopology UnitAddCircle

namespace Published2.EulerStructure.Spider

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- The projection of the line sends an integer to the vertex and the interval `(0, 1)` into the
edge of the circle. -/
theorem mapsTo_openCell_circle (m : ℤ) (c : Σ k, RelCWComplex.cell (univ : Set UnitAddCircle) k) :
    MapsTo coeMap (if c.1 = 0 then {(m : ℝ)} else Ioo (0 : ℝ) 1)
      (RelCWComplex.openCell c.1 c.2) := by
  obtain ⟨_ | _ | k, i⟩ := c
  · rintro _ rfl
    rw [openCell_vertex]
    exact coe_intCast m
  · intro x hx
    rw [openCell_edge]
    exact coe_ne_zero_of_mem_Ioo hx
  · exact i.elim

/-- The Euler chain of a spider in the line with feet at the integer `m` and in the interval
`(0, 1)` has trivial quotient by the Euler chain of the segment from a point `t` of the interval to
`m`. -/
theorem isQuotient_circle (m : ℤ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (s : Spider fun c : Σ k, RelCWComplex.cell (univ : Set UnitAddCircle) k =>
      if c.1 = 0 then {(m : ℝ)} else Ioo (0 : ℝ) 1) :
    (s.toEulerChain coeMap (mapsTo_openCell_circle m) signedCellSum_one_circle).IsQuotient
      (arcEulerChain t ht m) 0 := by
  have h0 (c) : s.leg c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = s.body :=
    (s.leg c).source
  have h1 (c) : s.leg c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = s.foot c :=
    (s.leg c).target
  let τ (c) : C(stdSimplex ℝ (Fin 2), ℝ) :=
    (s.leg c).toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))
  -- the feet
  have hv : (s.foot ⟨0, vertex⟩ : ℝ) = m := (s.foot ⟨0, vertex⟩).2
  have he : (s.foot ⟨1, edge⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := (s.foot ⟨1, edge⟩).2
  set b : ℝ := (s.foot ⟨1, edge⟩).1
  -- the paths: constant in the vertex, along the edge to `t`
  let γ : (Σ k, RelCWComplex.cell (univ : Set UnitAddCircle) k) →
      C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
    fun c => match c with
      | ⟨0, _⟩ => coeMap.comp (ContinuousMap.const _ (m : ℝ))
      | ⟨1, _⟩ => coeMap.comp (segment b t)
      | ⟨_ + 2, i⟩ => i.elim
  -- the closed chain in the line
  have hc : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ)).d 1 0).hom
        (simplexChain (τ ⟨0, vertex⟩) - simplexChain (τ ⟨1, edge⟩) - simplexChain (segment t m) +
          (simplexChain (ContinuousMap.const _ (m : ℝ)) - simplexChain (segment b t))) = 0 := by
    have e0 (c) : τ c (stdSimplex.vertex 0) = s.body := h0 c
    have e1 : τ ⟨0, vertex⟩ (stdSimplex.vertex 1) = m := (h1 _).trans hv
    have e2 : τ ⟨1, edge⟩ (stdSimplex.vertex 1) = b := h1 _
    simp only [map_add, map_sub, d_simplexChain_one, ContinuousMap.const_apply, segment_vertex_zero,
      segment_vertex_one, e0, e1, e2]
    abel
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace coeMap _ hc
  simp only [map_add, map_sub, map_simplexChain] at hw
  -- its projection is the chain of the quotient
  have hq : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 2 1).hom w =
        (s.toEulerChain coeMap (mapsTo_openCell_circle m) signedCellSum_one_circle).chain -
          (arcEulerChain t ht m).chain + signedCellSum fun c => simplexChain (γ c) := by
    have hs : (s.toEulerChain coeMap (mapsTo_openCell_circle m) signedCellSum_one_circle).chain =
        simplexChain (coeMap.comp (τ ⟨0, vertex⟩)) - simplexChain (coeMap.comp (τ ⟨1, edge⟩)) :=
      signedCellSum_eq _
    rw [hw, hs, signedCellSum_eq]
    rfl
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero (singularChainComplexB ℤ UnitAddCircle) 0
    (((singularChainComplexB ℤ UnitAddCircle).d 2 1).hom w)
    (congrArg (fun f => f.hom w) ((singularChainComplexB ℤ UnitAddCircle).d_comp_d 2 1 0))
  refine ⟨γ, ?_, ?_, ?_, z, hz.trans hq, (Torsion.homologyπ_eq_zero_iff _ 1 z).2 ⟨w, hz.symm⟩⟩
  · rintro ⟨_ | _ | k, i⟩
    · rintro _ ⟨u, rfl⟩
      exact mapsTo_openCell_circle m ⟨0, i⟩ rfl
    · rw [eq_edge i]
      exact range_coeMap_comp_segment_subset he ht
    · exact i.elim
  · rintro ⟨_ | _ | k, i⟩
    · rw [eq_vertex i]
      exact congrArg coeMap hv.symm
    · rw [eq_edge i]
      exact congrArg coeMap (segment_vertex_zero b t)
    · exact i.elim
  · rintro ⟨_ | _ | k, i⟩
    · exact coe_intCast m
    · exact congrArg coeMap (segment_vertex_one b t)
    · exact i.elim

end Published2.EulerStructure.Spider
