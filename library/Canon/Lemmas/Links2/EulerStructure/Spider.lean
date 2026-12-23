/-
The quotient of the Euler structures of two spiders with one body.
-/
import Canon.Lemmas.EulerStructure.Spider
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Published2.EulerStructure.Spider

/-!
# The quotient of the Euler structures of two spiders

Two spiders with one body and with feet in the same cells represent Euler structures whose quotient
is the alternating sum of the homology classes of loops, one for each cell: the loop runs out along
the leg of the first spider, inside the cell to the foot of the second, and back along its leg.

## Main results

* `Published2.EulerStructure.exists_cycles_homologyπ_eq_hurewiczMap`: the loop made of three paths.
* `Published2.EulerStructure.Spider.isQuotient_toEulerChain`: the quotient of two spiders.
-/

universe u

open Topology Topology.CWComplex AlgebraicTopology

namespace Published2.EulerStructure

/-- For paths `l` from `x` to `a`, `δ` from `a` to `b` and `l'` from `x` to `b`, the chain
`l + δ - l'` is a cycle, and its homology class is the one of the loop that runs along `l` and `δ`
and back along `l'`. -/
theorem exists_cycles_homologyπ_eq_hurewiczMap {X : Type u} [TopologicalSpace X] {x a b : X}
    (l : Path x a) (δ : Path a b) (l' : Path x b) :
    ∃ z : (singularChainComplexB ℤ X).cycles 1,
      ((singularChainComplexB ℤ X).iCycles 1).hom z =
        simplexChain (l.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))) -
          simplexChain (l'.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))) +
          simplexChain (δ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))) ∧
      ((singularChainComplexB ℤ X).homologyπ 1).hom z =
        (Homology.hurewiczMap x (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (l.trans (δ.trans l'.symm))))).toAdd := by
  obtain ⟨w₁, hw₁⟩ := exists_d_eq_simplexChain_path_trans l (δ.trans l'.symm)
  obtain ⟨w₂, hw₂⟩ := exists_d_eq_simplexChain_path_trans δ l'.symm
  obtain ⟨w₃, hw₃⟩ := exists_d_eq_simplexChain_path_trans l' l'.symm
  have hl := Homology.isCycle_ofSimplex_loop (l.trans (δ.trans l'.symm))
  have hl' := Homology.isCycle_ofSimplex_loop (l'.trans l'.symm)
  -- the loop along `l'` and back is null-homologous
  have h0 : cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
      ((l'.trans l'.symm).toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) = 0 :=
    (Homology.cycleClass_ofSimplex_eq_of_homotopic ⟨Path.Homotopy.reflTransSymm l'⟩).symm.trans
      (congrArg Multiplicative.toAdd (map_one (Homology.hurewiczMap x)))
  have hd := isCycle_d ℤ (K := singularChainComplexB ℤ X) 1 (w₁ + w₂ - w₃)
  have hc := hd.add ℤ 1 (hl.sub ℤ 1 hl')
  refine ⟨((singularChainComplexB ℤ X).sc 1).moduleCatCyclesIso.inv.hom ⟨_, hc⟩,
    (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc).trans ?_,
    (cycleClass_of_isCycle ℤ 1 _ hc).symm.trans ?_⟩
  · rw [map_sub, map_add, hw₁, hw₂, hw₃]
    simp only [singularChainComplexB.ofSimplex_int]
    abel
  · rw [cycleClass_add ℤ 1 _ _ hd (hl.sub ℤ 1 hl'), cycleClass_d, zero_add,
      cycleClass_sub ℤ 1 _ _ hl hl', h0, sub_zero]
    rfl

/-- A singular 1-simplex is a path from its vertex `0` to its vertex `1`. -/
theorem exists_path_comp_eq {X : Type*} [TopologicalSpace X] (σ : C(stdSimplex ℝ (Fin 2), X))
    {a b : X} (h0 : σ (stdSimplex.vertex 0) = a) (h1 : σ (stdSimplex.vertex 1) = b) :
    ∃ γ : Path a b, γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)) = σ := by
  refine ⟨{ toContinuousMap := σ.comp (stdSimplexHomeomorphUnitInterval.symm : C(_, _))
            source' := ?_
            target' := ?_ }, ?_⟩
  · exact (congrArg σ Hurewicz.homeo_symm_zero).trans h0
  · exact (congrArg σ Hurewicz.homeo_symm_one).trans h1
  · ext t
    exact congrArg σ (stdSimplexHomeomorphUnitInterval.symm_apply_apply t)

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)] {E : Type*} [TopologicalSpace E]
  {C : (Σ n, RelCWComplex.cell (Set.univ : Set X) n) → Set E}

/-- **The quotient of two spiders.** Let two spiders have the same body `x`, and let `δ c` be a path
inside the set `C c` from the foot of the first to the foot of the second.  The quotient of their
Euler chains is the alternating sum over the cells `c` of the homology classes of the projections of
the loops that run out along the leg of the first spider, along `δ c` and back along the leg of the
second. -/
theorem Spider.isQuotient_toEulerChain (x : E) {foot foot' : ∀ c, C c}
    (leg : ∀ c, Path x (foot c : E)) (leg' : ∀ c, Path x (foot' c : E))
    (δ : ∀ c, Path (foot c : E) (foot' c : E)) (hδ : ∀ c t, δ c t ∈ C c) (p : C(E, X))
    (hp : ∀ c, Set.MapsTo p (C c) (RelCWComplex.openCell c.1 c.2))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    ((Spider.mk x foot leg).toEulerChain p hp hX).IsQuotient
      ((Spider.mk x foot' leg').toEulerChain p hp hX)
      (signedCellSum fun c => (Homology.hurewiczMap (p x) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          (((leg c).trans ((δ c).trans (leg' c).symm)).map p.continuous)))).toAdd) := by
  choose z hz hz' using fun c => exists_cycles_homologyπ_eq_hurewiczMap
    ((leg c).map p.continuous) ((δ c).map p.continuous) ((leg' c).map p.continuous)
  have h0 (c) : δ c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = foot c :=
    (δ c).source
  have h1 (c) : δ c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = foot' c :=
    (δ c).target
  refine ⟨fun c => p.comp ((δ c).toContinuousMap.comp
    (stdSimplexHomeomorphUnitInterval : C(_, _))), ?_, ?_, ?_, signedCellSum z, ?_, ?_⟩
  · rintro c _ ⟨t, rfl⟩
    exact hp c (hδ c _)
  · exact fun c => congrArg p (h0 c)
  · exact fun c => congrArg p (h1 c)
  · refine (map_signedCellSum ((singularChainComplexB ℤ X).iCycles 1).hom.toAddMonoidHom z).trans ?_
    refine (congrArg signedCellSum (funext hz)).trans ?_
    rw [signedCellSum_add, signedCellSum_sub]
    rfl
  · refine (map_signedCellSum ((singularChainComplexB ℤ X).homologyπ 1).hom.toAddMonoidHom z).trans
      (congrArg signedCellSum (funext fun c => (hz' c).trans ?_))
    rw [Path.map_trans, Path.map_trans, Path.map_symm]

end Published2.EulerStructure
