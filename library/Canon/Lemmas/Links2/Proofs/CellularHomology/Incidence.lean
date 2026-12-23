import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.SimplexToCube
import Canon.Bridge.Proofs.CGP.Torsion.EulerCellCopy
import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SubcomplexChains
import Canon.Published2.CellularIncidence.Basic

/-!
# Incidence numbers of the cells of a finite CW complex

The proofs define the incidence numbers of a finite CW complex with singular chains: the boundary of
the singular simplex of an `(n + 1)`-cell is a combination of the singular simplices of the
`n`-cells, up to a boundary in the `n`-skeleton and a chain in the `(n - 1)`-skeleton, and
`Canon.cellIncidence` is the family of its coefficients.  These coefficients are the official
incidence numbers `Published2.CellularIncidence.incidenceNumber`, for every finite CW complex and
all of its cells, with the same signs.

## Main result

* `Published2.Links.CellularHomology.cellIncidence_eq_incidenceNumber`
-/

open AlgebraicTopology Set Topology Topology.RelCWComplex
open Published2.CellularIncidence (cellBasis incidenceNumber)
open Published2.Links.EulerStructure (chainEquiv chainEquiv_boundary)

namespace Published2.Links.CellularHomology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The singular chains in a subset are officially chains in this subset. -/
theorem chainEquiv_mem {A : Set X} {c : Canon.singularChains X n}
    (hc : c ∈ Canon.chainsWithin A n) : chainEquiv X n c ∈ supportedChains ℤ A n :=
  Canon.map_mem_of_mem_chainsOf (chainEquiv X n).toAddMonoidHom
    (H := (supportedChains ℤ A n).toAddSubgroup) (fun σ hσ => mem_of_eq_of_mem
      (otherComplexIso_simplexChain ℤ σ) (ofSimplex_mem_supportedChains ℤ fun x => hσ ⟨x, rfl⟩)) hc

variable [CWComplex (univ : Set X)]

/-- The singular chain of a cell. -/
theorem chainEquiv_cell (a : Canon.Cell X n) :
    chainEquiv X n
        (Canon.SingularSimplex.toChain ((Canon.cellMap n a).comp (Canon.simplexToCube n))) =
      singularChainComplexB.ofSimplex ℤ n ((cellBallMap n a).comp (stdSimplex.toClosedBall n)) := by
  rw [stdSimplex.toClosedBall_eq_simplexToCube]
  exact otherComplexIso_simplexChain ℤ _

variable [T2Space X]

/-- The singular chain of a cell is a relative cycle. -/
theorem isPairCycle_cell (a : Canon.Cell X n) :
    IsPairCycle ℤ (liftedSkeletonLT (id : X → X) univ (n + 1)) (liftedSkeletonLT id univ n) n
      (chainEquiv X n
        (Canon.SingularSimplex.toChain ((Canon.cellMap n a).comp (Canon.simplexToCube n)))) := by
  rw [chainEquiv_cell]
  exact CWComplex.isPairCycle_liftedSimplex ℤ a _ fun _ => rfl

/-- The official basis vector of a cell is the class of its singular chain. -/
theorem cellBasis_eq_pairClass (a : Canon.Cell X n) :
    cellBasis (univ : Set X) n a =
      pairClass ℤ (liftedSkeletonLT (id : X → X) univ (n + 1)) (liftedSkeletonLT id univ n)
        (liftedSkeletonLT_subset_succ id univ n) n (chainEquiv X n
          (Canon.SingularSimplex.toChain ((Canon.cellMap n a).comp (Canon.simplexToCube n)))) := by
  rw [chainEquiv_cell]
  exact (Module.Basis.mk_apply _ _ _).trans (cellClass_eq_pairClass n _)

/-- **The incidence numbers agree.** -/
theorem cellIncidence_eq_incidenceNumber [RelCWComplex.Finite (univ : Set X)]
    (b : Canon.Cell X (n + 1)) (a : Canon.Cell X n) :
    Canon.cellIncidence b a = incidenceNumber b a := by
  classical
  have := Canon.finite_cell (X := X) n
  have := Fintype.ofFinite (Canon.Cell X n)
  obtain ⟨w, hw, h⟩ := Canon.cellCongr_cellIncidence b
  have hw' : chainEquiv X (n + 1) w ∈
      supportedChains ℤ (liftedSkeletonLT (id : X → X) univ (n + 1)) (n + 1) := chainEquiv_mem hw
  have hsum : chainEquiv X n (Canon.cellSum (Canon.cellIncidence b)) =
      ∑ a, Canon.cellIncidence b a • chainEquiv X n
        (Canon.SingularSimplex.toChain ((Canon.cellMap n a).comp (Canon.simplexToCube n))) := by
    simp only [Canon.cellSum, finsum_eq_sum_of_fintype, map_sum, map_zsmul]
  have hd : (cellularChainComplexB ℤ (id : X → X) univ).d (n + 1) n (cellBasis univ (n + 1) b) =
      ∑ a, Canon.cellIncidence b a • cellBasis (univ : Set X) n a := by
    rw [cellularChainComplex_dB, cellBasis_eq_pairClass]
    refine (cellularDifferential_pairClass (isPairCycle_cell b)).trans ?_
    refine (pairClass_eq_of_sub_mem (z' := chainEquiv X n (Canon.cellSum (Canon.cellIncidence b)))
      _ hw' ?_ ?_).trans ?_
    · rw [hsum]
      exact IsPairCycle.sum _ fun a => (isPairCycle_cell a).zsmul _
    · rw [← chainEquiv_boundary, ← chainEquiv_boundary, ← map_sub, ← map_sub]
      exact chainEquiv_mem h
    · rw [hsum, pairClass_sum _ _ fun a => (isPairCycle_cell a).zsmul _]
      exact Finset.sum_congr rfl fun a _ => (pairClass_zsmul _ (isPairCycle_cell a) _).trans
        (congrArg (Canon.cellIncidence b a • ·) (cellBasis_eq_pairClass a).symm)
  rw [incidenceNumber, hd, map_sum]
  simp [Finsupp.single_apply]

end Published2.Links.CellularHomology
