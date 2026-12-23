import Canon.Lemmas.Links2.Proofs.EulerStructure.Carrier
import Canon.Lemmas.Links2.Proofs.EulerStructure.Spider
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.Lifts
import Canon.Published2.EulerStructure.Subdivision

/-!
# Spiders of a subdivision

`Canon.CellularSubdivision.refineSpider` continues the arcs of a spider inside the old cells to the
centres of the cells of a subdivision. It is the official subdivision of a spider.
-/

open Topology Topology.CWComplex

noncomputable section

namespace Published2.Links.EulerStructure

open Published2.EulerStructure (Spider)

variable {X : Type} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)] (X' : Canon.CellularSubdivision X)

/-- The official subdivision of a spider, as a spider in the subdivided complex. -/
def subdivideSpider (s : Spider (openCells X)) : Spider (openCells X'.Space) :=
  s.subdivide (cellularSubdivisionEquiv cw X').2.1

/-- **The subdivision of a spider** in the proofs is the official one. -/
theorem refineSpider_ofSpider (s : Spider (openCells X))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (hX' : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X'.Space) n => (1 : ℤ)) =
      0) :
    X'.refineSpider (ofSpider s hX) = ofSpider (subdivideSpider X' s) hX' := by
  have key (b : Σ n, Canon.Cell X'.Space n) (c : Σ n, Canon.Cell X n) (hc : X'.carrier b = c)
      (γ : Path (s.foot c : X) (X'.center b)) (hγ : ∀ t, γ t ∈ openCells X c) :
      ((ofSpider s hX).arc (X'.carrier b)).trans (.mk (X'.centerSegment b)) =
        .mk ((s.leg c).trans γ) := by
    subst hc
    have h : (Path.Homotopic.Quotient.mk (Canon.cellSegment (s.foot (X'.carrier b)).2
        (Canon.cellCenter_mem_openCell _))).trans (.mk (X'.centerSegment b)) = .mk γ := by
      refine Quotient.sound (Canon.homotopic_of_mem_openCell (a := X'.carrier b) (fun t => ?_) hγ)
      rw [Path.trans_apply]
      split_ifs <;> exact Canon.cellSegment_mem _ _ _
    rw [Path.Homotopic.Quotient.mk_trans, ← h, ← Path.Homotopic.Quotient.trans_assoc]
    rfl
  show Canon.EulerSpider.mk _ _ = Canon.EulerSpider.mk _ _
  congr 1
  funext b
  let c := CellularSubdivision.carrier (cellularSubdivisionEquiv cw X').2.1 b
  have hc : X'.carrier b = c := carrier_eq X' b
  let y : openCells X c := ⟨X'.center b, hc ▸ X'.center_mem_carrier b⟩
  refine (key b c hc (Published2.EulerStructure.cellSegment cw c (s.foot c) y)
    fun t => ⟨_, (convex_ball _ _).lineMap_mem (Canon.cellCoord_mem_ball (s.foot c).2)
      (Canon.cellCoord_mem_ball y.2) t.2, rfl⟩).trans ?_
  have hb := Canon.cellCenter_mem_openCell (X := X'.Space) b
  have h1 : Path.Homotopic.Quotient.mk (Canon.cellSegment hb hb) = .refl _ :=
    Quotient.sound (Canon.homotopic_of_mem_openCell (Canon.cellSegment_mem hb hb) fun _ => hb)
  refine ((Path.Homotopic.Quotient.trans_refl _).symm.trans
    (congrArg (Path.Homotopic.Quotient.trans _) h1.symm)).trans ?_
  exact (Path.Homotopic.Quotient.mk_trans _ _).symm

end Published2.Links.EulerStructure
