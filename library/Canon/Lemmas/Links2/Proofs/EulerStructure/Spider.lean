import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Published2.EulerStructure.Spider

/-!
# Spiders

In the proofs on torsion a spider on a finite CW space `X` has a given body and one homotopy class
of arcs from it to the centre of each cell. Officially the legs of a spider are arcs, which end at
any points of the open cells. Moving the feet to the centres turns the official spiders into those
of the proofs, and the Euler chains and the Euler structures of spiders agree.

## Main definitions and results

* `ofSpider`: the spider of the proofs given by an official one. All spiders of the proofs arise so
  (`ofSpider_toSpider`), and two official spiders with the same body give the same one exactly when
  their legs are homotopic, the feet moving in their cells (`ofSpider_eq_iff`).
* `eulerChainEquiv_toEulerChain`: the Euler chain of a spider.
* `eulerStructureEquiv_ofSpider`: the Euler structure of a spider.
-/

open AlgebraicTopology Topology Topology.CWComplex

noncomputable section

namespace Published2.Links.EulerStructure

open Published2.EulerStructure (Spider)

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
  [CWComplex.Finite (Set.univ : Set X)]

/-- The open cells of a CW space. -/
abbrev openCells (X : Type) [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    (c : Σ n, RelCWComplex.cell (Set.univ : Set X) n) : Set X :=
  RelCWComplex.openCell c.1 c.2

omit [CWComplex.Finite (Set.univ : Set X)] in
/-- The alternating number of cells vanishes in both senses at once. -/
theorem signedCellSum_one_eq_zero_iff :
    signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0 ↔
      ∑ᶠ a : Σ n, Canon.Cell X n, Canon.cellSign a = 0 := by
  rw [signedCellSum_eq_finsum]
  exact Iff.of_eq (congrArg (· = 0) (finsum_congr fun a => mul_one _))

/-- The spider of the proofs given by an official spider in `X`: every leg is continued in the open
cell to its centre. -/
def ofSpider (s : Spider (openCells X))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    Canon.EulerSpider X s.body where
  arc a := .mk ((s.leg a).trans
    (Canon.cellSegment (s.foot a).2 (Canon.cellCenter_mem_openCell a)))
  sum_neg_one_pow := signedCellSum_one_eq_zero_iff.1 hX

section Paths

variable {a : Σ n, Canon.Cell X n} {p q r : X} (hp : p ∈ openCells X a) (hq : q ∈ openCells X a)
  (hr : r ∈ openCells X a)

omit [CWComplex.Finite (Set.univ : Set X)] in
/-- Two segments in an open cell, one after the other, are homotopic to one segment. -/
private theorem segment_trans : (Path.Homotopic.Quotient.mk (Canon.cellSegment hp hq)).trans
    (.mk (Canon.cellSegment hq hr)) = .mk (Canon.cellSegment hp hr) := by
  refine Quotient.sound (Canon.homotopic_of_mem_openCell (a := a) (fun t => ?_)
    (Canon.cellSegment_mem hp hr))
  rw [Path.trans_apply]
  split_ifs <;> exact Canon.cellSegment_mem _ _ _

omit [CWComplex.Finite (Set.univ : Set X)] in
/-- The segment from a point to itself is homotopic to the constant path. -/
private theorem segment_self :
    Path.Homotopic.Quotient.mk (Canon.cellSegment hp hp) = .refl p :=
  Quotient.sound (Canon.homotopic_of_mem_openCell (Canon.cellSegment_mem hp hp) fun _ => hp)

end Paths

/-- An official spider that represents a spider of the proofs: the feet are the centres of the
cells. -/
def toSpider {x : X} (s : Canon.EulerSpider X x) : Spider (openCells X) where
  body := x
  foot a := ⟨Canon.cellCenter a.1 a.2, Canon.cellCenter_mem_openCell a⟩
  leg a := (s.arc a).out

/-- Every spider of the proofs arises from an official one. -/
theorem ofSpider_toSpider {x : X} (s : Canon.EulerSpider X x) :
    ofSpider (toSpider s) (signedCellSum_one_eq_zero_iff.2 s.sum_neg_one_pow) = s := by
  obtain ⟨arc, h⟩ := s
  unfold ofSpider toSpider
  congr 1
  funext a
  rw [Path.Homotopic.Quotient.mk_trans, segment_self, Path.Homotopic.Quotient.trans_refl]
  exact Quotient.out_eq _

/-- Two official spiders with the same body give the same spider of the proofs exactly when their
legs are homotopic, the feet moving in their cells. -/
theorem ofSpider_eq_iff {x : X} (f f' : ∀ a, openCells X a) (l : ∀ a, Path x (f a : X))
    (l' : ∀ a, Path x (f' a : X))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    ofSpider ⟨x, f, l⟩ hX = ofSpider ⟨x, f', l'⟩ hX ↔
      ∀ a, ∃ γ : Path (f a : X) (f' a), (∀ t, γ t ∈ openCells X a) ∧
        ((l a).trans γ).Homotopic (l' a) := by
  refine (Canon.EulerSpider.mk.injEq _ _ _ _).to_iff.trans (funext_iff.trans
    (forall_congr' fun a => ?_))
  have hc := Canon.cellCenter_mem_openCell a
  simp only [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.eq]
  constructor
  · intro h
    refine ⟨Canon.cellSegment (f a).2 (f' a).2, Canon.cellSegment_mem _ _, ?_⟩
    rw [← segment_trans (f a).2 hc (f' a).2, ← Path.Homotopic.Quotient.trans_assoc, h,
      Path.Homotopic.Quotient.trans_assoc, segment_trans, segment_self,
      Path.Homotopic.Quotient.trans_refl]
  · rintro ⟨γ, hγ, h⟩
    have hs : Path.Homotopic.Quotient.mk γ = .mk (Canon.cellSegment (f a).2 (f' a).2) :=
      Quotient.sound (Canon.homotopic_of_mem_openCell hγ (Canon.cellSegment_mem _ _))
    rw [← h, hs, Path.Homotopic.Quotient.trans_assoc, segment_trans]

/-- **The Euler chain of a spider** of the proofs is that of an official spider that represents
it. -/
theorem eulerChainEquiv_toEulerChain {x : X} (s : Canon.EulerSpider X x) :
    eulerChainEquiv X s.toEulerChain = (toSpider s).toEulerChain (.id X) (fun _ => Set.mapsTo_id _)
      (signedCellSum_one_eq_zero_iff.2 s.sum_neg_one_pow) := by
  have h := (chainEquiv_finsum 1 fun a =>
    Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (s.arc a).out)).trans
      (congrArg signedCellSum (funext fun a => chainEquiv_chain _))
  show EulerChain.mk _ _ _ _ = EulerChain.mk _ _ _ _
  congr 1

/-- **The Euler structure of a spider** is the official one. -/
theorem eulerStructureEquiv_ofSpider (s : Spider (openCells X))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    eulerStructureEquiv X (ofSpider s hX).eulerStructure =
      s.eulerStructure (.id X) (fun _ => Set.mapsTo_id _) hX := by
  have := Fintype.ofFinite (Σ n, Canon.Cell X n)
  let ξ := (ofSpider s hX).toEulerChain
  let η := (eulerChainEquiv X).symm (s.toEulerChain (.id X) (fun _ => Set.mapsTo_id _) hX)
  have hη : η.chain = ∑ᶠ a : Σ n, Canon.Cell X n, Canon.cellSign a •
      Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (s.leg a)) := by
    refine (chainEquiv X 1).injective (((chainEquiv X 1).apply_symm_apply _).trans ?_)
    exact ((chainEquiv_finsum 1 _).trans
      (congrArg signedCellSum (funext fun a => chainEquiv_chain _))).symm
  have h0 : Canon.EulerChain.quotient ξ η = 0 := by
    refine Canon.EulerChain.homologyClassHom_injective ?_
    rw [Canon.EulerChain.homologyClassHom_quotient, map_zero, hη]
    simp only [ξ, Canon.EulerSpider.toEulerChain, finsum_eq_sum_of_fintype, map_sum, map_zsmul,
      Canon.EulerChain.chainClass_pathSimplex, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hf := (s.foot a).2
    have hc := Canon.cellCenter_mem_openCell a
    have h1 := Canon.Hurewicz.pathClass_homotopic (Quotient.exact
      (Quotient.out_eq ((ofSpider s hX).arc a)))
    have h2 := (Canon.Hurewicz.pathClass_trans (Canon.cellSegment hf hc)
      (Canon.cellSegment hc hf)).symm.trans (Canon.Hurewicz.pathClass_homotopic
        (Quotient.exact ((segment_trans hf hc hf).trans (segment_self hf))))
    rw [Canon.Hurewicz.pathClass_trans] at h1
    rw [← zsmul_sub, ← zsmul_add, h1, add_sub_cancel_left]
    exact (congrArg _ (h2.trans (Canon.Hurewicz.pathClass_refl _))).trans (zsmul_zero _)
  exact (congrArg (eulerStructureEquiv X) (Quotient.sound h0)).trans
    (congrArg EulerStructure.mk ((eulerChainEquiv X).apply_symm_apply _))

end Published2.Links.EulerStructure
