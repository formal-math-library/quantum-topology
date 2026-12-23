/-
Rigid domains of nice bordered diagrams with a sphere as boundary are cells.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.Combine
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling

/-!
# Cells of diagrams with sphere boundary

A nice bordered diagram whose boundary is a sphere is glued to itself.  A rigid domain with the zero
function on the other copy is an empty polygon of the glued surface, hence a cell of the diagram.

## Main results

* `FurtherProofs.BorderedSphere.nonempty_cell`: rigid domains are cells.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer BorderedFloer BorderedFloer.Gluing FloerAnalysis FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedSphere

/-- There is only one circle without points but the basepoint. -/
instance : Subsingleton (PointedMatchedCircle 0) := ⟨fun Z Z' => by
  cases Z
  cases Z'
  congr
  exact funext fun p => p.elim0⟩

variable {Z : PointedMatchedCircle 0} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {n : H.Surface → ℤ}

/-- A diagram with a rigid domain has circles. -/
theorem genus_pos (hn : n ∈ rigidDomains H x y []) : 0 < H.genus := by
  by_contra h
  have hb : H.betaSet = ∅ := iUnion_eq_empty.2 fun j => (h j.pos).elim
  have hc : IsPreconnected (H.alphaSet ∪ H.betaSet)ᶜ := by
    rw [hb, union_empty]
    exact H.connected.1.isPreconnected
  have h0 : n = 0 := funext fun a => by
    by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
    · exact hn.1 a ha
    · have hs := H.sectorPoint_notMem 0
      exact (hn.2.1.eq_on_regions _ hs a (hc.subset_connectedComponentIn hs Subset.rfl ha)).trans
        (rigidDomains_nil_sectorPoint hn 0)
  exact zero_notMem_rigidDomains_nil x y (h0 ▸ hn)

/-- **Rigid domains are cells.** -/
theorem nonempty_cell (hnice : IsNiceBordered H) (hn : n ∈ rigidDomains H x y []) :
    Nonempty (FloerTheory.BorderedNice.Cell H x y [] n) := by
  obtain ⟨C, hC, ⟨c⟩, hg⟩ : ∃ C : AnalyticBorderedDiagram Z.reverse, IsNiceBordered C ∧
      Nonempty C.Generator ∧ C.genus = H.genus := by
    rw [Subsingleton.elim Z.reverse Z]
    exact ⟨H, hnice, ⟨x⟩, rfl⟩
  have h0 := genus_pos hn
  have hd : 0 < C.genus + H.genus := by omega
  obtain ⟨e, he⟩ := exists_generator_equiv C H hd
  have hocc : ∀ x : H.Generator, C.occupied c = (H.occupied x)ᶜ := fun x =>
    Finset.ext fun i => i.elim0
  have hz := he (e.symm ⟨(c, x), hocc x⟩)
  have hw := he (e.symm ⟨(c, y), hocc y⟩)
  rw [Equiv.apply_symm_apply] at hz hw
  obtain ⟨f, m, hf, hm, hpoly, hμ⟩ := exists_emptyPolygon C H hd hC hnice (by omega)
    (BP.hasIndexFormula _) hz hw (p := (0, n)) (.inr (.inl ⟨rfl, rfl, hn⟩))
  obtain rfl : pieceDomain H (right C H) f = n := congrArg Prod.snd hf
  exact nonempty_cell_right hC hnice hm hz hw hpoly hμ (congrArg Prod.fst hf)

end FurtherProofs.BorderedSphere

end
