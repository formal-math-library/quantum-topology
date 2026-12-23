/-
The codes read off nice analytic diagrams of the torus are realisable.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Proofs.Exists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# Read codes are realisable

The base region of every code of a diagram is the region of the direction of the basepoint.  So
the other regions of a nice diagram are discs with two or more corners, and a code read off it is
realisable.

## Main results

* `FloerTheory.BorderedUniqueness.isRealisableCode_of_isReadCode`: the theorem.
-/

noncomputable section

open Set HeegaardFloer BorderedFloer BorderedFloer.Gluing BorderedFloer.CodeGluing
  BorderedFloer.AnalyticDiagramTest FloerTheory.BorderedUniqueness.Stabilised

namespace FloerTheory.BorderedUniqueness

variable {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)}

/-- **A code read off a nice diagram is realisable.** -/
theorem isRealisableCode_of_isReadCode (hK : IsReadCode H γ p₀ edge low up P) :
    IsRealisableCode p₀ edge low up P := by
  obtain ⟨pt, c, w, h⟩ := hK.code
  refine isRealisableCode_of_isBorderedCodeAt hK.loops h hK.loopCode hK.up_edge fun y hy hwy => ?_
  have hbase := baseRegion_eq_region hK.loops h
  have hreg : ∀ x, region univ (H.alphaSet ∪ H.betaSet) x =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := fun x => by
    rw [region, ← compl_eq_univ_sdiff]
  rw [hreg] at hwy hbase ⊢
  set Γ := H.alphaSet ∪ H.betaSet
  set R := connectedComponentIn Γᶜ y with hR
  have hw : w ∈ Γᶜ := by
    have hP := h.2.2.2.2.2.2.1
    simp only [hK.loops.union_eq, iUnion_range_upperCircles, region, ← compl_eq_univ_sdiff] at hP
    obtain ⟨z, hz⟩ := Manifold3.cornerSet_nonempty (c p₀) 0
    exact connectedComponentIn_nonempty_iff.1 ⟨z, hP hz⟩
  have hdis : Disjoint R H.baseRay := disjoint_left.2 fun z hz hzb => hwy <| by
    have hzw : z ∈ connectedComponentIn Γᶜ w := hbase ▸ (mem_iUnion₂.2
      ⟨z, hzb, mem_connectedComponentIn (connectedComponentIn_subset _ _ hz)⟩)
    rw [hR, connectedComponentIn_eq hz, ← connectedComponentIn_eq hzw]
    exact mem_connectedComponentIn hw
  -- crossing charts from the charts of the code
  have hex : ∀ x : ↥(H.alphaSet ∩ H.betaSet), ∃ p, p ≠ p₀ ∧ pt p = x := fun x => by
    obtain ⟨p, hp⟩ := (h.1.2.2.2 x).2 (Or.inr (by
      rw [hK.loops.union_eq, iUnion_range_upperCircles]; exact x.2))
    refine ⟨p, fun e => h.1.2.2.1 ?_, hp⟩
    rw [iUnion_range_upperCircles, ← e, hp]
    exact x.2.2
  choose p hp hpx using hex
  have hchart : ∀ x : ↥(H.alphaSet ∩ H.betaSet),
      Manifold3.IsCrossingChart univ H.alphaSet H.betaSet (x : H.Surface) (c (p x)) := by
    intro x
    obtain ⟨ht, h0, hax⟩ := h.2.2.1 (p x)
    refine ⟨ht, h0.trans (hpx x), fun z hz => ?_⟩
    have := hax z hz
    rw [if_neg (hp x), if_neg (hp x), hK.loops.union_eq, iUnion_range_upperCircles] at this
    exact ⟨this.1, this.2.1⟩
  have hcorner : ∀ {n : ℕ}, 0 < n → HasCorners H.alphaSet H.betaSet n R →
      ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ R := fun {n} hn hc => by
    have hne : ({d : ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 |
        cornerSet (c (p d.1)) d.2 ⊆ R}).Nonempty := by
      rw [← Set.encard_pos, hc (fun x => c (p x)) hchart]
      exact_mod_cast hn
    obtain ⟨⟨x, j⟩, hj⟩ := hne
    exact ⟨(p x, j), hj⟩
  rcases hK.nice.2 y hy.2 hdis with ⟨-, hdisc, hn⟩ | ⟨q, q', -, hrect, hn⟩
  · exact ⟨hdisc, hn.elim (hcorner two_pos) (hcorner four_pos)⟩
  · obtain ⟨g, hgc, hgi, himg, -⟩ := hrect
    have hsq := (nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hgc hgi).2
    rw [himg] at hsq
    exact ⟨hsq, hcorner two_pos hn⟩

end FloerTheory.BorderedUniqueness

end
