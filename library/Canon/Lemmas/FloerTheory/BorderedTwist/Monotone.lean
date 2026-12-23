/-
Counted sequences of single chords step from occupied pairs to free ones.
-/
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.FloerTheory.BorderedTwist.ChordSteps

/-!
# Paths of single chords along counted curves

For a structure split near the puncture a curve with single chords at east infinity has, just
below each puncture, the arc of the initial point of its chord and, just above, that of the final
point in its place.  So the chords of a counted sequence step from pair to pair, starting from the
pairs of the first generator.

## Main results

* `FloerTheory.BorderedTwist.countsStepwise`: counted sequences are paths of steps.
* `FloerTheory.BorderedTwist.holdsForGenericStructure_countsStepwise`: the same for generic
  structures.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FloerTheory.BorderedTwist

open BorderedFloer BorderedFloer.MatchedAlgebra BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Each chord rises from an occupied pair to one that is free once that pair is left. -/
def IsStepPath (Z : PointedMatchedCircle k) :
    Finset (Fin (2 * k)) → List (Fin (4 * k) × Fin (4 * k)) → Prop
  | _, [] => True
  | s, c :: cs => c.1 < c.2 ∧ Z.matching c.1 ∈ s ∧
      Z.matching c.2 ∉ s.erase (Z.matching c.1) ∧ IsStepPath Z (pairsAfter Z s {c}) cs

/-- All counted sequences of single chords are paths of steps. -/
def CountsStepwise (H : AnalyticBorderedDiagram Z) (J : H.StructureFamily) : Prop :=
  ∀ x y cs, H.curveCount J x y (cs.map fun c => {c}) ≠ 0 → IsStepPath Z (H.occupied x) cs

/-- A sequence whose every member steps from the pairs left by the earlier ones is a path. -/
theorem isStepPath_of_forall :
    ∀ {cs : List (Fin (4 * k) × Fin (4 * k))} {s : Finset (Fin (2 * k))},
      (∀ i (h : i < cs.length), cs[i].1 < cs[i].2 ∧
        Z.matching cs[i].1 ∈ occupiedAfter Z s ((cs.map fun c => {c}).take i) ∧
        Z.matching cs[i].2 ∉ (occupiedAfter Z s ((cs.map fun c => {c}).take i)).erase
          (Z.matching cs[i].1)) →
      IsStepPath Z s cs
  | [], _, _ => trivial
  | _ :: _, _, h =>
    have h₀ := h 0 (Nat.zero_lt_succ _)
    ⟨h₀.1, h₀.2.1, h₀.2.2, isStepPath_of_forall fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

variable {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily} {V : Set H.Surface}

/-- For a structure split near the puncture the counted sequences of single chords are paths of
steps. -/
theorem countsStepwise (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    CountsStepwise H J := by
  classical
  intro x y cs hne
  have hsome := Set.nonempty_of_ncard_ne_zero
    (fun h => (imageCount_ne_zero_of_curveCount_ne_zero hne).2
      (by rw [imageCount, h, Nat.cast_zero]))
  obtain ⟨-, -, -, -, ⟨X, _, _, Pm, Pp, E, u, v, hc, -, -⟩, -⟩ := hsome
  obtain ⟨_, _⟩ := hc.source
  obtain ⟨τ, hτ, hpunct, harcs⟩ := CurveOccupancy.exists_heights hc hV hJ
  refine isStepPath_of_forall fun i hi => ?_
  set L : Fin (cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k)))).length :=
    ⟨i, by simpa using hi⟩ with hL
  obtain ⟨g, hg, hch⟩ := hpunct L
  simp only [hL, List.getElem_map, Finset.mem_singleton, forall_eq] at hg hch
  have hc₀ := hg.mapsTo (Finset.mem_singleton_self cs[i])
  obtain ⟨hleft, -⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.1)
    (l := 𝓝[<] τ L) (nhdsWithin_mono _ fun t (ht : t < τ L) => ne_of_lt ht) fun c h M hM => by
      obtain rfl := Finset.mem_singleton.1 h
      exact (CurveOccupancy.eventually_exists_near_sides hc hV hJ hc₀.1 hch hc₀.2 hM).2
  obtain ⟨-, hfree⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.2)
    (l := 𝓝[>] τ L) (nhdsWithin_mono _ fun t (ht : τ L < t) => ne_of_gt ht) fun c h M hM => by
      obtain rfl := Finset.mem_singleton.1 h
      exact (CurveOccupancy.eventually_exists_near_sides hc hV hJ hc₀.1 hch hc₀.2 hM).1
  have hlow : ∀ᶠ t in 𝓝[<] τ L, ∀ l, l < L → τ l < t := eventually_all.2 fun l =>
    eventually_imp_distrib_left.2 fun hl => mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl))
  obtain ⟨t, ht, hlt, htL⟩ := (hleft.and (hlow.and self_mem_nhdsWithin)).exists
  have hset := harcs i L.2.le t hlt fun l hl =>
    lt_of_lt_of_le (htL : t < τ L) (hτ.monotone (show L ≤ l from hl))
  rw [ht] at hset
  simp only [Finset.coe_singleton, image_singleton, disjoint_singleton_right] at hset hfree
  refine ⟨hch.1, ?_, fun hmem => ?_⟩
  · exact Finset.mem_coe.1 (hset ▸ Or.inr rfl)
  · obtain ⟨hne', hmem⟩ := Finset.mem_erase.1 hmem
    rw [← Finset.mem_coe, ← hset] at hmem
    exact hmem.elim hfree hne'

/-- For generic structures the counted sequences of single chords are paths of steps. -/
theorem holdsForGenericStructure_countsStepwise :
    H.HoldsForGenericStructure fun J => CountsStepwise H J := fun _ hV hp _ =>
  ⟨univ, IsGδ.univ, dense_univ, fun J _ =>
    countsStepwise (hV.mem_nhds hp) fun s hs a ha w => (J.2.2 s hs).2 a ha w⟩

end FloerTheory.BorderedTwist
