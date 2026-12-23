/-
Finitely many twisted curves of index zero, and the pairs at their ends.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveClasses
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CountModule.Levels
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.UpperArcs

/-!
# The counted twisted curves

A twisted curve has non-negative multiplicities off the support of the twist.  So if the periodic
domains with this property vanish, the twisted curves with given ends and chords have finitely many
classes, and if those of index zero have finitely many curves, they are finitely many in all.

## Main results

* `BorderedFloer.Isotopy.nonneg_of_mem_tautMaps`: the multiplicities off the support.
* `BorderedFloer.Isotopy.finite_countedCurves`: finitely many curves are counted.
* `BorderedFloer.Isotopy.isChordChain_of_movingCount_ne_zero`,
  `BorderedFloer.Isotopy.occupiedAfter_of_movingCount_ne_zero`: the pairs of arcs.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer FloerAnalysis BorderedFloer.AnalyticBorderedDiagram

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {V : Set H.Surface} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- Off the support of the twist the multiplicities of a twisted curve are not negative. -/
theorem nonneg_of_mem_tautMaps
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {n : H.Surface → ℤ}
    {w} (hw : w ∈ tautMaps H J x y n ρs) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support) : 0 ≤ n a := by
  obtain ⟨hn, X, _, _, Pm, Pp, E, u, v, h, ht⟩ := hw
  have hs := isSimpleCurve_of_isCurve h
  have hd : H.IsDomain Pm Pp u v n := ⟨w, ht, hn⟩
  obtain ⟨B, hB, hBn⟩ := Adjunction.exists_countable_ncard hs hJ hd
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  have hC : IsClosed (H.alphaSet ∪ H.betaSet) :=
    (DomainFiniteness.isClosed_alphaSet H.1).union (DomainFiniteness.isClosed_betaSet H.1)
  have haC : a ∉ H.alphaSet ∪ H.betaSet := fun hh => ha (.inl hh)
  obtain ⟨b, ⟨hb, hbK⟩, hbB⟩ := Strips.Adjunction.exists_notMem_of_countable
    (hC.isOpen_compl.connectedComponentIn.inter H.twist.isClosed_support.isOpen_compl)
    (show a ∈ _ from ⟨mem_connectedComponentIn haC, fun hh => ha (.inr hh)⟩) hB
  rw [← Adjunction.domain_eq_of_mem hs hd haC hb, hBn b fun hh =>
    hh.elim (fun hh => hh.elim (connectedComponentIn_subset _ _ hb) hbK) hbB]
  exact Nat.cast_nonneg _

/-- **Finitely many curves are counted.** -/
theorem finite_countedCurves (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support, 0 ≤ f a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0)
    (hfin : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
        IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 0 →
          (tautMaps H J x y n ρs).Finite)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    (countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x y ρs).Finite := by
  obtain ⟨s, hs, hsfin, hcov⟩ := exists_finite_chordDomains (H := H.toAnalyticBorderedDiagram)
    (x := x) (y := y) (ρs := ρs) hadm
    (𝒟 := {n | H.embeddedIndex x y n ρs = 0 ∧ (tautMaps H J x y n ρs).Nonempty})
    (fun n hn => isChordDomain_of_mem_tautMaps hV hJ hn.2.some_mem)
    fun n hn a ha => nonneg_of_mem_tautMaps hJ hn.2.some_mem ha
  refine (hsfin.biUnion (t := fun n => tautMaps H J x y n ρs) fun n hn => ?_).subset ?_
  · obtain ⟨hi, w, -, X, _, _, Pm, Pp, E, u, v, h, -⟩ := hs hn
    obtain ⟨_, _⟩ := h.source
    exact hfin x y n ρs h.nonempty_chords (isStronglyBoundaryMonotone_of_isChordChain
      (isChordChain_of_isCurve h hV fun s hs a ha w => (hJ.2 s hs).2 a ha w)) hi
  · rintro w ⟨n, hi, hw⟩
    obtain ⟨n', hn', e⟩ := hcov n ⟨hi, w, hw⟩
    exact mem_biUnion hn' ((isClassFamily_tautMaps hV hJ).congr hw e)

/-- A counted curve exists when the count is not zero. -/
theorem exists_of_movingCount_ne_zero (h : movingCount J x y ρs ≠ 0) :
    ∃ n w, w ∈ tautMaps H J x y n ρs := by
  by_contra! hall
  refine h ?_
  rw [movingCount, show countedCurves _ 0 (tautMaps H J) x y ρs = ∅ from
    eq_empty_of_forall_notMem fun w ⟨n, _, hw⟩ => hall n w hw, ncard_empty, Nat.cast_zero]

/-- The chords of counted curves fit the first generator. -/
theorem isChordChain_of_movingCount_ne_zero (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : movingCount J x y ρs ≠ 0) : IsChordChain Z (H.occupied x) ρs := by
  obtain ⟨n, w, -, X, _, _, Pm, Pp, E, u, v, h, -⟩ := exists_of_movingCount_ne_zero h
  obtain ⟨_, _⟩ := h.source
  exact isChordChain_of_isCurve h hV fun s hs a ha w => (hJ.2 s hs).2 a ha w

/-- They lead from its pairs to those of the second one. -/
theorem occupiedAfter_of_movingCount_ne_zero (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : movingCount J x y ρs ≠ 0) : occupiedAfter Z (H.occupied x) ρs = H.occupied y := by
  obtain ⟨n, w, -, X, _, _, Pm, Pp, E, u, v, h, -⟩ := exists_of_movingCount_ne_zero h
  obtain ⟨_, _⟩ := h.source
  exact CurveOccupancy.occupiedAfter_eq h hV fun s hs a ha w => (hJ.2 s hs).2 a ha w

end BorderedFloer.Isotopy
