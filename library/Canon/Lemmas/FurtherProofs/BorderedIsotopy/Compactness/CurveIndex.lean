/-
The index of a simple twisted curve by the adjunction.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitLevels
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.Adjunction
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveClasses

/-!
# The index of a simple twisted curve

By the adjunction the index of a simple twisted curve is the Euler measure and half the Maslov
number of its class, its ramification over the open strip, twice its defect and its number of
levels.  An embedded curve has no defect, so its index is the weight of its class.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_embeddedIndex_eq`: the index by the adjunction.
* `BorderedFloer.Isotopy.embeddedIndex_eq_levelWeight`: the index of an embedded curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis AlgebraicTopology BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer.Isotopy

open Strips
open Strips.Adjunction (maslovNumber IsImmersedOver)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {N : Set H.Surface} {V : H.Surface → ℂ}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {n m : H.Surface → ℤ}

/-- The index of a simple curve from its defect in the adjunction. -/
theorem IsSimpleCurve.embeddedIndex_eq_of_adjunction (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hd : IsChordDomain H.1 x y n ρs) (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a)) {D : ℕ}
    (hid : 2 * maslovNumber H.1 V n x y + 8 * D = 4 * (eulerCharacteristic X - H.genus) +
      (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs) :
    H.embeddedIndex x y n ρs = H.eulerMeasure n + (maslovNumber H.1 V n x y : ℚ) / 2 +
      ramification H.1 Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} + 2 * D + ρs.length := by
  rw [hs.eulerCharacteristic_eq] at hid
  have key := congrArg (fun z : ℤ => (z : ℚ)) hid
  push_cast at key
  simp only [AnalyticBorderedDiagram.embeddedIndex,
    finsum_pointMeasureAt hd.eq_on_regions x fun a ha => hm a (Or.inl ha),
    finsum_pointMeasureAt hd.eq_on_regions y fun a ha => hm a (Or.inr ha)]
  linarith

/-- The class of a simple curve has quadrant sums at its generators. -/
theorem exists_quadrantSums (hd : IsChordDomain H.1 x y n ρs) :
    ∃ m : H.Surface → ℤ, ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a) := by
  choose! m hm using fun p (hp : p ∈ H.alphaSet ∩ H.betaSet) =>
    exists_hasQuadrantSum hd.corners hp
  exact ⟨m, fun a ha => hm a (ha.elim (fun ha => ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩)
    fun ha => ⟨(y.2.1 ha).1.1, (y.2.1 ha).2⟩)⟩

/-- **The index by the adjunction.**  The index of a simple twisted curve is the Euler measure and
half the Maslov number of its class, its ramification, twice its defect and its number of
levels. -/
theorem IsSimpleCurve.exists_embeddedIndex_eq (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hn : H.IsDomain Pm Pp u v n) :
    ∃ D : ℕ, H.embeddedIndex x y n ρs = H.eulerMeasure n + (maslovNumber H.1 V n x y : ℚ) / 2 +
        ramification H.1 Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} + 2 * D + ρs.length ∧
      (D = 0 ↔ InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ ∧
        ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → IsImmersedOver (fun q => H.twist (v q) (u q)) v c) := by
  have hd := hs.isChordDomain hN hJ hn
  obtain ⟨m, hm⟩ := exists_quadrantSums hd
  obtain ⟨D, hid, hD⟩ := Adjunction.exists_adjunction hs hN hJ hV hn hd hm
  exact ⟨D, hs.embeddedIndex_eq_of_adjunction hd hm hid, hD⟩

/-- **The index of an embedded twisted curve** is the weight of its class: it has no defect. -/
theorem embeddedIndex_eq_levelWeight (hc : H.IsCurve J x y ρs Pm Pp E u v)
    (hn : H.IsDomain Pm Pp u v n) (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) :
    H.embeddedIndex x y n ρs = levelWeight H.1 V x y n ρs Pm Pp v := by
  have hs := isSimpleCurve_of_isCurve hc
  have hd := hs.isChordDomain hN hJ hn
  obtain ⟨m, hm⟩ := exists_quadrantSums hd
  rw [hs.embeddedIndex_eq_of_adjunction (D := 0) hd hm
    (by simpa using Adjunction.adjunction_of_isCurve hc hN hJ hV hn hd hm), levelWeight]
  push_cast
  ring

end BorderedFloer.Isotopy
