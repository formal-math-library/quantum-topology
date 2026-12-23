/-
The index of curves in a nice bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure
import Canon.Lemmas.BorderedFloer.Boundedness.Curves
import Canon.Lemmas.BorderedFloer.DomainCorners
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.Generic.StoryModel

/-!
# The index of curves in nice bordered diagrams

By the adjunction the index of an embedded curve is twice the Euler measure of its domain, the
ramification of its projection to the strip and the number of its sets of chords.  In a nice
diagram all three are natural numbers.  So a curve of index one has one set of chords and neither
Euler measure nor ramification, or no chords and exactly one of the other two; and no sequence of
two or more sets of chords is counted, for any admissible structure.

## Main results

* `FloerTheory.BorderedNice.embeddedIndex_eq`: the index in three summands.
* `FloerTheory.BorderedNice.index_one_cases`: the curves of index one.
* `FloerTheory.BorderedNice.curveCount_eq_zero_of_two_le`: no counts with two sets of chords.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {V : Set H.Surface}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {n : H.Surface → ℤ}

/-- **The index in three summands.**  The index of an embedded curve is twice the Euler measure of
its domain, the ramification and the number of sets of chords. -/
theorem embeddedIndex_eq (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    H.embeddedIndex x y n ρs = 2 * H.eulerMeasure n +
      Strips.ramification H Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1} + ρs.length := by
  obtain ⟨Va, hVa⟩ := Strips.Adjunction.exists_isAngularField (H := H)
  obtain ⟨hjump, -⟩ := (Strips.isSimpleCurve_of_isCurve hc).exists_quadrantSums hJ hn
  rw [Strips.embeddedIndex_eq_levelWeight hc hn hV hJ hVa, Strips.levelWeight,
    Strips.Adjunction.maslovNumber_eq_two_mul_eulerMeasure hVa hn.1 hjump]
  ring

variable (hnice : IsNiceBordered H)
include hnice

/-- In a nice diagram twice the Euler measure of the domain of a curve is a natural number. -/
theorem exists_two_mul_eulerMeasure_of_isCurve (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hn : H.IsDomain u n) : ∃ N : ℕ, 2 * H.eulerMeasure n = N :=
  exists_two_mul_eulerMeasure hnice hn.1 (fun _ ha => DomainCorners.domain_nonneg hn ha)
    fun _ ha => DomainCorners.domain_baseRay hc hn ha

/-- **The curves of index one**: one set of chords and neither Euler measure nor ramification, or
no chords and either Euler measure one half or one point of ramification. -/
theorem index_one_cases (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hi : H.embeddedIndex x y n ρs = 1) :
    (ρs.length = 1 ∧ H.eulerMeasure n = 0 ∧
        Strips.ramification H Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1} = 0) ∨
      (ρs = [] ∧ ((H.eulerMeasure n = 1 / 2 ∧
          Strips.ramification H Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1} = 0) ∨
        (H.eulerMeasure n = 0 ∧
          Strips.ramification H Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1} = 1))) := by
  obtain ⟨N, hN⟩ := exists_two_mul_eulerMeasure_of_isCurve hnice hc hn
  rw [embeddedIndex_eq hc hn hV hJ, hN] at hi
  set r := Strips.ramification H Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1}
  have hi' : N + r + ρs.length = 1 := by exact_mod_cast hi
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have he : H.eulerMeasure n = 0 := by simpa using hN
    rcases Nat.eq_zero_or_pos r with hr | hr
    · exact Or.inl ⟨by omega, he, hr⟩
    · exact Or.inr ⟨List.eq_nil_of_length_eq_zero (by omega), Or.inr ⟨he, by omega⟩⟩
  · obtain rfl : N = 1 := by omega
    refine Or.inr ⟨List.eq_nil_of_length_eq_zero (by omega), Or.inl ⟨?_, by omega⟩⟩
    push_cast at hN
    linarith

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **One set of chords at most.**  In a nice diagram no sequence of two or more sets of chords is
counted, whatever the admissible structure. -/
theorem curveCount_eq_zero_of_two_le (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hlen : 2 ≤ ρs.length) : H.curveCount J x y ρs = 0 := by
  by_contra hne
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, hc, hn, hi⟩ :=
    Boundedness.exists_curve_of_curveCount_ne_zero hne
  rcases index_one_cases hnice hc hn hV hJ hi with ⟨h, -⟩ | ⟨rfl, -⟩
  · omega
  · simp at hlen

end FloerTheory.BorderedNice
