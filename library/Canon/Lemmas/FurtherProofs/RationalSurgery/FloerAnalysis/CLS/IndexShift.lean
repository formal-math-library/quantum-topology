/-
The Maslov index of classes with equal domains, and with domains that differ by a constant.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.EulerType

/-!
# The index and shifts of the domain

The Euler measure and the point measures of a function only see its values off the curves, so by
the index formula two classes with domains equal off the curves have equal index.  Adding a
constant to a function adds to the point measure at a generator the constant times the number of
circles and to the Euler measure the constant times the Euler characteristic, so a domain that is
raised by `n` has its index raised by `2 n k` for `k` basepoints.

## Main results

* `FloerAnalysis.eulerMeasure_congr`, `FloerAnalysis.pointMeasure_congr`: the measures see the
  values off the curves.
* `FloerAnalysis.pointMeasure_add_const`: the point measures and constants.
* `FloerAnalysis.PointedDiagram.isMaslovIndex_eq_of_eqOn`: the domain determines the index.
* `FloerAnalysis.PointedDiagram.isMaslovIndex_eq_add`: the shift of the index by a constant.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

section Congr

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {f g : S → ℤ}

/-- The middle of a quarter of a crossing chart is off the curves. -/
theorem quadrantPoint_mem_offCurves {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c) (j : ZMod 4) :
    quadrantPoint c j ∈ offCurves a b := by
  have h := hc.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩
  rw [← compl_eq_univ_sdiff] at h
  exact h

/-- The value on a region only sees the values off the curves. -/
theorem regionValue_congr (h : EqOn f g (offCurves a b)) {R : Set S} (hR : R ∈ regions a b) :
    regionValue f R = regionValue g R := by
  obtain ⟨p, -, rfl⟩ := hR
  unfold regionValue
  split_ifs with hne
  · exact h (connectedComponentIn_subset _ _ hne.some_mem)
  · rfl

/-- The Euler measure only sees the values off the curves. -/
theorem eulerMeasure_congr (h : EqOn f g (offCurves a b)) :
    eulerMeasure a b f = eulerMeasure a b g :=
  finsum_mem_congr rfl fun R hR => by rw [regionValue_congr h hR]

/-- The point measure at a point only sees the values off the curves. -/
theorem pointMeasureAt_congr (h : EqOn f g (offCurves a b)) (p : S) :
    pointMeasureAt a b f p = pointMeasureAt a b g p := by
  unfold pointMeasureAt
  split_ifs with hp
  · congr 1
    exact Finset.sum_congr rfl fun j _ => by
      have := h (quadrantPoint_mem_offCurves (Classical.choose_spec hp) j)
      rw [crossingChart, this]
  · rfl

/-- The point measure only sees the values off the curves. -/
theorem pointMeasure_congr (h : EqOn f g (offCurves a b)) (x : SymmetricProductSpace S d) :
    pointMeasure a b f x = pointMeasure a b g x := by
  rw [pointMeasure, pointMeasure, funext (pointMeasureAt_congr h)]

/-- Adding a constant to a function adds it to the point measure at a crossing. -/
theorem pointMeasureAt_add_const (f : S → ℤ) (n : ℤ) {p : S} (hp : IsCrossing a b p) :
    pointMeasureAt a b (fun q => f q + n) p = pointMeasureAt a b f p + n := by
  simp only [pointMeasureAt, dif_pos hp, Int.cast_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card]
  ring

/-- Adding a constant to a function adds it `d` times to the point measure at a tuple of
crossings. -/
theorem pointMeasure_add_const (f : S → ℤ) (n : ℤ) {x : SymmetricProductSpace S d}
    (hx : ∀ p ∈ SymmetricProductSpace.points x, IsCrossing a b p) :
    pointMeasure a b (fun q => f q + n) x = pointMeasure a b f x + d * n := by
  rw [pointMeasure, pointMeasure, Multiset.map_congr rfl fun p hp =>
    pointMeasureAt_add_const f n (hx p hp), Multiset.sum_map_add, Multiset.map_const',
    Multiset.sum_replicate, SymmetricProductSpace.card_points, nsmul_eq_mul]

end Congr

namespace PointedDiagram

variable (D : PointedDiagram) {x y : D.Generator}
  {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ μ' : ℤ}
  {f f' : D.Surface → ℤ}

/-- The points of a generator are crossings. -/
theorem isCrossing_of_mem_points (x : D.Generator) {p : D.Surface}
    (hp : p ∈ SymmetricProductSpace.points x.1) :
    IsCrossing (range ∘ D.lower) (range ∘ D.upper) p :=
  (Cells.CurvePair.isCrossing_iff (Cells.cellPair D)).2
    (Cells.CurvePair.mem_crossings_of_mem_points (P := Cells.cellPair D) x.2 hp)

/-- **The domain determines the index**: classes with the same ends and domains equal off the
curves have equal Maslov index. -/
theorem isMaslovIndex_eq_of_eqOn (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f')
    (h : EqOn f f' (offCurves (range ∘ D.lower) (range ∘ D.upper))) : μ = μ' := by
  have e := D.maslovIndex_eq_measures x y hμ hf
  rw [eulerMeasure_congr h, pointMeasure_congr h, pointMeasure_congr h,
    ← D.maslovIndex_eq_measures x y hμ' hf'] at e
  exact_mod_cast e

/-- **The index and constants**: classes with the same ends whose domains differ off the curves
by the constant `n` have indices that differ by `2 n` times the number of basepoints. -/
theorem isMaslovIndex_eq_add (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') {n : ℤ}
    (h : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f' q = f q + n) :
    μ' = μ + 2 * n * D.k := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have h' : EqOn f' (fun q => f q + n) (offCurves (range ∘ D.lower) (range ∘ D.upper)) := h
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R,
      f s = regionValue f R := fun R hR s hs => hf.eqOn_region
    (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
    (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed) hR hs
  have e := D.maslovIndex_eq_measures x y hμ hf
  have e' := D.maslovIndex_eq_measures x y hμ' hf'
  rw [eulerMeasure_congr h', pointMeasure_congr h', pointMeasure_congr h',
    FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper hreg,
    pointMeasure_add_const f n fun p => D.isCrossing_of_mem_points x,
    pointMeasure_add_const f n fun p => D.isCrossing_of_mem_points y,
    D.isOfType.eulerCharacteristic_eq_of_punctured] at e'
  have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
  push_cast at e'
  have key : (μ' : ℚ) = ((μ + 2 * n * D.k : ℤ) : ℚ) := by
    push_cast
    linear_combination e' - e + 2 * (n : ℚ) * hd
  exact_mod_cast key

end PointedDiagram

end FurtherProofs.RationalSurgery.FloerAnalysis
