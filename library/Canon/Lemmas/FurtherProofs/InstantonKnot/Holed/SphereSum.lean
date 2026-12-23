/-
The closed sum of two discs, times the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SphereWall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Sums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SumNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallDimension

/-!
# The sum of two discs

The closed sum of two discs, times the torus, is the product of the sphere and the torus.  Its
bundles are isomorphic to the bundle of the wall, so they have the charge `1 / 2` and the index
four.

## Main results

* `FurtherProofs.InstantonKnot.IsTwoDiscs.exists_isEquivalence`: **the isomorphism**.
* `FurtherProofs.InstantonKnot.IsTwoDiscs.hasIndexFour`: charge and index.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Metric
open Manifold (FlatTorus)
open SphereFourDiscs

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

variable {r : ℝ} {S : HoledMetric oneDisc 0 r 1} {S' : HoledMetric oneDisc 0 r (-1)}
  {a a' : holedSurface oneDisc 0 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {γ : ℝ × FlatTorus 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {f : Fin 2 → FlatTorus 2 → ℂ} {hg : IsLineField (𝓡 2) (lineOf f)}
  [MeasurableSpace (holedSurface oneDisc 0 × FlatTorus 2)]
  [BorelSpace (holedSurface oneDisc 0 × FlatTorus 2)]
  [MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)]
  [BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface oneDisc 0 × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface oneDisc 0 × FlatTorus 2) (lineSlice hg) (-1)}
  {Z : ClosedSum ((𝓡 2).prod (𝓡 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) L R}
  {Q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
  {s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → FlatTorus 2}
  {u : holedSurface oneDisc 0 → Matrix (Fin 2) (Fin 2) ℂ}

section

variable (h : IsTwoDiscs S S' a a' γ) (hr : 0 < r)
  (hf : ∀ i, squareLine.toMetricBundle.IsSmooth (f i)) (hf' : ∀ y, ∑ i, ‖f i y‖ ^ 2 = 1)
  (hL : L.frame.frame = (S.frame.prod squareTorus).frame) (hu : S'.IsCollarLine u)
  (hZ : Z.IsProduct γ Q s) (ha : ∀ x, Q (a x) = .single 0 0 1 ∧ s (a x) = 0)
  (ha' : ∀ x, Q (a' x) = u x ∧ s (a' x) = 0)
  (hn : ∀ n p, p.1 ∉ S.map '' {p | 0 < p.1} →
    p ∈ (Z.neck n).left.source ∧ (Z.neck n).left p = (a p.1, p.2))
include h hr hf hf' hL hu hZ ha ha' hn

/-- **The bundles over the sum of two discs** are isomorphic to that of the wall. -/
theorem IsTwoDiscs.exists_isEquivalence (n : ℕ) (ρ : ℝ) :
    ∃ U, (Z.bundle n).IsEquivalence (wallLine ρ).toQuaternionBundle wallTurn U univ := by
  have hs (x) : s x = 0 := by
    by_cases hx : x ∈ range a ∪ range a'
    · rcases hx with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [(ha x).2, (ha' x).2]
    · obtain ⟨_, y, rfl⟩ := mem_iUnion.1 (h.compl_eq.le hx)
      exact (hZ.apply_neck 0 y (by norm_num)).2
  have hF : (Z.bundle n).IsOfLine fun p => tensorLine (Q p.1) (lineOf f p.2) := by
    simpa only [hs, add_zero] using (hZ.consistsOf n).isOfLine
  obtain ⟨U, hm, hU⟩ := h.exists_isCovered_wallTurn hf hf' hu.apply_of_notMem
    (fun t => hu.exists_projectsOnto t) (fun x => (ha x).1) (fun x => (ha' x).1)
      (fun y => (hZ.apply_neck 0 y (by norm_num)).1) hF ρ
  exact ⟨U, .of_compactSpace source_wallTurn univ_prod_univ (h.isPositive_wallTurn hr hL
    (Z.isStretching.joinsEnds n).isIdentification_left.toIsIdentification.isPositive (hn n) ρ) hm
      hU⟩

/-- **The sum of two discs** has the charge `1 / 2` and the index four. -/
theorem IsTwoDiscs.hasIndexFour : Z.HasIndexFour where
  charge_eq {n} _ hA :=
    have ⟨_, hU⟩ := h.exists_isEquivalence hr hf hf' hL hu hZ ha ha' hn n 0
    hU.charge_eq_half hA
  hasDimension {n} _ hA :=
    have ⟨_, hU⟩ := h.exists_isEquivalence hr hf hf' hL hu hZ ha ha' hn n 0
    hU.hasDimension_four hA le_rfl

end

end FurtherProofs.InstantonKnot
