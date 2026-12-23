/-
Finitely many isolated discs satisfy a condition.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.SquareZero
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CarriedDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Compactness
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues

/-!
# Isolated discs with a condition

The discs of a confined pair that satisfy a condition and are cut out with index two are finite in
number, for almost every value of the condition.

## Main results

* `SeidelSmith.PointCondition.nonempty_rigidMembers`: there are some if their number is not zero.
* `SeidelSmith.IsConfinedPair.finite_rigidMembers`,
  `SeidelSmith.IsConfinedPair.ae_finite_rigidMembers`: they are finite in number.
-/

open Set HeegaardFloer FloerAnalysis MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ K : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg : X → ℤ} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- If the number of discs with a condition is not zero, there is an isolated one. -/
theorem PointCondition.nonempty_rigidMembers {h : PointCondition d X}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {x y : ↥(Tα ∩ Tβ)} {c : ℂ} (h0 : h.dotCount o J c x y ≠ 0) :
    (h.rigidMembers J Tα Tβ c x y).Nonempty := by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h0)
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_finsum_mem_ne_zero hφ
  exact ⟨u, φ, hu, isCutOutWithIndex_of_dotSign_ne_zero hu0⟩

/-- **Finitely many isolated discs** between two common points satisfy a condition, for a regular
value. -/
theorem IsConfinedPair.finite_rigidMembers (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (hind : HasIndices J Tα Tβ deg) {P : PointCondition d X} {c : ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsClosed (P.fibre c)) (hr : P.IsRegularValue p Tα Tβ J c)
    {x y : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) : (P.rigidMembers J Tα Tβ c x y).Finite := by
  by_cases hxy : deg x - deg y = 2
  · refine (h.finite_members hp hp' (hind.hasRegularDiscs h.tamedPath.complex.1 h.straight
      h.tamedPath hp hp') P hc hr hxy).subset ?_
    rintro u ⟨φ, hu, -⟩
    exact ⟨((mem_moduliSpace_iff h.tamedPath.1 hx hy).1 hu.1).1, hu.2⟩
  · refine finite_empty.subset ?_
    rintro u ⟨φ, hu, hcut⟩
    exact hxy ((hind x hx y hy φ u hu.1).2 2 hcut).symm

/-- Finitely many isolated discs between two common points satisfy a condition, for almost every
value. -/
theorem IsConfinedPair.ae_finite_rigidMembers (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (hind : HasIndices J Tα Tβ deg) (P : PointCondition d X) (hP : ∀ c, IsClosed (P.fibre c)) :
    ∀ᵐ c : ℂ, ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (P.rigidMembers J Tα Tβ c x y).Finite := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hemb := h.isClosedEmbedding.isEmbedding
  have : T2Space X := hemb.t2Space
  have : SecondCountableTopology X := hemb.secondCountableTopology
  have hreg := hind.hasRegularDiscs h.tamedPath.complex.1 h.straight h.tamedPath hp hp'
  filter_upwards [P.ae_isRegularValue hp hp' h.straight h.tamedPath h.finite_inter hreg] with
    c hc x hx y hy
  exact h.finite_rigidMembers hind hp hp' (hP c) hc hx hy

end SeidelSmith
