/-
Shears as spanning directions at the discs of a product.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearValues
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FibredSpan

/-!
# Shears as spanning directions

Let the structure of a product cover multiplication by `i` on the second factor, the base.  At a
disc whose equation in the base has dense range, the shears complete the range of the linearised
equation, if the disc moves in the base at injective points where it may be sheared.

## Main results

* `SeidelSmith.IsStraightPair.hasSpanningDirections_of_shears`
-/

open FloerAnalysis HeegaardFloer Metric Set
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatDeriv)
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [T2Space M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] [T2Space B] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O Tα Tβ : Set (M × B)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {x y : M × B}
  {u : C(closedBall (0 : ℂ) 1, M × B)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Shears complete the range** of the linearised equation at a disc whose equation in the base
has dense range. -/
theorem IsStraightPair.hasSpanningDirections_of_shears
    (hT : IsStraightPair (d := d + n) Tα Tβ) (hA : IsTamedPath Tα Tβ A)
    (hfred : HasFredholmDiscs p Tα Tβ A) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween Tα Tβ A x y u)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath J)) (hO : IsOpen O) {m : ℕ}
    (hfib : ∀ r : StripRep (d + n) (M × B),
      r.IsOver (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) →
      (∀ q ∈ strip, r.map q = diskExtension u (HeegaardFloer.stripPoint q)) →
      r.IsLinearization A → ∃ (Q : ℝ × ℝ → (Fin (d + n) → ℂ) →L[ℝ] (Fin m → ℂ))
        (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin (d + n) → ℂ)), IsFibred p (r.operator A) Q E ∧
          ∀ q ∈ strip, ∀ v, Q q v = 0 ↔ ((joinEquiv d n).symm (r.frame q v)).2 = 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm u z ≠ x ∧ stripForm u z ≠ y ∧
      ∀ t, stripForm u (z.1, t) = stripForm u z → t = z.2)
    (hUO : ∀ z ∈ U, stripForm u z ∈ O ∧
      ((joinEquiv d n).symm (flatDeriv (stripForm u) z (0, 1))).2 ≠ 0) :
    HasSpanningDirections p Tα Tβ (fun Z : {Z // IsShear J O Z} => fun _ => Z.1) A x y u := by
  refine hT.hasSpanningDirections_of_isFibred hA hfred hp hp' hu
    (V := fun _ => {v | ((joinEquiv d n).symm v).2 = 0}) hfib hU hUne hUs hinj fun z hz w hw => ?_
  obtain ⟨Z₀, hc, hver, hZ, hcut⟩ := exists_shear_eq hJ hO (hUs hz).1 (hUO z hz).1 (hUO z hz).2
    ((joinEquiv d n).symm w).1
  have hw' : w = joinEquiv d n (((joinEquiv d n).symm w).1, 0) :=
    (joinEquiv d n).symm_apply_eq.1 (Prod.ext rfl hw)
  exact ⟨Z₀, hc, hver, hZ.trans hw'.symm, hcut⟩

end SeidelSmith
