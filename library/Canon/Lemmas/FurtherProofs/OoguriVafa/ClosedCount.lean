/-
The count of the closed curves: it is unique, and known from one perturbation with one solution.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign
import Canon.Lemmas.FurtherProofs.SkeinCount.IsomorphicTerms
import Canon.Lemmas.FurtherProofs.SkeinCount.SmallPerturbations
import Canon.Lemmas.FurtherProofs.SkeinCount.UniqueTerm
import Canon.FurtherProofs.OoguriVafa.ClosedCount

/-!
# The count of the closed curves

## Main results

* `FurtherProofs.OoguriVafa.sum_single_weight_eq`: the sum of the contributions does not depend on
  the list of the curves.
* `FurtherProofs.OoguriVafa.IsClosedCount.unique`: there is at most one count.
* `FurtherProofs.OoguriVafa.IsClosedCount.exists_forall_coeff_eq`: small perturbations with one
  closed solution.
-/

open AlgebraicTopology Filter Set SkeinCount
open scoped LaurentPolynomial LaurentSeries Manifold ContDiff

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y y' : ℚ[T;T⁻¹]⸨X⸩}

/-- **The sum of the contributions** does not depend on the list of the curves. -/
theorem sum_single_weight_eq {Λ : Perturbation σ J (range i)} {S : Set (BareMap (range i))}
    {m : ℕ} {u : Fin m → BareMap (range i)} {w : Fin m → ℚ} (hu : IsListOf S u)
    (hw : ∀ k, HasWeight 𝔰 Λ (u k) (w k)) {m' : ℕ} {u' : Fin m' → BareMap (range i)}
    (hu' : IsListOf S u') {w' : Fin m' → ℚ} (hw' : ∀ k, HasWeight 𝔰 Λ (u' k) (w' k)) :
    ∑ k, IsClosedCount.term (u k) (w k) = ∑ k, IsClosedCount.term (u' k) (w' k) := by
  choose e he using fun k => (hu'.2 (u k) (hu.1 k)).exists
  choose e' he' using fun k => (hu.2 (u' k) (hu'.1 k)).exists
  refine Fintype.sum_equiv ⟨e, e', fun k => (hu.2 (u k) (hu.1 k)).unique ((he k).trans (he' _))
    ((he k).trans (he k).symm), fun k => (hu'.2 (u' k) (hu'.1 k)).unique ((he' k).trans (he _))
      ((he' k).trans (he' k).symm)⟩ _ _ fun k => ?_
  obtain ⟨g, -, -⟩ := he k
  rw [IsClosedCount.term, closedSign_eq_of_isIsomorphic (he k),
    eulerCharacteristic_congr g.toHomeomorph,
    (hw k).unique ((Supplements.SkeinCount.hasWeight_iff_of_isIsomorphic (he k)).2 (hw' (e k)))]
  rfl

/-- **There is at most one count** of the closed curves. -/
theorem IsClosedCount.unique (h : IsClosedCount B σ hJ A y) (h' : IsClosedCount B σ hJ A y') :
    y = y' := by
  ext1
  funext N
  obtain ⟨Λ, hΛ, h1, h2⟩ :=
    ((h.2 (-N)).1.and_eventually ((h.2 (-N)).2.and (h'.2 (-N)).2)).exists
  obtain ⟨m, u, w, hu, hw, h3⟩ := h1 hΛ
  obtain ⟨m', u', w', hu', hw', h4⟩ := h2 hΛ
  rw [h3 N (by omega), h4 N (by omega), sum_single_weight_eq hu hw hu' hw']

/-- **The count of the closed curves is that of one curve** `v`, up to a high power of `z`, if a
small regular perturbation has no other closed solution. -/
theorem IsClosedCount.exists_forall_coeff_eq (h : IsClosedCount B σ hJ A y) (n : ℤ) :
    ∃ ε > 0, ∀ Λ : Perturbation σ J (range i), Λ.IsSmall ε → IsRegular B Λ hJ (ofClass A) n →
      ∀ v, IsListOf (solutions Λ {u ∈ ofClass A | (𝓡∂ 2).boundary u.carrier = ∅} n)
        (fun _ : Fin 1 => v) → ∀ w, HasWeight 𝔰 Λ v w → ∀ N < 1 - n,
          y.coeff N = (IsClosedCount.term v w).coeff N := by
  obtain ⟨ε, hε, h1⟩ := hasBasis_smallPerturbations.eventually_iff.1 (h.2 n).2
  refine ⟨ε, hε, fun Λ hΛ hr v hv w hw N hN => ?_⟩
  obtain ⟨m, u, w', hu, hw', h2⟩ := h1 hΛ hr
  rw [h2 N hN, sum_single_weight_eq hu hw' hv fun _ => hw, Fin.sum_univ_one]

end FurtherProofs.OoguriVafa
