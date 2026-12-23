/-
Domains of maps of the one-point compactification to the circle.
-/
import Canon.Lemmas.FloerTheory.SuturedTests.OuterMultiplicity
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.DomainMap
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.OnePoint

/-!
# The domain of a map to the circle

A map of the one-point compactification of the interior of a sutured manifold to the circle has a
domain on every balanced diagram, the dual domain of the map divided by its value at the added
point. It counts the turns of the map along the trajectories from `R₋` to `R₊`.

## Main definitions

* `FurtherNotions.SuturedTransfer.IsMapDomain D η P`: `P` is the domain of `η`.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isMapDomain`: every map has a domain.
* `FurtherNotions.SuturedTransfer.exists_isMapDomain_of_isPeriodicDomain`: every periodic domain is one.
* `FurtherNotions.SuturedTransfer.IsMapDomain.exists_sq`: a map with domain zero is a square.
* `FurtherNotions.SuturedTransfer.isMapDomain_iff_forall_curve`: the domain as numbers of turns.
* `FurtherNotions.SuturedTransfer.isPeriodicDomain_of_loop`: the domain of a class from a generator to
  itself is periodic.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Topology Sutured Manifold3 HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {η ζ : C(OnePoint ((𝓡∂ 3).interior M), Circle)} {P Q : D.Surface → ℤ}

/-- The function `P` is, off the circles, the *domain* of the map `η`: the domain dual to `η`
divided by its value at the added point. -/
def IsMapDomain (D : BalancedDiagram γ) (η : C(OnePoint ((𝓡∂ 3).interior M), Circle))
    (P : D.Surface → ℤ) : Prop :=
  ∃ θ : C(M, Circle), (∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) ∧
    (∀ q : (𝓡∂ 3).interior M, θ q = η q / η OnePoint.infty) ∧ IsDualDomain D θ P

/-- Every map has a domain. -/
theorem exists_isMapDomain (D : BalancedDiagram γ)
    (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)) : ∃ P, IsMapDomain D η P := by
  obtain ⟨θ, h1, hθ⟩ := exists_map_of_onePoint (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)) η
  have hb : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1 := fun q hq =>
    h1 q fun h => (ModelWithCorners.compl_interior (I := 𝓡∂ 3) (M := M)).superset hq h
  obtain ⟨P, hP⟩ := exists_isDualDomain D hb
  exact ⟨P, θ, hb, hθ, hP⟩

/-- The domain of a map is unique off the circles. -/
theorem IsMapDomain.eq (hP : IsMapDomain D η P) (hQ : IsMapDomain D η Q) {z : D.Surface}
    (hz : z ∉ circleSet D.lower ∪ circleSet D.upper) : P z = Q z := by
  obtain ⟨θ, h1, hθ, hP⟩ := hP
  obtain ⟨θ', h1', hθ', hQ⟩ := hQ
  have : θ = θ' := by
    ext1 q
    by_cases hq : q ∈ (𝓡∂ 3).interior M
    · exact (hθ ⟨q, hq⟩).trans (hθ' ⟨q, hq⟩).symm
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hq
      rw [h1 q hq, h1' q hq]
  subst this
  exact hP.eq hQ hz

/-- Only the values off the circles matter. -/
theorem IsMapDomain.congr (hP : IsMapDomain D η P)
    (h : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, P z = Q z) : IsMapDomain D η Q := by
  obtain ⟨θ, hb, hθ, f, g, hf, hg, hfg⟩ := hP
  exact ⟨θ, hb, hθ, f, g, hf, hg, fun z hz => h z hz ▸ hfg z hz⟩

/-- The domain of a product is the sum. -/
theorem IsMapDomain.mul (hP : IsMapDomain D η P) (hQ : IsMapDomain D ζ Q) :
    IsMapDomain D (η * ζ) (P + Q) := by
  obtain ⟨θ, h1, hθ, hP⟩ := hP
  obtain ⟨θ', h1', hθ', hQ⟩ := hQ
  refine ⟨θ * θ', fun q hq => ?_, fun q => ?_, hP.mul hQ⟩
  · rw [ContinuousMap.mul_apply, h1 q hq, h1' q hq, mul_one]
  · simp only [ContinuousMap.mul_apply, hθ, hθ']
    exact div_mul_div_comm _ _ _ _

/-- The domain of a map is a periodic domain. -/
theorem IsMapDomain.isPeriodicDomain (hP : IsMapDomain D η P) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions P :=
  let ⟨_, _, _, h⟩ := hP
  h.isPeriodicDomain

/-- **Every periodic domain is the domain of a map.** -/
theorem exists_isMapDomain_of_isPeriodicDomain (hP : IsPeriodicDomain univ (circleSet D.lower)
    (circleSet D.upper) D.outerRegions P) : ∃ η, IsMapDomain D η P := by
  obtain ⟨θ, h1, hθ⟩ := exists_map_of_isPeriodicDomain hP
  obtain ⟨η, hη1, hη⟩ := exists_onePoint_of_map (U := (𝓡∂ 3).interior M) θ fun q hq => h1 q <| by
    rwa [← mem_compl_iff, ModelWithCorners.compl_interior] at hq
  exact ⟨η, θ, h1, fun q => by rw [hη, hη1, div_one], hθ⟩

/-- **A map with domain zero is a square.** -/
theorem IsMapDomain.exists_sq (hP : IsMapDomain D η P)
    (h0 : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, P z = 0) : ∃ ζ, η = ζ * ζ := by
  obtain ⟨θ, h1, hθ, hP⟩ := hP
  obtain ⟨ξ, hξ1, rfl⟩ := exists_sq_of_isDualDomain h1 hP h0
  obtain ⟨ζ, hζ1, hζ⟩ := exists_onePoint_of_map (U := (𝓡∂ 3).interior M) ξ fun q hq => hξ1 q <| by
    rwa [← mem_compl_iff, ModelWithCorners.compl_interior] at hq
  obtain ⟨c, hc⟩ := Circle.exp_surjective (η OnePoint.infty)
  have hc2 : Circle.exp (c / 2) * Circle.exp (c / 2) = η OnePoint.infty := by
    rw [← Circle.exp_add, add_halves, hc]
  refine ⟨ContinuousMap.const _ (Circle.exp (c / 2)) * ζ, ?_⟩
  ext1 q
  induction q using OnePoint.rec with
  | infty => simp [hζ1, hc2]
  | coe q =>
    have := hθ q
    rw [ContinuousMap.mul_apply, ← hζ] at this
    simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply]
    rw [mul_mul_mul_comm, hc2, this, mul_div_cancel]

/-- A point of the surface on a trajectory from `R₋` to `R₊` lies off the circles. -/
theorem notMem_of_curve {k : ℝ → M} {r t : ℝ} (hk : IsMIntegralCurveOn k D.field (Icc r t))
    (hr : k r ∈ γ.rMinus) (ht : k t ∈ γ.rPlus) {p : D.Surface} (hp : D.inclusion p ∈ k '' Icc r t) :
    p ∉ circleSet D.lower ∪ circleSet D.upper :=
  ((isDualDomain_one (D := D)).sub_eq_of_curve (fun _ _ => rfl) hk hr ht
    (continuousOn_const (c := (0 : ℝ))) (fun _ _ => by simp) hp).1

/-- **The domain of a map counts its turns** along the trajectories from `R₋` to `R₊`. -/
theorem isMapDomain_iff_forall_curve :
    IsMapDomain D η P ↔ ∀ (k : ℝ → M) (r t : ℝ) (u : ℝ → ℝ) (p : D.Surface),
      IsMIntegralCurveOn k D.field (Icc r t) → k r ∈ γ.rMinus → k t ∈ γ.rPlus →
      ContinuousOn u (Icc r t) →
      (∀ x ∈ Icc r t, ∀ q : (𝓡∂ 3).interior M, k x = q → η q = Circle.exp (2 * π * u x)) →
      D.inclusion p ∈ k '' Icc r t → u t - u r = P p := by
  constructor
  · rintro ⟨θ, hb, hθ, h⟩
    exact (isDualDomain_iff_forall_curve_onePoint hb hθ).1 h
  · intro h
    obtain ⟨-, θ, hb, hθ, -⟩ := exists_isMapDomain D η
    exact ⟨θ, hb, hθ, (isDualDomain_iff_forall_curve_onePoint hb hθ).2 h⟩

variable [Nonempty D.Surface]

/-- The domain of a class from a generator to itself is periodic. -/
theorem isPeriodicDomain_of_loop {x : D.SymProduct}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x x}
    (hP : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions P :=
  have : T2Space D.Surface := D.t2Space_surface
  hP.isPeriodicDomain D.isCurveFamily_lower.isClosed_range D.isCurveFamily_upper.isClosed_range
    fun p hp => ((hP p (D.outerRegions_subset_offCurves hp) 0).1
      ((FarFloer.Sutured.hasClassMultiplicity_iff_of_mem_outerRegions φ hp 0).2 rfl)).symm

end FurtherNotions.SuturedTransfer

end
