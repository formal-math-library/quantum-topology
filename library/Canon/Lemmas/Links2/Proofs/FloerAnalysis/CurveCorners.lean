import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.Links2.Domains.Endpoints

/-!
# Corners of a function on the regions

The proofs about two crossing families of closed curves ask of a function that is constant on the
regions that its alternating sum at every crossing, in a smooth positive chart, is the number of
points of `x` there less that of `y`.  The official notion is that the end points on the first
family of the boundary of the two-chain are `y - x`.

## Main results

* `Published2.Links.Domains.hasCorners_iff`: the same functions have the corners of `x` and `y`, for
  any tuples of points.
* `Published2.Links.Domains.hasCorners_iff_hasEndpoints`: the case of two generators.
-/

open Set FloerAnalysis FloerAnalysis.DomainBoundary FloerAnalysis.CornerChart
open HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff

namespace Published2.Links.Domains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {f : S → ℤ}
  {x y : SymmetricProductSpace S d}

open Classical in
/-- A function that is constant on the regions has the corners of `x` and `y` exactly when the end
points of its boundary on the first family are `y - x` at the crossings.  The points of `x` and `y`
off the crossings, which a generator does not have, have to be the same. -/
theorem hasCorners_iff {A B : Set S}
    (hf : ∀ p ∉ A ∪ B, ∀ q ∈ connectedComponentIn (A ∪ B)ᶜ p, f q = f p)
    (hex : ∀ p ∈ A ∩ B, ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
      ∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) :
    (HasCorners A B f x y ∧ ∀ p ∉ A ∩ B, (points y).count p = (points x).count p) ↔
      Published2.Domains.HasEndpoints A B f fun p => (points y).count p - (points x).count p := by
  constructor
  · rintro ⟨h, hoff⟩
    refine ⟨fun p hp => by simp [hoff p hp], fun p hp => ?_⟩
    obtain ⟨Ψ, hΨ, hax, hs⟩ := h p hp
    obtain ⟨hc, hL⟩ := Published2.Domains.exists_chart_of_isStraightening one_ne_zero hΨ hax
    refine ⟨_, hc, hL, ?_⟩
    rw [alternatingSum] at hs
    linarith
  · refine fun h => ⟨fun p hp => ?_, fun p hp => by exact_mod_cast sub_eq_zero.1 (h.1 p hp)⟩
    obtain ⟨Ψ, hΨ, hax⟩ := hex p hp
    obtain ⟨hc, hL⟩ := Published2.Domains.exists_chart_of_isStraightening one_ne_zero hΨ hax
    obtain ⟨χ, hχ, hL', e⟩ := h.2 p hp
    rw [Published2.Domains.endpoint_eq hf hχ hc hL' hL] at e
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [alternatingSum]
    linarith

open Classical in
/-- For two generators of crossing families of closed curves the corners are the official end
points. -/
theorem hasCorners_iff_hasEndpoints [RiemannSurface S] {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ q ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ p, f q = f p)
    (hx : x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
    (hy : y ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k)) :
    HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x y ↔
      Published2.Domains.HasEndpoints (⋃ k, range (a k)) (⋃ k, range (b k)) f fun p =>
        (points y).count p - (points x).count p := by
  have hcr : ∀ z ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k),
      ∀ p ∈ points z, p ∈ (⋃ k, range (a k)) ∩ ⋃ k, range (b k) := by
    have hmem : ∀ (c : Fin d → Circle → S), ∀ z ∈ torus fun k => range (c k), ∀ p ∈ points z,
        p ∈ ⋃ k, range (c k) := by
      rintro c _ ⟨P, hP, rfl⟩ p hp
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
      exact mem_iUnion_of_mem k (hP k)
    exact fun z hz p hp => ⟨hmem a z hz.1 p hp, hmem b z hz.2 p hp⟩
  refine Iff.trans ⟨fun h => ⟨h, fun p hp => ?_⟩, And.left⟩ (hasCorners_iff hf ?_)
  · rintro p ⟨hpa, hpb⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hpa
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 hpb
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
    obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
      one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hv.symm Filter.univ_mem
    exact ⟨Ψ, hΨ, hax⟩
  · rw [Multiset.count_eq_zero_of_notMem (mt (hcr y hy p) hp),
      Multiset.count_eq_zero_of_notMem (mt (hcr x hx p) hp)]

end Published2.Links.Domains
