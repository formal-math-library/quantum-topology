/-
The domains of a Heegaard diagram on a complex curve and the classes of Whitney disks.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.Links3.HeegaardDiagram.TwoChain

/-!
# Domains and Whitney disks

On a complex curve the condition `∂(∂(φ)|_α) = y - x` on a 2-chain is the condition on the four
quarters around every crossing that the domains of the classes of Whitney disks from `x` to `y`
satisfy.

## Main results

* `Published3.HeegaardDiagram.mem_domains_iff`: the domains from `x` to `y` by their corners.
* `Published3.HeegaardDiagram.mem_domains_of_isDomain`,
  `Published3.HeegaardDiagram.exists_isDomain_of_mem_domains`: they are the domains of the classes
  of Whitney disks from `x` to `y`, when there are two circles or more in each family.
* `Published3.HeegaardDiagram.TwoChain.isPeriodicDomain_iff`: the periodic domains are the 2-chains
  without multiplicity at the basepoints with `∂(∂(φ)|_α) = 0`.
-/

open Set Filter FloerAnalysis FloerAnalysis.CornerChart HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold

noncomputable section

namespace Published3.HeegaardDiagram

/-- The points of a tuple on both tori are intersection points. -/
theorem mem_intersectionPoints_of_mem_points {S : Type*} [TopologicalSpace S] {d : ℕ}
    {a b : Fin d → Set S} {x : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) {p : S}
    (hp : p ∈ SymmetricProductSpace.points x) : p ∈ intersectionPoints a b := by
  obtain ⟨⟨q, hq, h⟩, q', hq', h'⟩ := hx
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (h ▸ hp)
  obtain ⟨k', hk'⟩ := SymmetricProductSpace.mem_points_mk.1 (h' ▸ hp)
  exact ⟨mem_iUnion.2 ⟨k, hq k⟩, mem_iUnion.2 ⟨k', hk' ▸ hq' k'⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d k : ℕ}
  {a b : Fin d → Circle → S} {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)

include ho ha hb hab

/-- At every intersection point of two crossing families there is a straightening chart in which
they are the axes. -/
theorem exists_straightening {p : S} (hp : p ∈ intersectionPoints (range ∘ a) (range ∘ b)) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ curveUnion (range ∘ a) ↔ (Ψ z).im = 0) ∧
        (z ∈ curveUnion (range ∘ b) ↔ (Ψ z).re = 0)) ∧
      Manifold3.IsCrossingChart univ (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) p
        (onUniv Ψ) ∧ IsPositiveChart o (onUniv Ψ) := by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp.1
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨j, v, hjv⟩ := mem_iUnion.1 hp.2
  obtain ⟨φ', rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, -, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hjv.symm (U := univ) univ_mem
  exact ⟨Ψ, hΨ, hax, isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax,
    isPositiveChart_of_isStraightening ho one_ne_zero hΨ⟩

/-- The domains from `x` to `y` by their corners. -/
theorem mem_domains_iff {w : Fin k → S} {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {φ : TwoChain (range ∘ a) (range ∘ b)} :
    φ ∈ domains o (range ∘ a) (range ∘ b) w x y ↔
      DomainBoundary.HasCorners (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) φ.multiplicity
        x y ∧ ∀ i, φ.multiplicity (w i) = 0 := by
  classical
  refine and_congr_left fun _ => ⟨fun h p hp => ?_, fun h p => ?_⟩
  · obtain ⟨Ψ, hΨ, hax, hc, hco⟩ := exists_straightening ho ha hb hab hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have h1 := φ.alphaBoundary_eq hc hco
    rw [h p] at h1
    linarith
  · by_cases hp : p ∈ intersectionPoints (range ∘ a) (range ∘ b)
    · obtain ⟨Ψ, hΨ, hax, hc, hco⟩ := exists_straightening ho ha hb hab hp
      rw [φ.alphaBoundary_eq hc hco,
        h.alternatingSum_eq φ.multiplicity_const hp one_ne_zero hΨ hax, neg_sub]
    · rw [φ.alphaBoundary_of_not_isCrossing fun h => hp (mem_intersectionPoints_of_isCrossing h),
        Multiset.count_eq_zero_of_notMem fun h => hp (mem_intersectionPoints_of_mem_points hy h),
        Multiset.count_eq_zero_of_notMem fun h => hp (mem_intersectionPoints_of_mem_points hx h)]
      rfl

/-- The domain of a class of Whitney disks from `x` to `y` is a domain from `x` to `y`. -/
theorem mem_domains_of_isDomain [Nonempty S] {w : Fin k → S} {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {u : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    {φ : TwoChain (range ∘ a) (range ∘ b)} (h : IsDomain (range ∘ a) (range ∘ b) u φ.multiplicity)
    (hw : ∀ i, φ.multiplicity (w i) = 0) :
    φ ∈ domains o (range ∘ a) (range ∘ b) w x y :=
  (mem_domains_iff ho ha hb hab hx hy).2 ⟨h.hasCorners ha hb hab, hw⟩

/-- With two circles or more in each family, every domain from `x` to `y` is the domain of a class
of Whitney disks from `x` to `y`. -/
theorem exists_isDomain_of_mem_domains [CompactSpace S] [ConnectedSpace S] (hd : 2 ≤ d)
    {w : Fin k → S} {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {φ : TwoChain (range ∘ a) (range ∘ b)}
    (h : φ ∈ domains o (range ∘ a) (range ∘ b) w x y) :
    ∃ u : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsDomain (range ∘ a) (range ∘ b) u φ.multiplicity :=
  exists_isDomain_of_hasCorners ha hb hab hd φ.multiplicity_const
    ((mem_domains_iff ho ha hb hab hx hy).1 h).1 hx hy

/-- The periodic domains are the 2-chains without multiplicity at the basepoints with
`∂(∂(φ)|_α) = 0`. -/
theorem TwoChain.isPeriodicDomain_iff {w : Fin k → S} {φ : TwoChain (range ∘ a) (range ∘ b)} :
    φ.IsPeriodicDomain w ↔ (∀ p, φ.alphaBoundary o p = 0) ∧ ∀ i, φ.multiplicity (w i) = 0 :=
  φ.isPeriodicDomain_iff_alphaBoundary fun _ hp =>
    let ⟨_, _, _, h⟩ := exists_straightening ho ha hb hab hp
    ⟨_, h⟩

end Published3.HeegaardDiagram
