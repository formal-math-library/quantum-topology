/-
Classes of disks of a diagram with tubes in the regions of the basepoints.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeDomain

/-!
# Classes of a diagram with tubes

A map carries the circles of a diagram to those of another one, and the points where it is not
defined, the feet of tubes, are in the regions of the basepoints.  Then generators joined by a class
go to generators joined by a class: less multiples of the components of the basepoints without the
lower circles, a domain is zero at the feet, so it is a domain of the other diagram.

## Main results

* `FurtherNotions.KnotFloer.IsCarried.nonempty_whitneyClass`.
-/

open Set Filter Topology Manifold3 HeegaardFloer

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- **Generators joined by a class** stay so on a diagram with tubes whose feet are in the regions
of the basepoints. -/
theorem IsCarried.nonempty_whitneyClass {D E : PointedDiagram}
    {f : OpenPartialHomeomorph D.Surface E.Surface} (h : IsCarried f)
    (hreg : ∀ p ∉ f.source, ∃ i,
      p ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ (D.w i))
    {x y : D.Generator} {x' y' : E.Generator} (hx : IsImage f x x') (hy : IsImage f y y')
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    Nonempty (WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x'.1 y'.1) := by
  obtain ⟨P, hP⟩ := exists_isDomain φ
  have hPe := BP.eventually_domain_eq D hP
  let C : Fin D.k → Set D.Surface := fun i => connectedComponentIn (circleSet D.lower)ᶜ (D.w i)
  let g : D.Surface → ℤ := fun p => ∑ i, P (D.w i) * (C i).indicator (fun _ => 1) p
  have hg : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅ g :=
    isPeriodicDomain_of_forall_lower_component (fun x _ y hy => Finset.sum_congr rfl fun i _ =>
      congrArg (P (D.w i) * ·) (indicator_connectedComponentIn_eq (by rwa [compl_eq_univ_sdiff])))
        (by simp)
  have hQ : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ q in 𝓝 p, P q - g q = P p - g p :=
    fun p hp => by
      filter_upwards [hPe p hp, eventually_all.2 fun i =>
        eventually_indicator_component D (D.w i) p fun h => hp (Or.inl h)] with q h1 h2
      rw [h1]
      exact congrArg (P p - ·) (Finset.sum_congr rfl fun i _ => congrArg (P (D.w i) * ·) (h2 i))
  have hQ0 : ∀ p ∉ f.source, P p - g p = 0 := fun p hp => by
    obtain ⟨i, hi⟩ := hreg p hp
    have hw := D.w_notMem i
    rw [isPreconnected_connectedComponentIn.constant (f := fun q => P q - g q) (fun q hq =>
      (continuousAt_const.congr (EventuallyEq.symm
        (hQ q (connectedComponentIn_subset _ _ hq)))).continuousWithinAt) hi
      (mem_connectedComponentIn hw), sub_eq_zero]
    refine Eq.symm ((Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_).trans ?_)
    · rw [indicator_of_notMem fun h => hj ((D.w_mem_lowerComponent_iff j i).1 h).symm, mul_zero]
    · rw [indicator_of_mem ((D.w_mem_lowerComponent_iff i i).2 rfl), mul_one]
  obtain ⟨Q, hQf, -, hQ'⟩ := exists_carried f ((BP.PairData.isClosed_circleSet D).1.union
    (BP.PairData.isClosed_circleSet D).2) (union_subset h.lower.subset_source h.upper.subset_source)
    hQ hQ0
  rw [image_union, ← h.lower.circleSet_eq, ← h.upper.circleSet_eq] at hQ'
  obtain ⟨φ', -⟩ := Link.exists_class_of_hasCorners x' y' hQ'
    (h.hasCorners hQ hQf hx hy fun q hq => by
      obtain ⟨Ψ, hΨ, hax, halt⟩ := hP.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper
        D.crosses q hq
      refine ⟨Ψ, hΨ, hax, ?_⟩
      have h0 := DomainBoundary.alternatingSum_eq_zero hg hq
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
      simp only [CornerChart.alternatingSum] at halt h0 ⊢
      rw [← halt]
      linear_combination -h0)
  exact ⟨φ'⟩

end FurtherNotions.KnotFloer
