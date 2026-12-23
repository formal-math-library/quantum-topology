import Canon.Lemmas.FloerAnalysis.BP.PairFrame
import Canon.Lemmas.Links2.AttachingCircles.Criteria

/-!
# One point in each component off the circles

The proofs say of a set of points that each component off the circles of a diagram holds exactly one
of them.  For `g + k - 1` disjoint smooth circles on a closed surface of genus `g` and `k` points
off them this says that the circles are an official set of attaching circles with these basepoints.
-/

open Set Function
open FloerAnalysis Published2.AttachingCircles

namespace Published2.Links.AttachingCircles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g n : ℕ}
  {γ : Fin n → Circle → S}

/-- On a closed surface of genus `g` the official sets of attaching circles of a diagram with `k`
basepoints `w` are the systems of `g + k - 1` disjoint smooth circles off distinct points `w` such
that each component off the circles holds exactly one of the points. -/
theorem isPointedSet_iff_hasPointEach (hS : Surface.IsOfType S g 0 0) {k : ℕ} (hn : n + 1 = g + k)
    {w : Fin k → S} : IsPointedSet w γ ↔
      Injective w ∧ IsCircleSystem (range w) γ ∧ BP.HasPointEach γ (range w) := by
  rw [isPointedSet_iff, and_iff_right ⟨g, hS, hn⟩]
  constructor
  · rintro ⟨hγ, h⟩
    refine ⟨fun m m' e => ?_, hγ, fun p hp => ?_⟩
    · have hm : w m ∉ ⋃ i, range (γ i) := fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact disjoint_left.1 (hγ.2.2 i) hi (mem_range_self m)
      have := mem_connectedComponentIn (mem_compl hm)
      exact (h _ hm).unique this (e ▸ this)
    · obtain ⟨m, hm, hu⟩ := h p hp
      refine ⟨w m, ⟨mem_range_self m, hm⟩, ?_⟩
      rintro _ ⟨⟨m', rfl⟩, hm'⟩
      rw [hu m' hm']
  · rintro ⟨hw, hγ, h⟩
    refine ⟨hγ, fun p hp => ?_⟩
    obtain ⟨_, ⟨⟨m, rfl⟩, hm⟩, hu⟩ := h p hp
    exact ⟨m, hm, fun m' hm' => hw (hu _ ⟨mem_range_self m', hm'⟩)⟩

/-- **One point in each component**: on a closed surface of genus `g` let `g + k - 1` disjoint
smooth circles be given off a set `Z` of `k` points.  Each component off the circles holds exactly
one point of `Z` exactly when the circles are an official set of attaching circles with the points
of `Z` as basepoints. -/
theorem hasPointEach_iff (hS : Surface.IsOfType S g 0 0) {Z : Set S} (hZ : Z.Finite)
    (hn : n + 1 = g + Z.ncard) (hγ : IsCircleSystem Z γ) :
    BP.HasPointEach γ Z ↔ ∃ w : Fin Z.ncard → S, range w = Z ∧ IsPointedSet w γ := by
  constructor
  · intro h
    obtain ⟨k, w, hw, rfl⟩ := hZ.fin_param
    have hk : (range w).ncard = k := by simpa using ncard_range_of_injective hw
    have he : range (w ∘ finCongr hk) = range w := (finCongr hk).surjective.range_comp w
    exact ⟨w ∘ finCongr hk, he, (isPointedSet_iff_hasPointEach hS hn).2
      ⟨hw.comp (finCongr hk).injective, he.symm ▸ hγ, he.symm ▸ h⟩⟩
  · rintro ⟨w, hw, h⟩
    exact hw ▸ ((isPointedSet_iff_hasPointEach hS hn).1 h).2.2

end Published2.Links.AttachingCircles
